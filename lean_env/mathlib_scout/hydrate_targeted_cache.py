"""Sanctioned TLS-verified targeted Mathlib4 v4.36.0 `.olean.private` cache hydrator.

Uses Mathlib's own `Cache.Hashing.getHashMemo` + `filterByRootModules` to compute the
exact transitive `.ltar` hash set for targeted Phase-1 & Phase-2 modules, downloads
ONLY missing `.ltar` blobs in parallel via Python `ssl.create_default_context(cafile=SSL_CERT_FILE)`
(avoiding Windows Schannel `curl.exe` SEC_E_UNTRUSTED_ROOT on corporate/local proxy roots),
and invokes `lake exe cache get <targets>` to unpack locally via `leantar`.
"""

from __future__ import annotations

import os
import ssl
import subprocess
import sys
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

SCOUT_DIR = Path(__file__).resolve().parent
CACHE_DIR = Path(os.environ["USERPROFILE"]) / ".cache" / "mathlib"
BASE_URL = "https://cache.mathlib.org/mathlib4-master/f"

TARGET_MODULES = [
    # Phase 1 cone (Mathlib.Order.Heyting.Hom covers all 177 disc + ho_in modules!)
    "Mathlib.Order.Heyting.Hom",
    "Mathlib.Order.Filter.Defs",
    "Mathlib.Algebra.Group.Defs",
    "Mathlib.Tactic.Translate.ToDual",
    "Mathlib.Tactic.Translate.ToAdditive",
    # Phase 2 14-family DirectedSup cone (exact v4.36.0 modules from mathlib_dag.sqlite)
    "Mathlib.Order.Closure",
    "Mathlib.Algebra.Group.Subsemigroup.Membership",
    "Mathlib.Algebra.Group.Subsemigroup.Lemmas",
    "Mathlib.Algebra.Group.Submonoid.Membership",
    "Mathlib.Algebra.Group.Submonoid.Pointwise",
    "Mathlib.Algebra.Group.Subgroup.Lattice",
    "Mathlib.Algebra.Group.Subgroup.Pointwise",
    "Mathlib.Algebra.Ring.Subsemiring.Basic",
    "Mathlib.Algebra.Ring.Subsemiring.Pointwise",
    "Mathlib.Algebra.Ring.Subring.Basic",
    "Mathlib.Algebra.Ring.Subring.Pointwise",
    "Mathlib.RingTheory.NonUnitalSubsemiring.Basic",
    "Mathlib.RingTheory.NonUnitalSubring.Basic",
    "Mathlib.Algebra.Module.Submodule.Lattice",
    "Mathlib.LinearAlgebra.Span.Defs",
    "Mathlib.LinearAlgebra.Span.Basic",
    "Mathlib.Algebra.Algebra.Subalgebra.Directed",
    "Mathlib.Algebra.Algebra.NonUnitalSubalgebra",
    "Mathlib.Algebra.Star.NonUnitalSubalgebra",
    "Mathlib.Algebra.Field.Subfield.Basic",
    "Mathlib.FieldTheory.IntermediateField.Adjoin.Basic",
    "Mathlib.ModelTheory.Substructures",
]


def compute_targeted_hashes(targets: list[str]) -> list[tuple[str, str]]:
    cmd = ["lake", "env", "lean", "--run", str(SCOUT_DIR / "list_hashes.lean"), *targets]
    print(f"[hydrate] computing exact transitive .ltar hashes for {len(targets)} target roots...", flush=True)
    proc = subprocess.run(cmd, cwd=str(SCOUT_DIR), capture_output=True, text=True, encoding="utf-8", check=False)
    if proc.returncode != 0:
        print(proc.stdout, flush=True)
        print(proc.stderr, file=sys.stderr, flush=True)
        raise SystemExit(f"list_hashes.lean failed (rc={proc.returncode})")
    pairs: list[tuple[str, str]] = []
    for line in proc.stdout.splitlines():
        if "\t" in line:
            mod, ltar = line.strip().split("\t", 1)
            if ltar.endswith(".ltar"):
                pairs.append((mod, ltar))
    return pairs


def download_one(ltar_name: str, ctx: ssl.SSLContext) -> tuple[str, int, str]:
    dst = CACHE_DIR / ltar_name
    if dst.is_file() and dst.stat().st_size > 0:
        return (ltar_name, dst.stat().st_size, "cached")
    url = f"{BASE_URL}/{ltar_name}"
    tmp = CACHE_DIR / f"{ltar_name}.pypart"
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "mathabstract-cache/1.0"})
            with urllib.request.urlopen(req, context=ctx, timeout=45) as resp:
                data = resp.read()
            tmp.write_bytes(data)
            os.replace(tmp, dst)
            return (ltar_name, len(data), "ok")
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return (ltar_name, 0, "404")
            if attempt == 2:
                return (ltar_name, 0, f"http_{e.code}")
            time.sleep(0.5 * (attempt + 1))
        except Exception as e:
            if attempt == 2:
                return (ltar_name, 0, f"err:{e}")
            time.sleep(0.5 * (attempt + 1))
    return (ltar_name, 0, "failed")


def main() -> int:
    t0 = time.monotonic()
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    # Remove any stale .part files from cancelled schannel runs
    for stale in CACHE_DIR.glob("*.part"):
        try:
            stale.unlink()
        except OSError:
            pass

    pairs = compute_targeted_hashes(TARGET_MODULES)
    unique_ltars = sorted({ltar for _, ltar in pairs})
    print(f"[hydrate] resolved {len(pairs)} modules -> {len(unique_ltars)} unique .ltar archives", flush=True)

    cafile = os.environ.get("SSL_CERT_FILE")
    ctx = ssl.create_default_context(cafile=cafile if cafile and os.path.isfile(cafile) else None)

    missing = [f for f in unique_ltars if not (CACHE_DIR / f).is_file() or (CACHE_DIR / f).stat().st_size == 0]
    print(f"[hydrate] downloading {len(missing)} missing .ltar files (already cached: {len(unique_ltars) - len(missing)})...", flush=True)

    ok_cnt = 0
    cached_cnt = len(unique_ltars) - len(missing)
    miss_404 = 0
    err_cnt = 0
    total_bytes = 0

    with ThreadPoolExecutor(max_workers=32) as pool:
        futs = [pool.submit(download_one, f, ctx) for f in missing]
        for idx, fut in enumerate(as_completed(futs), 1):
            name, nbytes, status = fut.result()
            total_bytes += nbytes
            if status == "ok":
                ok_cnt += 1
            elif status == "cached":
                cached_cnt += 1
            elif status == "404":
                miss_404 += 1
            else:
                err_cnt += 1
                if err_cnt <= 5:
                    print(f"  [warn] {name}: {status}", flush=True)
            if idx % 200 == 0 or idx == len(missing):
                mb = total_bytes / (1024 * 1024)
                print(f"  progress {idx}/{len(missing)} | ok={ok_cnt} 404={miss_404} err={err_cnt} ({mb:.1f} MiB, {time.monotonic()-t0:.1f}s)", flush=True)

    print(f"[hydrate] download done: ok={ok_cnt} cached={cached_cnt} 404={miss_404} err={err_cnt} ({total_bytes/(1024*1024):.1f} MiB in {time.monotonic()-t0:.1f}s)", flush=True)

    # Unpack ONLY the targeted modules via `lake exe cache get <targets>`
    # (cache sees every .ltar already present in ~/.cache/mathlib and unpacks via leantar!)
    print("[hydrate] unpacking targeted modules via `lake exe cache get`...", flush=True)
    unpack = subprocess.run(
        ["lake", "exe", "cache", "get", *TARGET_MODULES],
        cwd=str(SCOUT_DIR),
        capture_output=False,
        text=True,
        check=False,
    )
    print(f"[hydrate] unpack exit={unpack.returncode} total_elapsed={time.monotonic()-t0:.1f}s", flush=True)
    return unpack.returncode


if __name__ == "__main__":
    raise SystemExit(main())
