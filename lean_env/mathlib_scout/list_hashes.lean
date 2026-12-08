import Cache.IO
import Cache.Hashing

open Cache IO Hashing

def main (args : List String) : IO Unit := do
  CacheM.run do
    let roots ← parseArgs ("list" :: args)
    let hashMemo ← getHashMemo roots
    let filtered ← if roots.isEmpty then pure hashMemo.hashMap else hashMemo.filterByRootModules roots.keys
    for (modName, h) in filtered.toList do
      IO.println s!"{modName}\t{h.asLTar}"
