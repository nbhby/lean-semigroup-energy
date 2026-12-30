# v0.1.0 verification

The release source was copied into a clean package working tree with no project build artifacts. The ten dependency checkouts matched the lockfile: nine mathlib-family checkouts reused their compiled caches and the three required MarkovProcess modules were compiled from an independent checkout of the pinned upstream revision. None of the dependencies is vendored.

The following completed successfully with Lean 4.37.1 on Windows:

- Lake verified that the imported dependency targets were up to date in no-build mode.
- `lake --no-cache build SemigroupCalculus:elabArts` built the extension module and public import root in an empty package output directory. For upstream compilation the local build configuration supplied a single-thread and memory limit only. After restoring the pristine upstream configuration, Lake confirmed the target was current in no-build mode. No upstream proof or definition was modified.
- In a separate process, `lake env lean -j1 -M2048 Audit.lean` imported the public root, and reported axioms for all 17 named definitions and theorems.

No admitted proofs or project axioms were found. The union of the reported axioms was: Classical.choice, Quot.sound, propext. This test checks the encoded statements; it is not an independent proof of optimality or physical applicability. The mathlib-family dependency cache was reused, not fetched anew over the network.
