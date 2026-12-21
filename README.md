# Billiards in Lean 4

Run `lake build` at the repository root with Lean 4.32.1. No external Lean packages are required.

The initial check models two disjoint copies of a set as `α × Bool`. It proves that swapping the copies twice returns the original point and that the swap has no fixed points. This is a test of the build before any boundary identifications or billiard dynamics are introduced.
