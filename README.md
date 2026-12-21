# Billiards in Lean 4

This repository accompanies two manuscripts by Xiyu Hu.

1. *Weak Mixing of Polygonal Billiards and Spectral Rigidity of Euclidean Cone Surfaces*
2. *Weak Mixing of Billiards in Convex Polytopes*

**Proof status.** The development is partial. Neither main theorem about the physical billiard flow has an end-to-end Lean proof here. Some results below are unconditional theorems about angular functions or reflection groups. The spectral theorem has explicit hypotheses on the flow and the regularizing operators.

## Build and audit

Use the toolchain in `lean-toolchain` and the Mathlib revision in `lake-manifest.json`. With the dependencies available, run

```sh
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) traverses the imported project modules, rejects local axioms and checks the transitive dependencies of each theorem against `propext`, `Classical.choice` and `Quot.sound`. The audit includes compiler-generated theorem declarations. It does not assess whether an abstract hypothesis has been proved for a particular billiard table.

## The common spectral argument

Start at [Field.lean](Billiards/Field.lean), theorem `Billiards.eigenfunction_rigidity`. For a measure-preserving flow with the stated trajectory and tube bounds, a twisted action and a local [Calculus](Billiards/Calculus.lean), an L² time eigenfunction belongs to the joint weak kernel defined in [Spectral.lean](Billiards/Spectral.lean). At nonzero frequency it vanishes.

| Step | Lean sources |
| --- | --- |
| Grid covering, absolute continuity of L² mass and transported support | [Grid](Billiards/Grid.lean), [Cutoff](Billiards/Cutoff.lean) |
| Twisted evolution, interval averages, differentiation and weak extraction | [Koopman](Billiards/Koopman.lean), [Averages](Billiards/Averages.lean) |
| Projected equations and telescoping of the two tails | [Calculus](Billiards/Calculus.lean), [Bilinear](Billiards/Bilinear.lean) |
| Uniform estimates on each mode, diagonal extraction and ordered limits | [Compactness](Billiards/Compactness.lean), [Transfer](Billiards/Transfer.lean) |
| Square completion, log convexity, propagation and vanishing | [Energy](Billiards/Energy.lean), [Angular](Billiards/Angular.lean), [Rigidity](Billiards/Rigidity.lean) |
| Assembly from positive radii to the limiting field | [Spectral](Billiards/Spectral.lean), [Field](Billiards/Field.lean) |

In particular, the proof takes a weak limit against a fixed coarse input before letting the coarse scale shrink. It derives the missing lowering derivative from the projected residual and identifies its norm by two successive weak limits of the mixed graph identity.

## Polygonal billiards

[Polygon.lean](Billiards/Polygon.lean) identifies the velocity reflection formula and proves that all reflection-invariant L² functions on the circle are constant exactly when some interior angle is irrational relative to π, for the given sequence of lifted headings. [Return.lean](Billiards/Return.lean) proves the first-return obstruction on a flight strip under the suspension laws and vanishing of the corresponding flow eigenspace.

## Convex polytopes

* [Reflection](Billiards/Reflection.lean) and [Rotation](Billiards/Rotation.lean) prove the equivalence of conditions (3), (4) and (5) of the polytope theorem. The proof of `reflection_criterion` includes the generation of the full orthogonal group from an infinite group and a connected normal graph.
* [Piston.lean](Billiards/Piston.lean) proves the equal-mass criterion for finiteness of the piston reflection group, the regular simplex pair obstruction and a finite test using an eleven-element Gram alphabet.
* [Velocity.lean](Billiards/Velocity.lean) relates transitivity to invariant functions, and proves the ergodicity criterion under the finite-word and spatial factorization hypotheses. [Horizontal.lean](Billiards/Horizontal.lean) gives the moment calculation and the horizontal derivative recovery formula.

## Remaining work

The concrete metric doubles and frame lifts still have to be constructed and connected to the physical flow. This includes the regular atlas, the singular tube bound on the double, the local convolution and integration-by-parts rules in `Calculus`, and the identification of its weak kernel with spatially constant velocity data. The proof of ergodicity of the synchronous product must also be connected to the physical Koopman representation. Individual return, angle and reflection theorems do not discharge those steps.
