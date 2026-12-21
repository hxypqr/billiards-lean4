# Billiards in Lean 4

This repository accompanies two manuscripts by Xiyu Hu.

1. *Weak Mixing of Polygonal Billiards and Spectral Rigidity of Euclidean Cone Surfaces*
2. *Weak Mixing of Billiards in Convex Polytopes*

**Proof status.** Both main criteria have conditional Lean proofs. The hypotheses on a geometric realization of the billiard flow remain open in this project. In particular, this is not an end-to-end verification of either manuscript.

| Main result | Lean entry point | Inputs still required |
| --- | --- | --- |
| Polygonal weak mixing, ergodicity and the existence of an irrational angle are equivalent | [Polygon.weakMixing_criterion](Billiards/Spectrum.lean) | A folded double, regularized calculus, local angular data for its weak kernel, velocity law, finite reflection itineraries and lifted side headings |
| Polytope point spectrum and the five equivalent conditions | [Polytope.weakMixing_criterion](Billiards/Main.lean) | A folded lift with the analytic data, local spatial test and unfolding data for its weak kernel, and finite collision itineraries |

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

## From point spectrum to the product flow

[Product](Billiards/Product.lean) defines weak mixing by ergodicity of the synchronous product. [Mixing](Billiards/Mixing.lean) proves its equivalence to ergodicity for a strongly continuous probability flow with separable L² and no nonzero time frequencies. The argument passes from an invariant event to equivariant [sections](Billiards/Sections.lean), then to a [compact covariance operator](Billiards/Covariance.lean) on [centered functions](Billiards/MeanZero.lean). The [spectral argument](Billiards/WeakMixing.lean) rules out a nonzero such operator. [Factor](Billiards/Factor.lean) descends the dynamics from the double.

## Polygonal billiards

[Polygon.lean](Billiards/Polygon.lean) identifies the velocity reflection formula and proves that all reflection-invariant L² functions on the circle are constant exactly when some interior angle is irrational relative to π, for the given sequence of lifted headings. [PolygonFlow](Billiards/PolygonFlow.lean) proves the rational obstruction and the characterization of the invariant functions under the chart hypotheses. [Return.lean](Billiards/Return.lean) proves the first-return obstruction on a flight strip under the suspension laws and vanishing of the corresponding flow eigenspace.

## Convex polytopes

* [Reflection](Billiards/Reflection.lean) and [Rotation](Billiards/Rotation.lean) prove the equivalence of conditions (3), (4) and (5) of the polytope theorem. The proof of `reflection_criterion` includes the generation of the full orthogonal group from an infinite group and a connected normal graph.
* [Piston.lean](Billiards/Piston.lean) proves the equal-mass criterion for finiteness of the piston reflection group, the regular simplex pair obstruction and a finite test using an eleven-element Gram alphabet.
* [Velocity.lean](Billiards/Velocity.lean) relates transitivity to invariant functions, and proves the ergodicity criterion under the finite-word and spatial factorization hypotheses. [Horizontal.lean](Billiards/Horizontal.lean) gives the moment calculation and the horizontal derivative recovery formula.

* [Polytope](Billiards/Polytope.lean) constructs the normalized Liouville measure on the interior times the unit sphere. [Invariants](Billiards/Invariants.lean) gives the unique L² angular representative fixed by the closed group. [Sphere](Billiards/Sphere.lean) realizes the transverse covariance identity with normalized spherical area.
* [LocalConstancy](Billiards/LocalConstancy.lean) proves that vanishing spatial weak derivatives imply almost everywhere constancy on a connected chart. [Spatial](Billiards/Spatial.lean) and [Interior](Billiards/Interior.lean) pass from chart data to velocity factorization, comparing the two open sides of each facet.

## Local analysis and geometry

* [Tubes](Billiards/Tubes.lean) treats bounded codimension-two pieces and cone charts. [Regular](Billiards/Regular.lean) derives almost-everywhere completeness and measure preservation from local survival estimates and quadratic tube bounds.
* [Fourier](Billiards/Fourier.lean) proves orthogonal reconstruction for a strongly continuous unitary circle action. [Graph](Billiards/Graph.lean) proves integration by parts, mixed derivative commutation and the energy identity on a flat chart and its graph closure.
* [Schur](Billiards/Schur.lean) and [Mollifier](Billiards/Mollifier.lean) give the local kernel estimates, derivative bounds and convergence of Euclidean smoothing on tests.

## Remaining work

Construct the regular double or frame lift and its charts for each physical table. Verify the local flow laws, the comparison of the singular radius with the tubular models and the correspondence between seam crossings and physical collisions. Assemble the chart estimates into the global operators in `Calculus`, including its commutation and two-scale exchange identities. Identify flatness in that calculus with the spatial test identities for the actual lift. The individual lemmas above establish parts of these steps under their stated hypotheses.
