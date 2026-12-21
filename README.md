# Billiards in Lean 4

This repository accompanies two manuscripts by Xiyu Hu.

1. *Weak Mixing of Polygonal Billiards and Spectral Rigidity of Euclidean Cone Surfaces*
2. *Weak Mixing of Billiards in Convex Polytopes*

**Proof status.** The spectral criteria in the two papers have conditional Lean proofs. The hypotheses on a geometric realization of the billiard flow remain open in this project. In particular, this is not an end-to-end verification of either manuscript.

| Main result | Lean entry point | Inputs still required |
| --- | --- | --- |
| Cone-surface point spectrum, an isometry at frequency zero, and the holonomy criterion | [Cone.main](Billiards/Theorems.lean) | Regular local flow, tube control, a transported angular coordinate with transition charts, and smoothing data with a classical core |
| Polygonal point spectrum, rational obstruction and the irrational-angle criterion | [Polygon.Double.Sheets.criterion_of_launch](Billiards/Billiard.lean) | Sheets and half-plane disks, side headings, short straight flights with local symmetry and volume control, radius comparison, smoothing and oriented core derivatives |
| Polytope point spectrum and the five equivalent conditions | [Polytope.criterion_of_launch](Billiards/Polyhedron.lean) | A lift and short flight rule, local volume and facet laws, radius comparison, smoothing data and a compatible atlas on the core |

The entry points in [Theorems](Billiards/Theorems.lean) take one untwisted smoothing construction. [Twist](Billiards/Twist.lean) derives the operators and graph identities at every real frequency. [ConeCore](Billiards/ConeCore.lean), [PolygonCore](Billiards/PolygonCore.lean) and [PolytopeCore](Billiards/PolytopeCore.lean) show how the chart tests enter each argument.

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

## From short flights to the physical time maps

[Continuation](Billiards/Continuation.lean) constructs a maximal trajectory by joining compatible short arcs. On a Hausdorff space two continuations agree on their common interval. [Mesh](Billiards/Mesh.lean) proves that a sufficiently fine uniform subdivision follows every surviving trajectory. [PartialFlight](Billiards/PartialFlight.lean) and [Survival](Billiards/Survival.lean) transfer measurability and the measure bound from short steps to arbitrary surviving times. The time maps are extended by the identity after exit.

[Development](Billiards/Development.lean) proves the local volume formula by translating position at fixed direction or frame. [LocalFlight](Billiards/LocalFlight.lean) deduces the required short-step control from local developments. [Lift](Billiards/Lift.lean) proves that compatible choices of lift give the same projected trajectory. The geometry of each lift and the short-step law still have to be supplied.

## Oriented Euclidean cone surfaces

[Overlap](Billiards/Overlap.lean) propagates angular data on overlaps of positive area and along chains of flat charts. [Parallel](Billiards/Parallel.lean) constructs the isometric pullback on the holonomy-invariant subspace. [Cone](Billiards/Cone.lean) proves surjectivity, with the formula for the resulting linear isometry. [Holonomy](Billiards/Holonomy.lean) proves that only constants are fixed exactly when the rotation subgroup is dense, equivalently infinite.

## Polygonal billiards

[Polygon.lean](Billiards/Polygon.lean) identifies the velocity reflection formula and proves that all reflection-invariant L² functions on the circle are constant exactly when some interior angle is irrational relative to π, for the given sequence of lifted headings. [PolygonFlow](Billiards/PolygonFlow.lean) proves the rational obstruction and the characterization of the invariant functions under the chart hypotheses. [Return.lean](Billiards/Return.lean) proves the first-return obstruction on a flight strip under the suspension laws and vanishing of the corresponding flow eigenspace.

[PolygonCharts](Billiards/PolygonCharts.lean) obtains angularity from spatial test identities in planar charts, including a chart across each edge. [PolygonTable](Billiards/PolygonTable.lean) derives both angular measure class statements and specializes the argument to normalized area times angular Haar measure.

[Double](Billiards/Double.lean) constructs the equal-weight measure on the two sheets, the folding map and measure bounds for edge charts from local half-plane disks. [Vertices](Billiards/Vertices.lean) derives the tube bound from Euclidean distance to a finite vertex set. The two open sheets describe the measure. [Seam](Billiards/Seam.lean) derives the collision law from a straight segment in a disk. [PolygonRegularity](Billiards/PolygonRegularity.lean) recovers Cartesian derivatives from the two oriented directions. [Billiard](Billiards/Billiard.lean) folds the maximal trajectory and proves independence of the initial sheet under local deck symmetry.

## Convex polytopes

* [Reflection](Billiards/Reflection.lean) and [Rotation](Billiards/Rotation.lean) prove the equivalence of conditions (3), (4) and (5) of the polytope theorem. The proof of `reflection_criterion` includes the generation of the full orthogonal group from an infinite group and a connected normal graph.
* [Piston.lean](Billiards/Piston.lean) proves the equal-mass criterion for finiteness of the piston reflection group, the regular simplex pair obstruction and a finite test using an eleven-element Gram alphabet.
* [Velocity.lean](Billiards/Velocity.lean) relates transitivity to invariant functions, and proves the ergodicity criterion under the finite-word and spatial factorization hypotheses. [Horizontal.lean](Billiards/Horizontal.lean) gives the moment calculation and the horizontal derivative recovery formula.
* [Polytope](Billiards/Polytope.lean) constructs the normalized Liouville measure on the interior times the unit sphere. [Invariants](Billiards/Invariants.lean) gives the unique L² angular representative fixed by the closed group. [Sphere](Billiards/Sphere.lean) realizes the transverse covariance identity with normalized spherical area.
* [LocalConstancy](Billiards/LocalConstancy.lean) proves that vanishing spatial weak derivatives imply almost everywhere constancy on a connected chart. [Spatial](Billiards/Spatial.lean) and [Interior](Billiards/Interior.lean) pass from chart data to velocity factorization, comparing the two open sides of each facet.
* [Facet](Billiards/Facet.lean) constructs positive-volume half-balls and the measure-preserving affine reflection from an irredundant facet constraint. [Projection](Billiards/Projection.lean) projects invariant frame probability to spherical probability. [FrameMoment](Billiards/FrameMoment.lean) proves the transverse second moment for all integrable first-column weights, and horizontal recovery for that frame law. [FrameChart](Billiards/FrameChart.lean) constructs the averaging operator and derives the core tests from directional derivatives in a frame chart.

## Local analysis and geometry

* [Tubes](Billiards/Tubes.lean) treats bounded codimension-two pieces and cone charts. [Regular](Billiards/Regular.lean) derives almost-everywhere completeness and measure preservation from local survival estimates and quadratic tube bounds.
* [Fourier](Billiards/Fourier.lean) proves orthogonal reconstruction for a strongly continuous unitary circle action. [Graph](Billiards/Graph.lean) proves integration by parts, mixed derivative commutation and the energy identity on a flat chart and its graph closure.
* [Schur](Billiards/Schur.lean) and [Mollifier](Billiards/Mollifier.lean) give the local kernel estimates, derivative bounds and convergence of Euclidean smoothing on tests.
* [Kernel](Billiards/Kernel.lean) constructs bounded L² smoothing operators and the scaled derivative on a Euclidean chart. [Exchange](Billiards/Exchange.lean) proves commutation at two scales with the distance cutoff in this model. [Frame](Billiards/Frame.lean) constructs the rotation action on ordered orthonormal pairs and its invariant Stiefel probability measure.
* [Tail](Billiards/Tail.lean), [Jets](Billiards/Jets.lean) and [Support](Billiards/Support.lean) construct the angular cutoff, recover the two derivative modes, and prove that the time derivative of a supported input stays supported. [Smoothing](Billiards/Smoothing.lean) deduces the two-scale exchange identity and builds the full calculus from these data and the interior commutation and graph hypotheses. [ZeroJet](Billiards/ZeroJet.lean) uses separation on a quotient to put the limiting field with both derivatives zero in the closed graph.
* [LocalAnalysis](Billiards/LocalAnalysis.lean) and [Itineraries](Billiards/Itineraries.lean) supply global dynamics and finite collision lists from local survival, tube and unfolding laws. [Skeleton](Billiards/Skeleton.lean) proves the quadratic tube bound on the physical polytope from its defining inequalities. [PolytopeFlow](Billiards/PolytopeFlow.lean) transfers that bound to the lift.
* [Applications](Billiards/Applications.lean) proves the group calculations for regular simplex and piston models, and their dynamical conclusions conditional on the polytope criterion.

* [AngularKernel](Billiards/AngularKernel.lean) proves support preservation and angular commutation for spatial regularizers under a fiberwise rotation. [Patching](Billiards/Patching.lean) passes from local kernel formulas and finite propagation to global symmetry and interior exchange using a countable cover.

## Remaining work

For an arbitrary table or cone metric, one still needs to construct the glued regular phase space and its charts, realize the short-step laws, and check chart compatibility and distance comparison on the lift. The continuation argument takes care of longer times once these local hypotheses hold. The Euclidean smoothing results must be assembled on the regular atlas. In particular, the operator hypotheses in `Smoothing` require interior commutation, support-compatible symmetry, and graph approximation of the projected derivatives. The appendix arguments and examples have only partial coverage.
