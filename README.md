# Billiards in Lean 4

This repository provides an **exposition and partial Lean 4 formalization** of OpenAI’s arguments for [ergodicity](https://github.com/openai/math/tree/main/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026) and [weak mixing](https://github.com/openai/math/tree/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026) of triangular billiards with an irrational angle. **The author makes no claim of originality for the mathematical content of either manuscript.**

OpenAI’s argument applies without modification to arbitrary polygons and to the Euclidean cone surfaces considered here. To see the connection, glue two copies of a polygon along corresponding edges. The resulting double is a Euclidean cone surface on which billiard trajectories avoiding the vertices unfold into geodesics.

## Expository manuscripts by Xiyu Hu

1. *Weak Mixing of Polygonal Billiards and Spectral Rigidity of Euclidean Cone Surfaces*
2. *Weak Mixing of Billiards in Convex Polytopes*

**AI disclosure.** As noted in both manuscripts, AI systems generated the initial arguments and drafts in dialogue with the author.

## Formalization status

For a bounded full-dimensional convex polytope given by irredundant half-spaces, Lean constructs the physical flow and proves the necessary group conditions for ergodicity and weak mixing. The converse and the full spectral criteria in both manuscripts remain conditional. Neither paper has been verified end to end.

| Statement | Lean entry point | Inputs still required |
| --- | --- | --- |
| Cone-surface point spectrum, an isometry at frequency zero, and the holonomy criterion | [Cone.DiskGeometry.criterion](Billiards/Conical.lean) | Oriented flat disks with a uniform radius comparison, polar tip charts, paths with aligned frames, and the local regularization and smooth core estimates |
| Polygonal point spectrum, rational obstruction and the irrational-angle criterion | [Polygon.Double.Boundary.Compatible.criterion](Billiards/PolygonAtlas.lean) | Polygonal edge and heading data, a compatible measured planar atlas with a finite nonempty vertex set, smoothing and oriented core derivatives |
| Polytope flow, Liouville invariance, finite reflection words and necessary conditions | [Polytope.Presentation.dynamics, collisions, necessary, graph_of_weakMixing](Billiards/Realization.lean) | A bounded finite irredundant presentation with unit normals, nonempty interior and dimension at least two |
| Polytope point spectrum and the five equivalent conditions | [Polytope.Presentation.criterion_of_approximation](Billiards/SpatialCore.lean) | The same presentation, approximation and operator estimates for untwisted spatial smoothing, and the two classical derivatives on its core |

The entry points in [Theorems](Billiards/Theorems.lean) take one untwisted smoothing construction. [Twist](Billiards/Twist.lean) derives the operators and graph identities at every real frequency. [ConeCore](Billiards/ConeCore.lean), [PolygonCore](Billiards/PolygonCore.lean) and [PolytopeCore](Billiards/PolytopeCore.lean) show how the chart tests enter each argument.

## Cited results and their scope

[Literature.lean](Billiards/Literature.lean) records two results from the literature as explicit hypotheses of conditional theorems. Neither is added as a Lean axiom. The table lists the hypotheses used in this route. The sections below also describe steps of OpenAI’s argument that are proved directly in Lean.

| Source | Lean interface | Scope of use |
| --- | --- | --- |
| OpenAI, *Weak mixing of triangular billiards with an irrational angle*, [general spectral lemma in the final section](https://github.com/openai/math/blob/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026/build/sections/conclusion.tex) | `Literature.ProductLemma` | A standard probability space and a measure-preserving flow with strongly continuous Koopman group. Constancy of every complex L² eigenfunction implies ergodicity of the synchronous product. |
| Forni and Moll, [Corollary 4.2](https://arxiv.org/pdf/2510.18128#page=13) | `Literature.RegularKernel` | Only the unrotated direction is used. On the unit tangent bundle of the flat surface with non-rational holonomy, a horizontal Sobolev function annihilated by X is constant. The graph records the function and both horizontal derivatives. |

`Literature.mixing_iff_of_product` isolates the implication common to the two papers. `Literature.weakMixing_of_nonrational` uses both inputs in the non-rational surface case. An application must identify the holonomy image and the closed horizontal Sobolev graph of that surface, exhibit an element of infinite order, and verify that the smooth core lies in the graph. The two-scale proof supplies the zero jet at frequency zero and eliminates the nonzero frequencies separately.

OpenAI’s [transverse rigidity proposition](https://github.com/openai/math/blob/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026/build/sections/geometry.tex) and [spatial regularization lemma](https://github.com/openai/math/blob/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026/build/sections/energy.tex) are stated on the double of a triangle. The exposition spells out how the same argument works in flat charts away from the cone points. In Lean, the chart assumptions and the two-scale estimates are recorded separately so that readers can see which steps have been checked and which still require hypotheses.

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

[Development](Billiards/Development.lean) proves the local volume formula by translating position at fixed direction or frame. [LocalFlight](Billiards/LocalFlight.lean) deduces the required short-step control from local developments. [Lift](Billiards/Lift.lean) proves that compatible choices of lift give the same projected trajectory. [FlatLaunch](Billiards/FlatLaunch.lean) constructs the short steps from an atlas with a measurable cover, compatible rigid transitions and a uniform fraction of the radius available for travel. [FlatControl](Billiards/FlatControl.lean) proves the measure bound from the product law on each chart.

## Oriented Euclidean cone surfaces

[Surface](Billiards/Surface.lean) constructs a flat launch atlas from position disks and rigid changes of coordinates. [Compass](Billiards/Compass.lean) selects the first chart at each position, proves its angular law is Haar probability, and compares directions along an entire flight. [PlaneDevelopment](Billiards/PlaneDevelopment.lean) relates the probability and angular length normalizations. [ConeAtlas](Billiards/ConeAtlas.lean) constructs the rotation action and the countable group generated by transition angles. Its criterion assumes paths along which the chart frames agree. [Conical](Billiards/Conical.lean) proves the tube estimate on the phase space from polar charts and reduces the operator hypotheses to approximation and identities on smooth inputs.

[Overlap](Billiards/Overlap.lean) propagates angular data on overlaps of positive area and along chains of flat charts. [Parallel](Billiards/Parallel.lean) constructs the isometric pullback on the holonomy-invariant subspace. [Cone](Billiards/Cone.lean) proves surjectivity, with the formula for the resulting linear isometry. [Holonomy](Billiards/Holonomy.lean) proves that only constants are fixed exactly when the rotation subgroup is dense, equivalently infinite.

## Polygonal billiards

[Polygon.lean](Billiards/Polygon.lean) identifies the velocity reflection formula and proves that all reflection-invariant L² functions on the circle are constant exactly when some interior angle is irrational relative to π, for the given sequence of lifted headings. [PolygonFlow](Billiards/PolygonFlow.lean) proves the rational obstruction and the characterization of the invariant functions under the chart hypotheses. [Return.lean](Billiards/Return.lean) proves the first-return obstruction on a flight strip under the suspension laws and vanishing of the corresponding flow eigenspace.

[PolygonCharts](Billiards/PolygonCharts.lean) obtains angularity from spatial test identities in planar charts, including a chart across each edge. [PolygonTable](Billiards/PolygonTable.lean) derives both angular measure class statements and specializes the argument to normalized area times angular Haar measure.

[Double](Billiards/Double.lean) constructs the equal-weight measure on the two sheets, the folding map and measure bounds for edge charts from local half-plane disks. [Vertices](Billiards/Vertices.lean) derives the tube bound from Euclidean distance to a finite vertex set. The two open sheets describe the measure. [Seam](Billiards/Seam.lean) derives the collision law from a straight segment in a disk. [PolygonRegularity](Billiards/PolygonRegularity.lean) recovers Cartesian derivatives from the two oriented directions. [Billiard](Billiards/Billiard.lean) folds the maximal trajectory and proves independence of the initial sheet under local deck symmetry. [PolygonSpace](Billiards/PolygonSpace.lean) realizes the glued space as a metric subspace with a continuous sheet involution. The two representations at an open edge agree exactly under reflection. The seam is closed and null, and the unfolded edge charts are continuous and injective.

[PolygonAtlas](Billiards/PolygonAtlas.lean) uses static local coordinate changes on both sheets and at open edges to recover the deck symmetry and straight flights. With a compatible measured atlas and a finite nonempty vertex set, it proves the physical flow laws and finite reflection words independently of the smoothing argument.

## Convex polytopes

[Realization](Billiards/Realization.lean) starts from a finite family of inequalities and constructs the measured billiard. `Presentation.dynamics` gives measure preservation for each time, the group laws almost everywhere and strong continuity on L². For each fixed time, `collisions` expresses the final velocity by a finite list of reflections for almost every initial state. `necessary` deduces sphere transitivity, density in the orthogonal group, infinitude and connectivity from ergodicity. In particular, a finite reflection group or a disconnected facet graph rules out weak mixing.

[Clearance](Billiards/Clearance.lean) bounds chart sizes below by a fixed fraction of the distance to the skeleton. [PanelCover](Billiards/PanelCover.lean) chooses a countable cover preserved by sheet exchange. [WallTopology](Billiards/WallTopology.lean), [WallTransitions](Billiards/WallTransitions.lean) and [WallVolume](Billiards/WallVolume.lean) supply unfolded neighborhoods and their coordinate laws. [Assembly](Billiards/Assembly.lean) combines the measured windows, transitions, metric estimates and folding formulas into the frame atlas. [PanelCore](Billiards/PanelCore.lean) proves the change of variables and selects interior and facet readings once the core chart identities are supplied.

[RegularFaces](Billiards/RegularFaces.lean) obtains the open facets from irredundant half-space constraints and proves that their union with the interior is the complement of the skeleton in the table. [FrameSpace](Billiards/FrameSpace.lean) builds a metric double with continuous, injective unfolded facet parametrizations. [WallMeasure](Billiards/WallMeasure.lean) gives each sheet half the normalized frame law and proves the exact physical projection formula. [FrameSection](Billiards/FrameSection.lean) makes a measurable choice of the transverse column.

[FrameFold](Billiards/FrameFold.lean) derives the short-flight and initial-velocity laws from static charts. [FrameDescent](Billiards/FrameDescent.lean) and [FrameSymmetry](Billiards/FrameSymmetry.lean) control changes of frame and sheet. In [WallFlow](Billiards/WallFlow.lean), `Model.project_flow` proves that both sheets and every choice of transverse vector project to the same physical trajectory. [PhaseExtension](Billiards/PhaseExtension.lean) constructs physical and reflected L² representatives. [PolytopeModel](Billiards/PolytopeModel.lean) uses them for the core tests.

* [Reflection](Billiards/Reflection.lean) and [Rotation](Billiards/Rotation.lean) prove the equivalence of conditions (3), (4) and (5) of the polytope theorem. The proof of `reflection_criterion` includes the generation of the full orthogonal group from an infinite group and a connected normal graph.
* [Piston.lean](Billiards/Piston.lean) proves the equal-mass criterion for finiteness of the piston reflection group, the regular simplex pair obstruction and a finite test using an eleven-element Gram alphabet.
* [Velocity.lean](Billiards/Velocity.lean) relates transitivity to invariant functions, and proves the ergodicity criterion under the finite-word and spatial factorization hypotheses. [Horizontal.lean](Billiards/Horizontal.lean) gives the moment calculation and the horizontal derivative recovery formula.
* [Polytope](Billiards/Polytope.lean) constructs the normalized Liouville measure on the interior times the unit sphere. [Invariants](Billiards/Invariants.lean) gives the unique L² angular representative fixed by the closed group. [Sphere](Billiards/Sphere.lean) realizes the transverse covariance identity with normalized spherical area.
* [LocalConstancy](Billiards/LocalConstancy.lean) proves that vanishing spatial weak derivatives imply almost everywhere constancy on a connected chart. [Spatial](Billiards/Spatial.lean) and [Interior](Billiards/Interior.lean) pass from chart data to velocity factorization, comparing the two open sides of each facet.
* [Facet](Billiards/Facet.lean) constructs positive-volume half-balls and the measure-preserving affine reflection from an irredundant facet constraint. [Projection](Billiards/Projection.lean) projects invariant frame probability to spherical probability. [FrameMoment](Billiards/FrameMoment.lean) proves the transverse second moment for all integrable first-column weights, and horizontal recovery for that frame law. [FrameChart](Billiards/FrameChart.lean) constructs the averaging operator and derives the core tests from directional derivatives in a frame chart.
* [FacetFlight](Billiards/FacetFlight.lean) uses distance to the actual skeleton as the singular radius and derives its Lipschitz bound across a collision. The velocity law near a facet follows from a straight development and the interior initial velocity. [Polyhedron](Billiards/Polyhedron.lean) applies it to the continued flight.

[WindowSections](Billiards/WindowSections.lean) restricts a vector to a measured window and takes its L² sections. [WindowRotation](Billiards/WindowRotation.lean) compares the global frame action with the fiber rotations. [FrameCut](Billiards/FrameCut.lean) proves that angular projection preserves the skeleton cutoff. [RadialChange](Billiards/RadialChange.lean) gives an explicit normalized radial kernel and its coordinate-change identities. [SpatialCore](Billiards/SpatialCore.lean) uses the resulting canonical readings and reduces the remaining chart tests to the two directional derivatives of one local representative.

## Local analysis and geometry

* [Tubes](Billiards/Tubes.lean) treats bounded codimension-two pieces and cone charts. [Regular](Billiards/Regular.lean) derives almost-everywhere completeness and measure preservation from local survival estimates and quadratic tube bounds.
* [Fourier](Billiards/Fourier.lean) proves orthogonal reconstruction for a strongly continuous unitary circle action. [Graph](Billiards/Graph.lean) proves integration by parts, mixed derivative commutation and the energy identity on a flat chart and its graph closure.
* [Schur](Billiards/Schur.lean) and [Mollifier](Billiards/Mollifier.lean) give the local kernel estimates, derivative bounds and convergence of Euclidean smoothing on tests.
* [Kernel](Billiards/Kernel.lean) constructs bounded L² smoothing operators and the scaled derivative on a Euclidean chart. [Exchange](Billiards/Exchange.lean) proves commutation at two scales with the distance cutoff in this model. [Frame](Billiards/Frame.lean) constructs the rotation action on ordered orthonormal pairs and its invariant Stiefel probability measure.
* [Tail](Billiards/Tail.lean), [Jets](Billiards/Jets.lean) and [Support](Billiards/Support.lean) construct the angular cutoff, recover the two derivative modes, and prove that the time derivative of a supported input stays supported. [Smoothing](Billiards/Smoothing.lean) deduces the two-scale exchange identity and builds the full calculus from these data and the interior commutation and graph hypotheses. [ZeroJet](Billiards/ZeroJet.lean) uses separation on a quotient to put the limiting field with both derivatives zero in the closed graph.
* [LocalAnalysis](Billiards/LocalAnalysis.lean) and [Itineraries](Billiards/Itineraries.lean) supply global dynamics and finite collision lists from local survival, tube and unfolding laws. [Skeleton](Billiards/Skeleton.lean) proves the quadratic tube bound on the physical polytope from its defining inequalities. [PolytopeFlow](Billiards/PolytopeFlow.lean) transfers that bound to the lift.
* [Applications](Billiards/Applications.lean) proves the group calculations for regular simplex and piston models, and their dynamical conclusions conditional on the polytope criterion.
* [AngularKernel](Billiards/AngularKernel.lean) proves support preservation and angular commutation for spatial regularizers under a fiberwise rotation. [Patching](Billiards/Patching.lean) passes from local kernel formulas and finite propagation to global symmetry and interior exchange using a countable cover.
* [FrameAction](Billiards/FrameAction.lean) constructs the strongly continuous action on a product with a Stiefel fiber. [AtlasAction](Billiards/AtlasAction.lean) glues compatible rotations on a countable measured atlas and proves the global measure and continuity statements.
* [BundleKernel](Billiards/BundleKernel.lean) constructs bounded operators on product L² that smooth at fixed velocity or frame. It proves the spatial derivative estimate, restricted symmetry, exchange and strong convergence in this model. [GraphApproximation](Billiards/GraphApproximation.lean) obtains projected jet membership by rotating smooth inputs, integrating in the closed graph and passing to limits at a fixed radius.

## Remaining formalization work

For an arbitrary cone metric, one still needs to construct the measured disk and tip charts, prove uniform clearance from chart boundaries and align frames along paths from a base chart. For general polygons, the glued metric model still needs a compatible measured atlas of short developments. For convex polytopes the atlas construction is complete under the hypotheses of `Presentation`.

On the analytic side, local spatial regularizers have to be glued through chart transitions on the actual bundles. Their transport derivative, the density of supported smooth inputs and the graph relations must be checked for that construction. The appendix arguments and examples have partial coverage.
