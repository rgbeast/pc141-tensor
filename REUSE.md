# Shared proofs in Tensor Wightman and PC-141

**Lean 4.35.0 · Grigory I. Rubtsov · Historical extraction and current dependency**

[Tensor Wightman](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/README.md) now provides the general construction used on both sides of the [PC-141 word criterion](PC141Words.lean). The application still proves the physical implication from the normalized stress laws and a positive spin-two threshold. This extraction changes the proof dependencies. It supplies no new continuum Yang–Mills model or positive threshold.

## Comparison versions

The [source history](UPSTREAM.md) distinguishes the original Lean 4.35.0 port, a first extraction of shared code and an expanded extraction. The [historical comparison](audit/README.md) used a 287-module version of the tensor library for each of those three stages. The tables in this document cover 610 application modules common to them.

The release adds eleven [observation modules](observations/README.md) and uses a library with twelve more modules. Thus the [joint report](verification/combined-checks.txt) covers 621 application modules and 299 library modules. The [proof driver](verification/dependency.py) checks the exact [TensorWightman v1.0.0 commit](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1), its source digest and the dependency manifests.

## What is shared

| Construction | Source of the general result | Application use |
| --- | --- | --- |
| Schwartz estimates, evaluation and tensor density | [Evaluation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Evaluation.lean), [Kernel](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Kernel.lean) | [Schwartz integrals](upstream/ym-spin-two/SchwartzIntegral.lean), [density](upstream/wightman-pilot/PilotDensity.lean) |
| Fourier phases, time-last coordinates and continuation | [Fourier](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Fourier.lean), [Continuation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Continuation.lean) | [Fourier convention](upstream/wightman-pilot/PilotFourier.lean), [physical shifts](upstream/wightman-pilot/PilotShift.lean) |
| Motion, scalar measures, joint projections and vacuum | [Translation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Translation.lean), [Bochner](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Bochner.lean), [Spectral measure](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/SpectralMeasure.lean) | [Motion](upstream/wightman-pilot/PilotAdapter.lean), [spectral law](upstream/spectral/LawJoint.lean), [spectrum](upstream/spectral/LawSpectrum.lean) |
| Cyclic realization, fields, Poincaré action and uniqueness | [Representation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Representation.lean), [Uniqueness](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Uniqueness.lean) | [Cyclic vectors](upstream/reconstruction/ReconHilbert.lean), [word realization](upstream/reconstruction/ReconCanonical.lean), [original operators](PC141Operators.lean) |
| Cluster limits, local cyclicity and analytic propagation | [Cluster tests](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/ClusterTests.lean), [Reeh–Schlieder](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/ReehSchlieder.lean) | [Cluster comparison](upstream/cluster/ClustAgreement.lean), [local cyclicity](upstream/reeh/ReehCyclic.lean), [stress application](upstream/reeh/ReehGap.lean) |
| Euclidean displacements, including tied projections | [Euclidean shifts](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/EuclideanShift.lean) | [Physical heat operator](upstream/wightman-pilot/PilotShift.lean), [multipoint displacements](upstream/multipoint/MultiShift.lean) |

The application contains the stress tensor and its normalization, the local translation law, the spin-two test, the mass-gap argument, the limits specific to those laws and sharpness in the massive scalar model. The library continues to own the general fixed-insertion results. [StressRows](probe/StressRows.lean) specializes them to the gap criterion.

### A common heat operator

The library constructs `d.heat s` by [existence and choice](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Heat.lean). PC-141 uses [spectral multiplication with an energy floor](upstream/ym-spin-two/Diagonal.lean). At floor zero both act on the same spectral representation by multiplication by

$$
\exp\!\bigl(-\max(s,0)\max(0,e)\bigr).
$$

[`System.heatOp_eq_heat`](upstream/wightman-pilot/PilotShift.lean) compares the two almost-everywhere evaluation formulas for each vector and uses injectivity of the diagonal representation. This proves an equality of continuous linear maps for every real `s`. Both definitions give the identity at negative times by the chosen extension. The Euclidean displacement theorems still require nonnegative time increments.

The comparison needs the common spectral data, without any stress tensor or gap hypothesis. [`System.physical_heat`](upstream/wightman-pilot/PilotShift.lean) specializes it to `A.input.R.U 0 s = d.heat s`. Seven proofs use the library through this interface or a signature adjustment. They cover the ordered shift, vacuum, state, strict state, Euclidean shift, pure time and pure space. The last retains the named argument `A` for callers. The independent spatial-shift theorem does not require it. The [nine path checks](verification/Replay.lean) and [nine axiom reports](verification/heat-checks.txt) include both comparison lemmas and these seven applications.

### Adaptation at the public boundary

[Words](PC141Words.lean) uses the same Wightman conditions and components directly. [Operators](PC141Operators.lean) takes its vacuum and cyclic representation from the given model. The [action and tensor components](PC141Words.lean) are now the library action and the [components of the given Wightman system](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/TensorSchwinger.lean). The equality of translations and the identification of the generator still require proofs. In particular, reusing the cyclic data alone does not prove equality of the two Hamiltonians.

In the free model, [the scalar test and word](free/PC141FreeStress.lean) now occur where the proof of excitation first needs them. Their names and values are preserved. The same matrix element and variance inequality also prove [the transfer from low orders](free/PC141FreeFinite.lean). Only the one- and two-insertion readings enter this transfer. The public theorem keeps its hypothesis of agreement through order four.

### Results with different names

The [additional correspondences](audit/related.tsv) are outside the namespace inventory below. Twenty-two are direct applications, including fourteen definitions and eight theorems. Thirty-five others specialize a library result or use it in a longer argument. This list records the comparisons checked in this revision.

* The earlier [mass](upstream/spectral/LawGap.lean) and [energy](upstream/spectral/LawMixed.lean) windows use [the two library bands](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/MassBand.lean). The [application](PC141Gap.lean) sets the band parameter to $\delta/2$. The library supplies both openness proofs. The spin-two probe and the factor $1/2$ still come from PC-141.
* [Excited](PC141Edges.lean) is the library's [HasExcitation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/LocalExcitation.lean). The stress calculation in the free model supplies an explicit witness for this criterion.
* The [change from event coordinates to successive differences](upstream/multipoint/MultiSeam.lean) uses [gapsMap](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/EuclideanStates.lean). Stability of injectivity under small perturbations comes from [RationalDetermination](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/RationalDetermination.lean).
* The [Fourier limit of the approximate identity](upstream/wightman-pilot/PilotRealTest.lean) is the [centered integral limit](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Polarization.lean) applied to a continuous plane wave. Subtraction and complex scalar multiplication in [the joint spectral representation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/SpectralLimits.lean) give the subtraction, real scaling and complex scaling identities used with the physical stress.
* [Surface](upstream/ym-spin-two/Surface.lean) uses the same time-first coordinates as the library. The [causality argument](upstream/causal/CausalBoundary.lean) uses the same signed spacelike margin as [clustering](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Cluster.lean).

### Lorentz covariance in the application

The [time-first axes](upstream/ym-spin-two/Smooth.lean) use the same basis as the [vector labels](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/VectorAction.lean). The time-last formulation uses a permutation. [The Fourier response](upstream/shell/ShellResponse.lean) now uses the [library isometry](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Coordinates.lean) for this permutation. For the action on momenta the [mass-shell proof](upstream/covariance/CovarianceTest.lean) uses the [dual Lorentz action](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/SpectralCovariance.lean) and invariance of the pairing. The [Wick factors in the derivative calculation](upstream/wightman-pilot/PilotDPair.lean) come from the [same two-component Wick rotation](upstream/wightman-pilot/PilotTube.lean) as in the tube boundary proof.

The minus sign in the [boost convention](upstream/wightman-pilot/PilotNullTensor.lean) matters. For spatial direction $d$ and rapidity $a$, the label action at $-a$ represents the spacetime boost with parameter $d.\mathrm{param}(a)$. The proof applies `TensorLabels.boost_real` at $-a$ and uses $-d.\mathrm{param}(-a)=d.\mathrm{param}(a)$. It yields the coordinate-axis formula by specialization. The same file proves the identity of the real and complex matrix entries for an arbitrary proper orthochronous transformation.

For the free scalar and its rank-two stress tensor, [component_action](upstream/covariance/CovarianceComponents.lean) proves the full homogeneous Lorentz law from these entries. Both the earlier boost law and the [free-model distribution map](free/PC141FreeLabels.lean) now use that proof. The [general stress adapter](PC141Boost.lean) uses the same entries for its rank-two transformation. The [bilinear extension](upstream/covariance/CovarianceBlend.lean) and stress contraction share one construction from components. The earlier names for the bilinear map and the arbitrary-direction boost lemmas are now available in [PilotNullTensor](upstream/wightman-pilot/PilotNullTensor.lean).

### Two-momentum tests and Euclidean density

In [the two-momentum test space](upstream/ym-spin-two/Schwartz.lean), each factor is the library four-vector space. The iterated derivative and its target space now come from `SchwartzIntegral`. The [smooth cutoff](upstream/ym-spin-two/Cutoff.lean) uses the [library estimates](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Carriers.lean) at `Momenta`. The Haar measures agree by definitional equality. In particular, the bound for the derivatives of the cutoff holds with one constant for every set. The application specializes it to the mass shell and keeps the energy estimates that use the shell.

The [two Euclidean density proofs](upstream/ym-spin-two/TubeTotal.lean) now share `Family.total_of_boundary`. Both apply `Reeh.total_of_inner` and `Last.Total.test`. The analytic steps proving vanishing on the real boundary still depend on whether the input consists of all ordered smears or a selection of patch samples.

The [charge boundary estimate](upstream/charge/ChargeBoundary.lean) still has its own product-rule calculation. The [translation estimate](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Translation.lean) `Boundary.mul_jet` provides a bound for each fixed test. The charge argument needs the bounding constant to depend continuously on the test. Both calculations use `Boundary.delta_jet` and `Boundary.cost_le`.

### Pointwise bounded families

A convergent sequence of distributions is pointwise bounded. The [limit argument](upstream/limits/LimitsBaire.lean) applies [Schwartz.test_bound](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/UniformSchwartz.lean) and takes the neighborhood where the resulting continuous seminorm is less than one. This gives the same local bound without a second proof of uniform boundedness. The assumption of pointwise convergence supplies the bound on each test.

The [two-word kernel argument](upstream/multipoint/MultiNuclear.lean) uses the library Baire theorem for Schwartz spaces and Mathlib's `continuousLinearMapOfTendsto`. It applies to a normed target and a dense family of second arguments. The [weak integral proof](upstream/fock/FockBaire.lean) still establishes the local bound by closed sublevel sets of an integral. It then applies Mathlib's `LinearMap.clmOfExistsBoundedImage` to get continuity.

## Measurements

| Quantity | Original port | First extraction | Expanded extraction |
| --- | ---: | ---: | ---: |
| Tensor modules including the root | 287 | 287 | 287 |
| Earlier PC-141 modules | 587 | 587 | 587 |
| Earlier modules importing the library directly | 0 | 31 | 196 |
| Application modules including examples | 23 | 23 | 23 |
| Lines in all 610 PC-141 source modules | 73,775 | 68,454 | 59,296 |
| Shared names under the namespace substitution | 0 | 803 | 2,183 |
| Further forwarded proofs under that substitution | 0 | 6 | 162 |
| Safe declarations in joint replay | 22,969 | 21,437 | 18,906 |
| Theorem declarations in joint replay | 16,186 | 15,056 | 13,285 |

The 57 additional correspondences and the seven displacement results are outside the two name counts in this table. The original client already imported Tensor Wightman. The zeros in the first column refer to the later extraction from the earlier proof layers. The [source table](audit/changes.tsv) shows 299 modules changed since the port. The net reduction is **14,479 lines (19.6%)**, including 9,158 since the first extraction. Physical lines include comments, imports and whitespace. The count excludes verification tools, separate contracts and documentation. The kernel counts include generated declarations.

| PC-141 source group | Edited modules | Shared names | Forwarded proofs | Other correspondences | Net lines removed |
| --- | ---: | ---: | ---: | ---: | ---: |
| `wightman-pilot` | 78 | 954 | 8 | 11 | 6,068 |
| `multipoint` | 55 | 402 | 9 | 2 | 2,510 |
| `ym-spin-two` | 29 | 206 | 0 | 21 | 1,700 |
| `spectral` | 28 | 194 | 25 | 5 | 1,383 |
| `reeh` | 22 | 148 | 37 | 0 | 1,034 |
| `cluster` | 22 | 102 | 50 | 0 | 833 |
| `reconstruction` | 18 | 170 | 33 | 0 | 821 |
| Application clients | 8 | 0 | 0 | 8 | 54 |
| `charge` | 9 | 6 | 0 | 0 | 21 |
| `covariance` | 4 | 0 | 0 | 6 | 19 |
| `limits` | 5 | 0 | 0 | 1 | 12 |
| `shell` | 7 | 0 | 0 | 1 | 10 |
| `fock` | 3 | 0 | 0 | 0 | 8 |
| `ward` | 5 | 1 | 0 | 1 | 8 |
| `criterion` | 1 | 0 | 0 | 0 | 0 |
| `causal` | 1 | 0 | 0 | 1 | -1 |
| `dynamics` | 4 | 0 | 0 | 0 | -1 |
| **Total** | 299 | 2,183 | 162 | 57 | 14,479 |

The first four numeric columns count modules, shared names, direct proof references from the namespace inventory, and the separate 57 correspondences. A negative line count indicates additional lines in a group. The totals include modules with only import or qualification changes.

### How to interpret the counts

* The 2,183 shared names include 1,396 theorems, 700 definitions, 43 inductive types and 44 constructors. They come from 31 tensor modules. There are 1,418 explicit exports, 707 members resolved on library types, one instance and 57 retained data aliases. [The reachability table](audit/reach.tsv) records which names remain as local constants and which targets occur in client proofs.
* 162 additional theorems keep their earlier signatures and use the corresponding library result directly. The [binding list](audit/bindings.tsv) identifies them. The [comparison](audit/README.md) checks the actual applications and the types. The seven displacement proofs are counted separately.
* The [inventory](audit/overlap.tsv) contains 3,025 pairs under the namespace convention. It includes the 2,183 shared names, 162 forwarded proofs and six displacements. The vacuum lemma targets a differently named library result. The remaining 674 pairs are generated names. Each has a selected parent and a recognized suffix. Among the 3,025 pairs, 2,098 match an explicit source header under the textual test. That test misses some declarations and includes no measurement of mathematical difficulty.
* This inventory is scoped to a fixed namespace substitution. It cannot rule out other mathematical equivalences. The 57 names still present locally include compatibility names for the public interfaces and historical path checks. The remaining 2,126 old kernel constants from this group are absent. Some internal methods now require field notation or a `TensorWightman` name in place of the old fully qualified `SpinGap` name.

### Using earlier Lean names

The public `PC141.Tensor` theorems retain their names. For general results a new project can import Tensor Wightman on its own. Within PC-141 the [bindings](audit/bindings.tsv) and [inventory](audit/overlap.tsv) identify what an older proof should import or call.

| Earlier use | Current form |
| --- | --- |
| A word kernel on a vacuum functional `W` | Use `W.kernel` or `TensorWightman.QFT.Reconstruction.Functionals.kernel`. The [word interface](upstream/reconstruction/ReconWords.lean) keeps the type abbreviation. |
| A rewrite by the translation law for a cyclic realization | Use `TensorWightman.QFT.Reconstruction.Cyclic.translate`, as in [the cluster proof](upstream/dynamics/DynamicsMotion.lean). |
| A scalar spectral law `a.law u` | The [application name](upstream/spectral/LawJoint.lean) applies the corresponding library projection directly. |
| Spatial displacement using `M.os_space (A := A)` | The [application interface](upstream/multipoint/MultiShift.lean) still accepts this argument. General library users can invoke the theorem without a stress tensor. |

Four unchanged layer contracts need qualified names or field notation in their original imports. [PilotConventions](upstream/wightman-pilot/PilotConventions.lean) exports the existing boost action for the projected motion. [MultiTilt](upstream/multipoint/MultiTilt.lean), [LawBochner](upstream/spectral/LawBochner.lean) and [PilotWords](upstream/wightman-pilot/PilotWords.lean) export the quarter rotation, finiteness instance and smearing map. [LawComplex](upstream/spectral/LawComplex.lean) retains a reducible alias for the spectral measure so both qualified lookup and field notation work. The original contracts run without the optional import.

Existing developments can also use the optional `PC141Names` module generated by the comparison script. It restores 707 member spellings and one instance name by exporting them from their library namespaces. There are no new proofs or definitions in the module. To generate it from the two sibling Git checkouts, run the following command from their parent directory.

```sh
python3 -B pc141-tensor/audit/compare.py --emit-names > PC141Names.lean
```

Add the generated source at the root of a downstream Lean project that depends on the application. With `import PC141Names` the [consumer check](audit/compare.py) compares 2,367 old spellings with the library, covering all 2,183 shared names, 162 forwarded proofs and 22 other exact references. This test covers qualified lookup and reflexivity. It does not promise the same instance search or proof automation in arbitrary downstream files.

## What was checked

Of the shared library targets, the new proof graph reaches 1,943 from `PC141.Tensor.from_distributions` and 2,111 across the 163 client endpoints. PC-141 declarations refer directly to 1,079 of them. These counts measure references in the compiled proofs, including types and generated helpers.

The [comparison](audit/README.md) classifies 10,883 original noninternal names under `SpinGap` and `PC141`. Alongside 2,183 shared names it checks [6,340 retained signatures](audit/retained.tsv), including the values of 1,636 definitions. Each of the [2,360 generated names](audit/generated.tsv) has a classified parent. The kernel comparison covers the structure and recursor rules of all 182 inductive families, including 43 shared ones. Of the 163 named client results, 162 have identical type expressions after the selected renamings. For [PC141.Tensor.conditions](PC141Words.lean) the kernel verifies definitional equality. The 72 public and 944 earlier axiom reports agree in name, order and axioms with the original port. The [standalone consumer](verification/Reuse.lean) checks 73 definitional equalities, including the physical specialization at $\delta/2$. The audit tests 1,659 name pairs by reflexivity from a separate module. It also inspects proof bodies to determine which public names directly forward to the library.

All 27 client path checks and the earlier path lists remain unchanged. The full replay adds 48 checks. Nine cover heat and translation, three the scalar witness, eight specializations including the bounds in every model, seventeen the coordinates and covariance, eight the Schwartz estimates, cutoffs and density arguments, and three the Baire theorem on Schwartz spaces. Of the 2,255 required entries in the earlier path lists, 680 have an exact library implementation. The [resolver](verification/Forwarding.lean) requires the original constant to be that library constant applied to the same arguments in order. The [record](verification/library-paths.tsv) marks literal occurrences of the old name separately. For 16 shared roots the verifier also checks the path starting inside the library. It checks all 800 original exclusions plus 80 under the corresponding library names. [The Reeh–Schlieder examples](audit/README.md#checking-required-paths) illustrate why this distinction matters.

### Public statements

These examples are in `PC141.Tensor`. The [comparison table](audit/types.tsv) includes all 163 named client results. The [theorem guide](README.md#main-result) gives the hypotheses.

| Claim | Checked declaration |
| --- | --- |
| Gap from the input distributions | [`from_distributions`](PC141Tensor.lean) |
| Universal statement in every admissible model | [`all_models`](PC141Gap.lean) |
| Reduced spectrum and the probe edge for an excited model | [`exact_spectrum`](PC141Operators.lean) |
| Stress and charge through order four | [`low_orders_iff`](PC141LowOrders.lean) |
| Certification at the limiting threshold | [`InteriorCutsAt.certify`](limits/PC141Endpoint.lean) |
| Mass gap from three fixed-insertion rows and the low-order laws | [`StressRows.gap_of_trials`](probe/StressRows.lean) |
| Sharpness in the massive free scalar model | [`Free.saturation`](free/PC141Free.lean) |
| Sharpness with a fixed first insertion | [`Free.fixed_saturation`](probe/StressRows.lean) |

These checks compare the statements of the two Lean 4.35.0 editions. The hypotheses needed for the Yang–Mills application, including the existence of a continuum theory with the prescribed stress tensor and a positive spin-two threshold, remain open here.

## Reproduction

The [build instructions](README.md#reproduction) cover the current Lean proofs. The [audit procedure](audit/README.md#checks-available-from-the-public-release) includes a separate check of the published tables. Recomputing the comparison between the historical kernel objects requires [archived builds](audit/README.md#historical-comparison-with-the-archived-checkouts).
