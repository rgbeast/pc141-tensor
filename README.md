# A sharp spin-two criterion for the physical mass gap from tensor Wightman data

**Grigory I. Rubtsov** · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

[Paper (PDF)](paper.pdf) · [Supplement (PDF)](probe/fixed.pdf) · [Section guide](paper/README.md) · [Lean source map](paper/lean-map.md) · [Verification record](verification/combined-checks.txt) · [Reproduce the checks](#reproduction)

**When does a gap in one stress correlator force a gap in the full physical spectrum?** In a four-dimensional tensor Wightman theory, assume a symmetric conserved stress tensor generates local time translations on every field in a cyclic family. If its timelike spin-two measure vanishes on $(0,\delta)$ for $\delta>0$, then the Hamiltonian on the vacuum complement has spectrum contained in $[\delta/2,\infty)$. The massive free scalar attains this factor.

This is a conditional result for [Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141). Its application to Yang–Mills theory still requires a physical continuum vacuum, the field identification, the local stress and charge laws and a positive spin-two threshold in that same phase.

| Where to start | What to look for |
| --- | --- |
| [The main theorem](PC141Tensor.lean#L40) and [its spin-measure formulation](observations/PC141SpinCut.lean#L63) | The hypotheses, the cyclic realization and the spectral conclusion |
| [Sharpness](observations/PC141SpinCut.lean#L95) and [exact spectrum](PC141Operators.lean#L83) | The equality example and the two mass edges |
| [Observation guide](observations/README.md) | One shear function on a window, one generally nonlocal test for a fixed cut, and stability under limits |
| [Lean 4.35.0 report](verification/combined-checks.txt) | 920 modules, 19,481 safe declarations including 13,710 theorems, and the axiom closure |

[TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1) supplies reconstruction from mixed distributions. The [companion paper](https://github.com/rgbeast/TensorWightman/releases/download/v1.0.0/paper.pdf) and [its submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/12354) describe that general result. This repository proves the stress-specific implication. See the [dependency boundary](REUSE.md) and [source history](UPSTREAM.md).

Section 13 identifies the extent of the Lean proofs. In particular, the [analytic matching lemma](observations/PC141MassMatching.lean#L345) is formalized. Its free-multiplet application, the measurement-error estimate in Section 12.3 and Appendices A and B are proved in the paper.

## Main result

Choose a set of species, a finite tensor rank for each species and one rank-two species $T$. Let $D$ contain scalar tempered joint distributions for every ordered tuple of components, including mixed tuples. [`from_distributions`](PC141Tensor.lean#L40) assumes

* `ComponentData.WightmanAxioms D`, including positivity of finite sums, covariance, locality, spectrum, normalization and clustering
* [`Equations` and `Charge`](PC141Stress.lean), giving symmetry and distributional conservation of $T$ and the local translation commutator for every generating component
* `0 < δ` and `Threshold ht D δ`, the PC-141 spin-two test on the stress two-point functions.

It constructs a cyclic model with a strongly continuous Poincaré action, recovers every joint test and proves uniqueness up to a vacuum and field intertwiner on the polynomial cores. [`in_model`](PC141Tensor.lean#L35) proves the same gap conclusion in **every** model representing the input distributions.

$$
P\{p\ne0:p^2<(\delta/2)^2\}=0,\quad
P\{0<p^0<\delta/2\}=0,\quad
\langle u,Hu\rangle\ge(\delta/2)\|u\|^2
\quad(u\in\operatorname{Dom}H,\ u\perp\Omega).
$$

The reduced Hamiltonian spectrum is contained in $[\delta/2,\infty)$. The mass exclusion covers nonzero lightlike momenta. The strict inequality leaves the edge itself available. `Gap M δ` takes the **probe threshold** as parameter. The physical lower bound is $\delta/2$.

With a nonzero vacuum complement (`Excited D`), [`exact_spectrum`](PC141Operators.lean) gives $0\le m\le\Delta_2\le 2m$, the entire reduced energy spectrum $[m,\infty)$ and a least probe mass $\Delta_2$. This comparison allows $m=0$. It uses the equations and charge with no positive threshold assumed. [`gram_edge`](PC141Tensor.lean) reads the energy edge from the full rational Euclidean reflection matrix.

The implication is independent of the gauge group. The physical targets on the [Yang–Mills map](https://openrsi.foundation/openrsi-physics/yang-mills/) are YM-E5 and YM-E11. Identifying the fields in the continuum phase belongs to YM-D15. This work follows [Stage I](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218), which already proved the continuation and truncation estimates from additional data. Here the Lean proof also constructs the required spectral and Euclidean inputs and derives the signed flux identity from a local energy charge. The [earlier sharp bound](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925) and the relation to [phase transfer](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096) are discussed in the paper.

## Applications and subsequent developments

The [TensorOS preprint](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/paper.pdf) and
[Euclidean application](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/applications/PC141OS.lean#L57)
give a route to this theorem from suitable Schwinger functions.

1. [TensorOS](https://github.com/rgbeast/TensorOS) reconstructs the mixed
   Wightman distributions from the Euclidean hierarchy.
2. [TensorWightman](https://github.com/rgbeast/TensorWightman) gives
   the [physical Hilbert space and field operators](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/TensorReconstruction.lean#L114).
3. With a symmetric conserved stress tensor normalized by the local
   charge law and a positive spin-two threshold $\delta$, the
   physical gap is at least $\delta/2$.

See the [combined verification](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/verification/combined-checks.txt)
and the [original spectral argument](https://github.com/rgbeast/ym-spin-two).
Constructing this hierarchy and establishing these physical assumptions
in a common continuum Yang–Mills phase remain open here.

## How much of the hierarchy is used?

[`low_orders_iff`](PC141LowOrders.lean) reduces the stress and charge inputs to scalar residuals through order four. For compactly smeared fields it suffices to test the squared vacuum norm of each residual. The stress symmetry and conservation residuals are linear. The local Ward residual is quadratic. Local separation of the vacuum then gives the identities with arbitrary spectators. The allowed plateaus, normalization of the time smearing, neighborhoods and test quantifiers are retained in `ShortCharge`.

The [finite comparison](PC141Finite.lean) and [edge comparison](PC141Compare.lean) use this reduction.

| Matching data | Consequence |
| --- | --- |
| `SameThrough D B 4` | Transfer of `LowOrders` and the two-point probe. A target realizing $B$ inherits the bound from the scalar tests on $D$. |
| Rational Euclidean reflection matrix through degree two on each side, for two Wightman families | Equality of all mixed distributions through order four, followed by the same transfer. |
| The preceding reflection agreement and `LowOrders` on one side | Existence of a positive physical gap is equivalent. Each physical lower bound $b$ gives $b/2$ on the other side. If excited, both have the same probe edge and $m/2\le m'\le2m$. |
| Full reflection matrix on the windows | The standalone library determines all distributions and unitary equivalence on cyclic cores. |

With the [single-pair determination theorem](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/FINITE.md) the five groups $(0,0),(0,1),(1,1),(1,2),(2,2)$ suffice for the order-four comparison. Each group uses every corresponding tuple and rational point in its windows. The comparison leaves the higher orders open. The two physical edges need not be identified by the theorem. A bounded-class estimate for noisy observations is available in the standalone package.

### One shear function and one linear functional

The [one-row proof](observations/PC141Shear.lean) recovers every cut from a single complex autocorrelation of $T_{12}$ with one event fixed. The other event varies over the rational points of an open Euclidean window with spatial as well as temporal variation. Two opposite boosts recover the required mixed terms. If the normalized stress laws hold in both models, equality of this function gives the same spin edge and the factor-two comparison of physical edges.

For a fixed $\delta>0$ the [single-test theorem](observations/PC141SingleTest.lean) uses just one joint Minkowski Schwartz test of the shear distribution. With finitely many species, [fixed local residuals](observations/PC141LocalTests.lean) can be added to give a continuous complex-linear functional of orders two through four, nonnegative on the Wightman class. Its zero set on that class is exactly the certified hierarchies at this cut. These statements presuppose admissible data. A finite truncation on its own need not extend to a Wightman hierarchy.

The [mass-matching lemma](observations/PC141MassMatching.lean) is formalized in Lean. Section 11 applies it to finite free multiplets. Appendices A and B establish a bounded-time obstruction and a quantitative bound on the number of heavy species in the additive problem. These applications and extensions are paper proofs. Their observation models exclude general joint Schwartz pairings of unbounded time support.

## Sharpness

[`Free.saturation`](free/PC141Free.lean) supplies actual input distributions for every $m>0$ from the massive scalar field and its normalized stress tensor. The full joint spectral support is the vacuum, the positive mass-$m$ shell and the future continuum from mass $2m$. The reduced energy spectrum is $[m,\infty)$ and the probe mass set is $[2m,\infty)$. This realizes the coefficient $1/2$. `Free.gram_saturation` verifies the sharp bound for the reflected criteria.

[`Free.degree_two_saturation`](free/PC141FreeFinite.lean) gives the same reduced energy spectrum and probe mass set for any admissible target agreeing on the degree-two reflection submatrix. The scalar two-point function gives the upper bound on the energy edge. The stress implication gives the lower bound. The full joint support assertion above uses the full free-field data.

[Free.balanced_saturation](probe/PC141SharpTrials.lean) proves the same physical and probe edges from the five groups alone. A finer [test for the probe](probe/README.md) uses only the four ordered pairings of $T_{12}$ and $T_{02}$ with one insertion on each side. For the exact massive scalar stress readings, the threshold trials are feasible precisely for $0<\delta\le 2m$. For $\delta>2m$ and each proposed envelope on the two one-field diagonal forms, finitely many pair readings with a positive error margin separate the target from every Wightman competitor with that envelope and threshold.

[Free.fixed_saturation](probe/StressRows.lean) recovers the same sharp energy and probe edges when the first event on the left is fixed in each nonempty left tuple of the five groups. For **the threshold alone**, the [three-row test](probe/README.md#three-rows-with-a-fixed-first-event) fixes a left event for each selected stress component and retains three functions of a rational right event. The physical gap still requires the stress equations and charge. The [short note](probe/fixed.pdf) describes the different roles of the two tests. The subsequent [one-row result](observations/PC141Shear.lean) further reduces the three functions to one.

## What survives a limit?

The [stability results](observations/PC141Stability.lean) distinguish weak convergence to a given Wightman hierarchy, convergence to a raw distributional family and selection of one limiting hierarchy. [Three examples](observations/PC141Counterexamples.lean) show the differences. See Section 10 of the paper for the exact order of the quantifiers.

The [weak-limit argument](PC141Limits.lean) allows different Hilbert spaces, time smearings, spatial plateaus and charge neighborhoods. `Approximants` requires Wightman data, `LowOrders` and a common positive probe threshold $\delta$. Weak convergence on all joint tests then gives the Wightman axioms and the physical bound $\delta/2$ in the limit. Apply the spin-two theorem to each approximant and use the [isolation criterion](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/GapCriterion.lean) in the limit.

The [normalization theorem](limits/PC141Closure.lean) propagates the local Ward law to a common window. The auxiliary hypothesis `LimitingCharge` of the shorter proof follows. The probe pairing against a compact spectral cutoff is a fixed combination of four two-point tests. `Certified ht D δ` bundles the Wightman axioms, stress laws, positivity of $\delta$ and the threshold. With an admissible target, `Certified.closed_through` passes certification using weak convergence only through order four. For the threshold alone, `threshold_closed_through` uses order two.

### Interior thresholds

[InteriorCutsAt](limits/PC141Endpoint.lean) requires $\delta>0$ and, for every $0<b<\delta$, frequent occurrences of certification at $b$. For sequences this means arbitrarily late occurrences. The chosen indices may depend on $b$. The original family can lack a common physical gap.

* **Prescribed target.** For a Wightman target, `certify` uses weak convergence through order four. Given kinematics at every index and diagonal bounds only through degree two, `certify_entries` uses convergence of any reflected readings covering the five orders to the target values. `InteriorCuts.finite_gap` uses this conclusion with the degree-two Gram matrix.
* **No prescribed target.** Given diagonal bounds at all orders, `cluster_point` obtains a full certified limit along a refining ultrafilter. `completion` additionally assumes kinematics at each index and convergence of selected entries covering orders zero through four. The original net converges weakly through four. All Wightman completions of these low orders have the same stress laws and threshold. The theorem allows arbitrary species. Countability is used for a subsequence assertion.
* **All orders.** Convergence of the full vacuum row and the diagonal bounds for Wightman approximants give a unique weak limit. The interior cuts certify it at the endpoint. See [the sparse-cut examples](examples/PC141Interior.lean) for the full, degree-two, balanced, prescribed, finite observation and analytic versions.

The reusable [Gram convergence theorems](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/GramLimits.lean) now belong to the standalone library. Its [finite-order results](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/LIMITS.md) remove the previous common gap and countability requirements for identification and weak convergence.

### Finite experiments with admissible witnesses

Fix a Wightman target. For each $0<b<\delta$ choose a common diagonal envelope through degree two. Require that every finite selection of the balanced readings through order four can be matched to any positive tolerance by some admissible hierarchy certified at $b$ under that envelope. The hierarchy can vary with the request. [finite_cuts_iff](limits/PC141Experiments.lean) proves that this condition, together with $\delta>0$, is equivalent to certification of the target at $\delta$. If the physical bound fails, `finite_obstruction` gives an interior cut at which each proposed envelope admits a finite separating request.

`InteriorCutsAt.analytic_gap` also permits the target to be supplied by holomorphic functions satisfying the [analytic axioms](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TUBES.md). It assumes interior certificates for the approximating theories. The comparison uses analytic representation through order four, a uniform short-ray estimate at those orders and convergence of the balanced readings.

## Finite trials with scalar unknowns

[Scalar.Law](limits/PC141Scalar.lean) writes the squared symmetry and conservation residuals, the normalized charge residual and the spin cutoff as scalar equations. Their values are linear combinations of packet evaluations through order four. The proofs of equivalence use the full Wightman laws.

`Scalar.Trials ht δ P` combines positivity of $\delta$ with [finite scalar feasibility](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/EXISTENCE.md) for these equations and additional observations $P$. This time only finitely many numbers are assigned at any one stage. The laws at all orders, a common continuity envelope and a cluster schedule are essential. The physical mass gap follows from the PC-141 theorem. The separate low-energy isolation criterion is absent from this proof.

| Lean result | Consequence |
| --- | --- |
| `Scalar.trials_iff` and `Scalar.Trials.reconstruct` | Equivalence with existence of a certified hierarchy satisfying $P$, and reconstruction with physical bound $\delta/2$. |
| `Scalar.rational_criterion` | For countably many species, choose a countable subset of the additional laws and observations. At positive $\delta$, finite Gaussian rational trials are equivalent to existence of the certified system. |
| `Scalar.excited_iff` | Add a nonzero centered variance observation for one word to require an excited sector. |
| `Scalar.balanced` | Feasibility for a supplied table on the five groups gives existence and transfers certification to all systems with those readings. |
| `Scalar.analytic` | At all balanced orders the exact readings also acquire a holomorphic interpolant satisfying the analytic axioms. |
| [`StressPair.gap_of_trials`](probe/PC141TwoPoint.lean) | For just the two stress components, a target with matching readings inherits the physical bound provided it has the normalized stress laws. |

These criteria have no numerical decision procedure. A Wightman or trial construction for a Yang–Mills phase remains to be found.

## Proof path

1. [Words](PC141Words.lean) uses the library's vacuum functional, label action, Wightman conditions and field components directly. [Boosts](PC141Boost.lean) proves the spanning and real boost laws for the component basis.
2. [Stress](PC141Stress.lean) extends identities to arbitrary linear combinations of spectator labels. [Gap](PC141Gap.lean) applies the PC-141 theorem on words and transfers both exclusions via spectral tests on the open [mass and energy bands](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/MassBand.lean) at $\delta/2$.
3. [Edges](PC141Edges.lean) and [operators](PC141Operators.lean) compare the two spectral descriptions and identify the time generator on its full domain. The model supplies the vacuum and cyclic representation. The [heat identity](upstream/wightman-pilot/PilotShift.lean) lets the application use the general [Euclidean shifts](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/EuclideanShift.lean) with its physical evolution.
4. The [public statements](PC141Tensor.lean) combine existence, joint recovery, uniqueness and the bounds. The [external contract](verification/Contract.lean) tests applications.
5. The [massive scalar example](free/PC141FreeStress.lean) proves a single variance inequality for the scalar insertion. The [low-order criterion](free/PC141FreeFinite.lean) transfers this witness to any family agreeing through order four. Both enter the [sharpness tests](verification/FreeContract.lean).
6. The [limit contract](limits/Contract.lean) tests charge closure, the limiting gap, the fourth-order completion, finite experiments and scalar trial criteria.
7. The [stress pair contract](probe/Contract.lean) tests the two-component restriction and the fixed-row criterion at the massive scalar edge.
8. The [observation contract](verification/Observations.lean) checks the single-shear criterion, fixed local residuals, exposed linear test, limit results, examples and mass matching. See the [observation guide](observations/README.md).

## Reproduction

Use Lean 4.35.0, Git and Python 3.11 or later (Python 3.10 also works with `tomli`). The only direct Lake dependency is [TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1). Both the [configuration](lakefile.toml) and [manifest](lake-manifest.json) select commit `29dc10e95a256338594ace80c7468d945cf5fea1`. The [proof pin](verification/tensor-pin.json) also fixes the library input digest, build driver and permitted direct imports in the earlier proof layers.

To check this release, start in a fresh clone. The [release page](https://github.com/rgbeast/pc141-tensor/releases/tag/v0.1.0) also provides both PDFs. The [checksums](SHA256SUMS) cover the papers and five Lean reports.

```sh
git clone https://github.com/rgbeast/pc141-tensor.git
cd pc141-tensor
git switch --detach v0.1.0
sha256sum --check SHA256SUMS
```

Choose one of the two verification methods below. Both compile the project and check it in the Lean kernel. For a lighter check of the recorded input digests and proof links, prepare the library with `python3 -B verification/dependency.py --fetch` and run `python3 -B paper/links.py`. See the [paper build instructions](paper/README.md) to reproduce the PDF. A digest check alone cannot verify a proof.

### Standard Lake installation

From this directory, prepare the dependencies and run the complete check. The first command accesses the network. Both checks use the package directory of this application.

```sh
lake exe cache get
python3 -B verify.py --lake-deps --match
python3 -B verification/lake_graph.py --lake-deps --contract
```

A conventional `lake build` builds the public targets for use in other Lean files. The kernel verifier performs its own compilation. Run the optional `--contract` check before building ordinary Lake objects, since it insists on finding the verified objects first on the search path.

### Prepared dependencies

If `LEAN_ENV` points to an existing Lean installation with `toolchain/bin/lean` and a compiled Mathlib checkout at `mathlib4`, use the following alternative. The [first command](verification/dependency.py) fetches only the pinned library when absent. It never replaces an existing checkout. The remaining commands work offline and share the external package objects.

```sh
python3 -B verification/dependency.py --fetch
python3 -B verify.py --lean-env "$LEAN_ENV" --match
python3 -B verification/lake_graph.py --lean-env "$LEAN_ENV" --contract
```

The [graph check](verification/lake_graph.py) compares every direct import with Lake, then runs a main consumer and the [observation contract](verification/Observations.lean). It writes the prepared package locations only to the ignored `.lake/shared-packages.json`. When using a shared installation, pass that file to further Lake commands with `lake --packages=.lake/shared-packages.json --no-build`.

For a separate check of the tensor library and its ten examples with this prepared installation, run `python3 -B .lake/packages/tensorWightman/verification/verify.py --lean-env "$LEAN_ENV" --match`. The [historical comparison](audit/README.md) documents a separate migration audit using archived source trees. To check the consistency of its published tables offline, run `python3 -B audit/tables.py`. All inputs to the current proof check are available through the public repositories.

### What is checked

The [driver](verification/combined.py) validates the module inventories and checks the exact tensor revision, the proof digest and the list of library imports in the earlier layers. These layers cannot import a client module. The [kernel replay](verification/Replay.lean) reads the complete split Lean objects, including private proof bodies. It checks the safe declarations of 299 library modules, 587 earlier PC-141 modules, 23 application modules and 11 observation modules. The initial kernel environment contains only external dependencies. The verifier permits only `propext`, `Classical.choice` and `Quot.sound` as axioms in the full closure, and rejects dependencies on excluded unsafe or partial project declarations.

For repeated declarations the verifier compares the full kernel data, including the proof terms. It reads each replayed declaration's direct dependencies once. The proof-path checks stop at imports, since the initial environment cannot refer to the new project constants. The axiom check follows the complete transitive closure through the imports.

The [joint report](verification/combined-checks.txt) covers 163 named application theorems and 27 application paths. The [earlier checks](verification/LayerChecks.lean) retain their 677 name checks, 976 theorem checks and 120 paths with 2,255 required entries and 800 exclusions. Some entries recur in different tests or within a list.

* Where a checkpoint now calls the library, [the verifier](verification/Forwarding.lean) first checks that its complete body is the library constant applied to the same arguments in order. It checks the path to that implementation. The [path record](verification/library-paths.tsv) identifies 16 such roots, 680 required entries and 80 additional library exclusions. Its last column records whether the earlier name itself still occurs on that path. All 800 original exclusions remain in force.
* Nine further checks follow the heat and translation proofs. Three check the common scalar witness. Eight check further specializations, including the mass and energy bands in every model. Seventeen trace coordinates, the two boost conventions, the Wick factors and the Lorentz action on components. Eight check the Schwartz estimates, cutoffs and Euclidean density proofs. Three trace the applications of the Baire theorem for Schwartz spaces. A [separate consumer](verification/Reuse.lean) tests 73 definitional equalities and produces [nine axiom reports](verification/heat-checks.txt).
* Four consumer files and the [interior example](examples/PC141Interior.lean) produce 72 public axiom reports. The [18 earlier contracts](verification/layers) produce [944 reports](verification/layer-checks.txt). The [declaration comparison](audit/README.md) tests their statements against the verified pre-extraction build.
* The [observation report](verification/observation-checks.txt) contains 119 additional axiom reports. The replay also checks twelve dependency paths in this layer.

The results have the hypotheses in the indicated theorems. See the [standalone guide](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/verification/README.md) for the kernel and external trust assumptions.

### Options

* `--tensor-root DIR` remains available for compatibility. It must resolve to the same Git checkout in `.lake/packages/tensorWightman` that Lake uses. The verifier and library sources are part of the recorded inputs.
* `--archive FILE` is an optional provenance check for holders of the historical 4.12.0 source archive described in [UPSTREAM.md](UPSTREAM.md).
* `--through compile` stops after compilation. `--through kernel` also runs replay.
* `--quick` replays only the client over the trusted, compiled libraries and runs its contracts. This is a development check.
* `--resume` trusts matching local checkpoints in `.lake/packages/tensorWightman/.lake/verify`, `.build/verify` and `.build/observations`. A change to the sources, dependency keys or any compiled part invalidates the corresponding checkpoint. Replay is always performed on a complete run.
* `--match` checks all five reports against the recorded bytes and fails on any difference. Both `--match` and `--save` require full verification.
* `--save` writes the five reports only after a complete joint check. The input digests cover Lean sources, build configuration and verifier files. The report itself and the documentation are excluded.

The older entry points `verify.py`, `limits/verify.py` and `examples/check.py` now call the combined driver. The free-field, limit and probe modules are always included. The earlier flags `--free`, `--probe` and `--name full` remain accepted at the corresponding entry points.

## Citation and licenses

Grigory I. Rubtsov (2026), *A sharp spin-two criterion for the physical mass gap from tensor Wightman data*, [pc141-tensor v0.1.0](https://github.com/rgbeast/pc141-tensor/releases/tag/v0.1.0). The [citation file](CITATION.cff) distinguishes the paper from the software. See the [work log](log.md) for the development and checks, including the role of OpenAI Codex.

The code is available under [Apache-2.0](LICENSES/Apache-2.0.txt). The paper, supplement, documentation and reports are available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). [LICENSE](LICENSE) gives the scope of each grant and the attribution.
