# Comparing the verified PC-141 developments

The [extraction report](../REUSE.md) describes the mathematical boundary between the library and the application. The audit has two questions. Which old constructions now use the library? Did the types and data of the remaining declarations change? The [Lean diagnostic](Audit.lean) reads compiled objects after verification. The proof modules and the kernel replay do not import it.

## Checks available from the public release

The [joint verification](../README.md#reproduction) checks the proofs of the current application. It does not require an earlier application, a Git bundle or the original Lean 4.12.0 archive. The 610 application modules common to both editions and the eleven additional observation modules all enter the kernel replay.

To inspect the historical evidence without the archived trees, run the following from the application root.

```sh
python3 -B audit/tables.py
```

The [offline check](tables.py) uses the source inventory and the published tables. It checks the changed line counts, the partition of the 10,883 original names, the recorded type and value comparisons for the retained declarations, the shared-name maps and the use counts. This checks consistency of the records. Recomputing the old kernel expressions requires the archival inputs described below.

### Small controls

After preparing the pinned dependency, the following tests run independently of the old repositories.

```sh
python3 -B audit/test_dependency.py
python3 -B audit/test_compare.py
```

The [dependency controls](test_dependency.py) use a temporary clone under `.build` and leave the working package untouched. They cover the expected package and ten invalid cases, including a local path override, a wrong Git revision, changed sources, mismatched transitive pins and incorrect digests.

The [comparison controls](test_compare.py) use Lean 4.35.0 and its standard library. Use `--lean PATH` to select a specific Lean binary. The examples are built under `.build`.

* Two expressions agree after expanding generated proofs. A different value at the same type and a changed theorem statement both fail.
* The test distinguishes an exact call, a computation using that call and a name mentioned only in a type. A record and its recursor agree. An extra field in a second record changes the constructor and the reduction rule. Local controls also exchange two fields of the same type and reorder constructors. The comparison catches the changed projections and ordered recursor rules.
* The path resolver accepts exact forward references and leaves a local name alone if it has no library counterpart. It rejects a missing name, swapped arguments, a definition with an added zero and a proof that merely uses the library theorem.

## Historical comparison with the archived checkouts

This section records how the tables were generated. The historical tags and the old compiled objects are outside the public release. The tables are included here so that the scope of the comparisons and the classification of individual declarations can be inspected.

The comparison used verified objects for the original Lean 4.35.0 application and its original library, both at the archived tag `lean-4.35.0-baseline-20261227`. The [reference identifiers](baseline.json) fix the application revision, proof inputs, Lean source digest and joint report. The two versions of the library have different module inventories. Each is checked against its own report. The eleven observation modules are specific to the current application and are outside this comparison.

Holders of the archived trees can set `BASE_APP` and `BASE_TENSOR` to those verified checkouts. Run the [combined check](../README.md#reproduction) with the same prepared Lean installation first.

```sh
python3 -B audit/compare.py --baseline "$BASE_APP" --baseline-tensor "$BASE_TENSOR" --lean-env "$LEAN_ENV"
```

The command regenerates eight tables in memory and compares them byte for byte with the files here. It checks the current proof digest, [eight client edits](adapters.json) and the verification checkpoints for both applications and libraries. Each checkpoint covers the toolchain, dependency keys, source and five object parts.

### Earlier toolchain

The [port check](port.py) reads Git archives at `lean-4.12.0-review-20261227` and `lean-4.35.0-baseline-20261227` in both development histories, together with the historical application commit `c31b1ca`. It needs no Lean installation. For the second command, `ROWS` names the archived directory of the three fixed-insertion sources.

```sh
python3 -B audit/port.py --client-history "$BASE_APP" --tensor-history "$BASE_TENSOR"
python3 -B audit/port.py --client-history "$BASE_APP" --tensor-history "$BASE_TENSOR" --rows "$ROWS"
```

The first command covers the 893 paired modules present in Git. The second also checks the three originally separate files against the [source manifest](../verification/upstream.json) and includes them in the comparison. The 897th module, [Evaluation](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Evaluation.lean), is new in the 4.35.0 library.

The full scan matched 12,249 named headers and 3,083 section commands across 896 pairs. The [differences](port.tsv) comprise 158 changes in written headers, ten switches from `def` to `theorem` for propositions, 19 changes in section commands and five new declarations in paired files. No matched name lost an occurrence in its source module. The 275 named headers and 56 section commands in the 23 application modules were unchanged. Among the other changes, smoothness uses the new `∞` notation, the Fourier map uses `FourierTransform.fourierCLE` and the two symmetry statements spell out the implication. The script checks the spelling changes against a short explicit list.

This comparison is a text inventory. It matches module, written name and occurrence for column-zero declarations of the listed kinds. It stops at the first assignment, structure body or next command, normalizes spaces, and records section variables and the `include` and `omit` commands separately. It can miss implicit arguments, changes within structures, generated names and changes caused by notation or type classes. It makes no cross-version claim of kernel identity. The kernel comparison below uses the two verified releases **on the same Lean 4.35.0 toolchain**.

## Method

### Proof objects

The audit reads complete split modules, including private proof bodies. It skips unsafe and partial declarations. The joint kernel replay independently verifies that no safe declaration depends on them. Edges record direct uses in types and bodies. Reachability includes generated declarations and measures the actual proof dependencies. It says nothing about logical necessity.

1. In the reference environment both the original local names and their proposed replacements are available. For candidate discovery replace `SpinGap.Pilot` by `TensorWightman.QFT` and the remaining `SpinGap` roots by `TensorWightman`. The narrower comparison uses just the selected declarations and the recursion helpers. It checks each selected type and each definition body. It also checks the old statements of the 162 theorems now forwarded directly to the library.
2. Import the current environment and read the original objects as data. Replace only the listed shared names and helpers, including the type names in projections. Compare the original types against the actual library declarations and the retained declarations against their counterparts in the application. The audit checks the parameters, indices, constructor lists, field counts, recursor types and ordered reduction rules of all 182 families, including the 43 shared ones. The comparison of the 43 shared recursors and 16 additional helpers for recursive definitions is separate from the shared name count.
3. Verify the direct calls in the new graph, including the 57 data aliases and all 162 forwarded proofs. For these 219 declarations, reduction of the outer eta expansion must give the library constant at the original universe parameters. The seven displacement results have an independent test for direct use of the library theorem and for preservation of their original types. The [joint replay](../verification/Replay.lean) checks the paths through the physical operators. A second list of [57 related results](related.tsv) requires 22 exact applications and 35 uses of the library constants in definition or proof bodies. It covers names outside the prefix substitution. The module column gives the original location. For example, `Full.vector` moved from [PilotRealBoost](../upstream/wightman-pilot/PilotRealBoost.lean) to [PilotNullTensor](../upstream/wightman-pilot/PilotNullTensor.lean) so the axis case can use the general boost law. The consumer table gives the current module.
4. Compile a separate consumer of the complete application. It tests 1,418 exports, 57 aliases, 162 proof names and 22 additional exact applications against the library by reflexivity. For theorem names this exercises name resolution and types. Proof irrelevance makes the direct call check in step 3 important.
5. Compile the optional [compatibility module](../REUSE.md#using-earlier-lean-names) generated from the binding list. A second consumer imports only this module. It repeats the 1,659 lookup checks and adds 707 members on shared types and one instance. There are 2,367 qualified lookups in this second test.

### Statements and values

The textual inventory recognizes named local instances, including the regularity and negation-invariance instances for the Haar measure. This accounts for two extra header matches in the original source compared with the earlier audit. The kernel comparison is independent of this count.

The five public consumers, the 18 earlier consumers, the layer lists and the portion of the replay from the named endpoints through the client path tests are unchanged byte for byte. All 72 public and 944 earlier axiom reports must agree in name, order and axioms. Of the 72 public names, 61 already belong to the 163 client endpoints. The other 11 are six interior tests and five library convergence results. Twenty earlier results are declared in the [Stage I contract](../verification/layers/StageOne.lean). It is recompiled on each side, outside the 897 proof modules, and omitted from the direct-user counts.

The [retained comparison](retained.tsv) and the shared declarations account for all 10,883 safe original names in the 610 modules under `SpinGap` or `PC141` that pass Lean's `!isInternalOrNum` and `!isImplementationDetail` tests.

| Disjoint group | Names | Check |
| --- | ---: | --- |
| Shared with Tensor Wightman | 2,183 | Declaration types, definition values and inductive data as appropriate |
| Retained with a matching source header | 5,414 | Types and definition values, including 139 inductive types |
| Additional members of inductive types | 644 | Types and definition values, including projections |
| Additional constructors | 142 | Types, parent, position, parameter and field counts |
| Additional local recursors | 139 | Types, family data and reduction rules |
| Instance with an inferred name | 1 | Statement of the [finite measure instance](../upstream/ym-spin-two/Slab.lean) |
| [Generated names](generated.tsv) | 2,360 | Parent and allowed suffix |

There are 6,340 retained names in the five local groups, including 1,636 definitions checked for equality of values. These groups include the 17 adapter definitions and two propositional adapters. The written-header test matches names in column-zero declarations and can miss attributes and qualified syntax. The classification checks the entire stated inventory independently of whether a header matched. It rejects a leftover name unless a recognized compiler suffix relates it to a shared or retained parent. A generated name need not survive under the old spelling. The 674 generated pairs in the [overlap inventory](overlap.tsv) form a subset of the 2,360. The audit compares the 43 shared recursors and the selected recursion helpers separately. Six of these helpers have internal names, outside the inventory.

The classification covers the original names in the two specified namespaces. It does not compare every possible expression a downstream user might elaborate. In particular, it does not test the behavior of every inherited instance, tactic or simplification attribute.

* `identical` means equality of expressions after the indicated renaming. For `defeq` the relabelled expression type-checks and the kernel finds it definitionally equal to the target.
* `inlined-identical` and `inlined-defeq` expand the original compiler-generated `_proof_` theorem constants and nested private `_abel_` proofs. The comparison of the value of `Shell.turn` also expands the original proof of the generated equation `Wightman.ordered.eq_1`. The kernel checks the resulting expression. All 163 client and 72 public statements pass directly. Five of the 944 earlier statements need proof expansion. They are `Covariance.event_map`, `Covariance.event_orthogonal`, `ChargeBoundary.reading_limit`, `Last.Law.cross_wave` and `Last.modes_total` under `SpinGap.Pilot`. The last two are also among the forwarded proofs, as is one further case, `Wightman.System.holomorphic`. Six shared and six retained recursors require proof expansion in the signature and the reduction rules. The [comparison script](compare.py) fixes the lists of these names.
* `expanded-identical` and `expanded-defeq` allow expansion of the old word kernel or translation of a generated proof belonging to a selected declaration. The generated proof must be a theorem with matching universe parameters and a checked equal type. If necessary, the test can expand the original generated proofs instead.
* `same-proof` and `other-proof` report structural comparison of theorem bodies after broad relabelling. Separate kernel replays check both proofs. A dash denotes an inapplicable field. Failed broad comparisons and `unchecked` in the inventory give no conclusion about mathematical equivalence. The audit requires success for all selected types and definition values.

### Checking required paths

The [earlier specifications](../verification/LayerChecks.lean) contain 120 paths with 2,255 required and 800 excluded entries. The 27 client paths keep their literal tests. A historical required name can become unreachable when the proof of an earlier step has moved to the library. For example, replacing just `Reeh.Propagates.everywhere` in a copy of the reference graph loses the routes from ten roots to the old `Reeh.cones_span`. The library proof uses the library's `cones_span`. Similar tests cover `piece_limit` with `response_center` and `wave_test` with `term_summable` for eight roots. [compare.py](compare.py) checks these examples against the reference graph.

The [resolver](../verification/Forwarding.lean) changes a required name or root only after checking that the retained declaration is an exact application of the corresponding constant of the same kind at the same universe parameters. It never adds edges. The replay searches the actual graph for the implementation. For each of the 16 forwarded roots it repeats the path test from the library declaration itself. The replay excludes all original forbidden names and their 80 existing library counterparts. Of the 680 required occurrences resolved this way, 130 still reach the earlier name literally and 550 reach only its implementation. The other 1,575 requirements use the original names.

[The path table](../verification/library-paths.tsv) records all 776 correspondences. Its last column reports whether the original declaration can be reached from the original root. It includes the root itself. The verifier pins the ordered list of root, role, original name and target, independently of the last column. The joint report also records the hash of the complete table. Occurrence counts include repeated requirements in different paths.

## Tables

| File | Interpretation |
| --- | --- |
| [bindings.tsv](bindings.tsv) | Input for names outside explicit exports. The mode `abbrev` includes one reducible instance definition. A member uses the library type. A delegate keeps the original statement. |
| [related.tsv](related.tsv) | Additional input mapping for names outside the namespace substitution. The mode identifies exact application or specialization. All 57 original names also appear in the retained comparison. |
| [changes.tsv](changes.tsv) | Physical line counts by changed module and numbers of shared names, including members. |
| [overlap.tsv](overlap.tsv) | Original and candidate names, modules, kinds, broad and selected comparisons, direct users, original reachability and decision. The dependency columns list remaining local inputs to the type and any further ones in a definition body. A generated name must have a recognized suffix and a selected parent. |
| [groups.tsv](groups.tsv) | Counts by library module, original module, decision and kind. |
| [types.tsv](types.tsv) | Comparisons in the current environment of selected names, client and earlier statements, external contract results, transports, helpers, delegates and adapters. Each name appears once, even when several groups include it. |
| [retained.tsv](retained.tsv) | Retained types, definition values and recursor rules by origin. The module column refers to the original location. |
| [generated.tsv](generated.tsv) | Generated declarations with a classified parent in the earlier application. |
| [users.tsv](users.tsv) | Current direct references from PC-141 to shared declarations, delegated proofs and displacement targets. A `forward` entry passed the exact call test. A `body` entry occurs in the value or proof term. The remaining `direct` entries can come from a type or other declaration data. |
| [reach.tsv](reach.tsv) | Current library names reached from the main theorem, from any of the 163 client endpoints and from direct application users. The third column says whether the old kernel constant remains. |
| [port.tsv](port.tsv) | Separate text inventory across Lean versions. |

The comparison is scoped to the recorded substitutions. Distinctly named results may still express similar mathematics. The [physical heat comparison](../REUSE.md#a-common-heat-operator) illustrates a case where the application has to prove an equality of operators before general library results apply.
