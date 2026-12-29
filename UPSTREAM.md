# Source history and dependency pins

Grigory I. Rubtsov · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID 0000-0002-6106-2673](https://orcid.org/0000-0002-6106-2673) · [rgbeast](https://github.com/rgbeast)

## Lean 4.35.0

The application imports [TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/releases/tag/v1.0.0) through a [Git dependency](lakefile.toml). The library and this application have independent Git histories. The complete [current proof check](README.md#reproduction) needs only these public sources and the pinned Lean and Mathlib dependencies. The [extraction report](REUSE.md) records how the earlier development was reorganized.

The [joint proof report](verification/combined-checks.txt) records an input digest for each project. The [standalone record](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/verification/checks.txt) uses the same tensor digest. The application digest covers the [historical provenance](verification/upstream.json), Lean sources, [Lake configuration](lake-manifest.json), dependency pin, verifier and contracts. The report also records the digests of the earlier axiom reports, the heat and translation reports, the [observation reports](verification/observation-checks.txt) and the [library path comparisons](verification/library-paths.tsv). The eleven [observation modules](observations/README.md) incorporate the stress, stability and matching arguments developed during the subsequent mathematical review. These modules are included in the application digest.

| Dependency | Revision |
| --- | --- |
| Lean 4.35.0 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| TensorWightman 1.0.0 | `29dc10e95a256338594ace80c7468d945cf5fea1` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

The [library Lake manifest](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/lake-manifest.json) fixes the transitive packages. The [driver](verification/combined.py) checks their Git revisions and tracked files before building. It uses the existing dependency objects. The migration includes the client proofs, the original proof layers through `normalization` and the fixed-insertion supplement. It makes the two main proof trees independent of any build artifacts from the earlier toolchain.

## Provenance of the 587 earlier modules

[Upstream](upstream) contains the Lean 4.35.0 source port from the English archive `pc141-wightman-lean-en.zip`, SHA-256 `67a33123c5b2319712b8fd853ede00c9490ae8349e66c74eee2d5e29a80f2d71`. The original includes the [Stage I sources](https://github.com/rgbeast/ym-spin-two/tree/a6ab2a556c734757a9512c7fa75dfe73c84b50b1) in `ym-spin-two`. The 18 layers retain their prior paths, including the subdirectory `charge/continuation`. The archive is a historical reference and is outside this release. Every ported source needed to check the result is present under [upstream](upstream).

The [manifest](verification/upstream.json) gives SHA-256 digests of the original files, including the contracts for 18 layers. Each ported contract is checked independently under [verification/layers](verification/layers). Holders of the archived ZIP can add `--archive FILE` to the [joint command](README.md#reproduction) to compare its contents with the recorded provenance. This comparison was performed during preparation. The check of the current proof is independent of it.

The three earlier source locks below identify the ends of the corresponding 4.12.0 proof layers.

| Last required layer | Upstream modules | SHA-256 |
| --- | ---: | --- |
| reconstruction | 353 | `456252a2bc1b2163f68647ce463ed1286d83574f463c7e5fdb44ef3e1fa5112d` |
| limits | 448 | `cd0cd57de3e62939760fb670fa1651c4e9493f4dbfe8a292cc6e062d60f394e7` |
| normalization | 587 | `65fb97682851ce57c1b93a993a7a713158759567738436a43e828ea3cd482a59` |

## Fixed insertion

The earlier supplement was checked outside both packages. The two reusable modules now live in [FixedInsertion](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/FixedInsertion.lean) and [FixedOrders](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/FixedOrders.lean). The spin-specific module lives in [StressRows](probe/StressRows.lean). Their original hashes are included in the manifest. The standalone and integrated verifiers cover these results directly on the new toolchain.

## Historical comparisons and attribution

The earlier reviews used Lean 4.12.0 and Mathlib `809c3fb3b5c8f5d7dace56e200b426187516535a`. The Git object IDs in the source manifest and the [comparison record](audit/baseline.json) identify archived development versions. Those objects and their tags are outside the public histories. The [audit](audit/README.md) distinguishes tests that run on this release from the comparison that used the archived checkouts.

The general reflected convergence argument moved to [GramLimits](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/GramLimits.lean). This repository proves the stress-specific consequences and tests the finite-order uniqueness, scalar feasibility and analytic reconstruction results on the sharp example.

The [library attribution](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/PROVENANCE.md) describes the extraction from the PC-141 development and the comparison with the independent scalar OSReconstruction specification. OpenAI Codex assisted with the formalization, verification and documentation. The [work log](log.md) describes that contribution. The [licenses](LICENSE) specify the terms for code and for written material.
