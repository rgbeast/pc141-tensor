# Work log for pc141-tensor

Grigory I. Rubtsov · [Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141) · [Paper](paper.pdf) · [Verification record](verification/combined-checks.txt)

This retrospective account describes the argument and its verification. The dates refer to the research and formalization. The public Git history starts with the release. OpenAI Codex assisted with the mathematical development, Lean proofs, verification, literature review and preparation of the manuscript.

## December 2026 · From the earlier criterion to the Wightman hierarchy

[Stage I](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218) established the sharp half-threshold bound with additional spectral and Euclidean inputs to the Lean proof. The analytic argument uses a transverse truncation, a holomorphic continuation of the flux and two maximum-modulus estimates. The remaining question was how to obtain its input on one physical Hilbert space.

The reconstruction work led to [TensorWightman](https://github.com/rgbeast/TensorWightman/releases/tag/v1.0.0). The application keeps the mixed component data and specializes the spectral and Euclidean results to a symmetric conserved tensor. The normalized local commutator on every generator fixes the sign and size of the energy flux. The [main implication](PC141Tensor.lean#L40) and [free scalar example](free/PC141Free.lean) use the same definitions of the charge and the two-point probe.

## 27–28 December · Migration and comparison

The proof moved from Lean 4.12.0 to 4.35.0. The [extraction](REUSE.md) replaced duplicated spectral, reconstruction and analytic arguments with library calls. The [comparison](audit/README.md) checked the signatures of 6,340 retained declarations, including the values of 1,636 definitions, against the port before extraction. The historical comparison has its own inputs. The [current kernel replay](README.md#reproduction) needs only the release and its pinned dependencies.

The review distinguished a single complex shear function on a Euclidean window from a single joint real-time test for a specified cut. It also distinguished convergence to a prescribed hierarchy from extraction of a limit. The [observation guide](observations/README.md) gives the hypotheses and formal entry points. The paper explains why even exact finite bounded-time data can be insufficient.

## 28–29 December · Integration and verification

The application was pinned to [TensorWightman commit 29dc10e](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1). Eleven observation modules joined the 610 application modules and 299 library modules. The verifier was run against a shared Lean installation and in an isolated checkout with the dependencies in the Lake package directory. The second run compiled all project modules from source and reproduced all five reports. Lake resolved the complete import graph and checked two consumers.

The [paper build](paper/README.md) checked the proof index, the citations and the interval bounds in Appendix B. The paper and the [three-page supplement](probe/fixed.pdf) were rebuilt from source with matching PDF digests. Section 13 distinguishes the Lean results from the arguments proved only in the text.

The theorem is conditional. Applying it to Yang–Mills theory requires the physical hierarchy, identification of the stress tensor with the local charge normalization and a positive timelike spin-two threshold in the chosen phase.
