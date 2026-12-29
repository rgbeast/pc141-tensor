# Tests of the distributional criterion

The eleven modules in the Lean library `PC141Observations` build on the [component interface](../PC141Tensor.lean). They use the same TensorWightman release and require no additional packages. [The paper](../paper.pdf) gives the statements and proofs. The [source map](../paper/lean-map.md) connects particular arguments to declarations.

## What the tests assume

Fix mixed Wightman distributions and distinguish one rank-two species. A **cut** at δ means zero spectral weight of the prescribed curl probe in the open timelike mass interval $(0,\delta)$. A **certificate** requires those Wightman axioms, positive δ, the local stress equations, the normalized charge law on every generator and the cut. It yields a lower bound of $\delta/2$ on the energy spectrum orthogonal to the vacuum.

The table separates what can be inferred from different observations. The namespaces below are relative to `PC141.Observations`.

| Module | Entry points | Role |
|---|---|---|
| [PC141SpinCut](PC141SpinCut.lean) | `cut_equivalence`, `support_equivalence`, `from_spin`, `optimal` | Relates the positive timelike spin measure to the distributional cut, including supports. Proves the physical bound and exhibits the obstruction to any larger universal coefficient. |
| [PC141Ward](PC141Ward.lean) | `Ward.charge_exact`, `Ward.sparse_every_model`, `Ward.interior_axis` | Derives the signed Euclidean identity. Gives a sufficient sparse alternative and a large-distance criterion using a differentiated curl. |
| [PC141Shear](PC141Shear.lean) | `OneRow.shear_formula`, `OneRow.determination`, `OneRow.endpoint` | Two opposite boosts and interchange of the pulse multipliers reduce the spin reading to $T_{12},T_{12}$. One left event is fixed. The other ranges through a dense subset of an open spacetime window. |
| [PC141LocalTests](PC141LocalTests.lean) | `LocalLaw.spot_iff`, `LocalLaw.value_iff`, `LocalLaw.size` | One fixed local smearing and one compatible compact charge yield tests of orders two through four. For $N$ generating components the list has $20+N$ slots, retaining redundant symmetry tests. |
| [PC141JointTests](PC141JointTests.lean) | `Joint.compare`, `Joint.transfer`, `Joint.reject`, `Joint.endpoint` | Combines the shear function with the local readings. Finite rejection with errors uses a fixed envelope for comparison theories. |
| [PC141SingleTest](PC141SingleTest.lean) | `SingleWindow.one`, `SingleWindow.expose`, `SingleWindow.liminf`, `SingleWindow.phases` | One joint real-time Schwartz pairing detects a prescribed cut. With finitely many species a continuous linear functional combines the cut and the local laws. |
| [PC141EnergyRay](PC141EnergyRay.lean) | `Energy.physical_ray`, `Energy.least` | The reduced energy spectrum of a nontrivial relativistic vacuum representation is a closed ray. |
| [PC141ScalarSubsystem](PC141ScalarSubsystem.lean) | `ScalarModel.subsystem_bounds`, `ScalarModel.exact_ray` | Transfers lower bounds to a subsystem and recovers the same energy ray from the scalar component of the sharp example. |
| [PC141Stability](PC141Stability.lean) | `Stability.prescribed`, `Stability.genuine`, `Stability.selected`, `Stability.full` | Distinguishes a prescribed Wightman target, growing finite orders, an extracted limit and convergence of the entire family. |
| [PC141Counterexamples](PC141Counterexamples.lean) | `Examples.free_recovery`, `Examples.no_unique_limit`, `Examples.selection_without_floor` | Shows why finite constraints, selection, convergence and a common spectral floor must be distinguished. |
| [PC141MassMatching](PC141MassMatching.lean) | `MassMatching.matching` | Matches finite additive analytic readings with two prescribed light masses and distinct adjustable heavy masses. The physical application and the two appendices are paper proofs. |

## How to read the distinction between the two single tests

* `OneRow.determination` uses a **function**. Equality of that function throughout the sampled window determines all cuts. To transfer a physical gap one must still account for the local laws in the target.
* `SingleWindow.one` fixes **one number** for a specified cut. The joint smearing generally requires unbounded time access. It cannot be replaced by any preassigned finite collection of bounded-time readings in the class of free multiplets in Appendix A.
* `SingleWindow.expose` fixes the diagnostic before the hierarchy is chosen. Positivity holds on the Wightman class. Vanishing characterizes the certificate there. A positive value tests failure of this particular certificate and need not disprove a physical gap.
* `Joint.reject` fixes an admissible target and a comparison envelope before extracting a finite set of separating tests and an error margin. Both can depend on the target and the envelope.

## Inspection in Lean

After [preparing the dependencies](../README.md#reproduction), `lake build PC141Observations` builds this layer for ordinary imports. Save the following as a new Lean file to inspect the hypotheses of four observation results. The initial `module` keeps the imports to their public interfaces.

```lean
module

import PC141JointTests
import PC141SingleTest
import PC141Stability

#check PC141.Observations.OneRow.determination
#check PC141.Observations.Joint.reject
#check PC141.Observations.SingleWindow.expose
#check PC141.Observations.Stability.selected
```

The [combined verifier](../verification/combined.py) compiles these modules separately from the historical comparison, replays all their safe declarations together with the rest of the project, and checks twelve dependency paths. The [consumer](../verification/Observations.lean) imports all eleven modules and requests [119 axiom reports](../verification/observation-checks.txt).
