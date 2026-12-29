module

public import StressRows

@[expose] public section

/-! Public checks for the two-component and fixed-row tests at the free-field edge.
Dependency checks run on the replayed kernel declarations in verification/Replay.lean. -/

open TensorWightman TensorWightman.QFT
open Reconstruction JointVacuum ComponentData EuclideanStates
open PC141.Tensor
open SpinGap.Pilot.Covariance (ranks)

example {m : ℝ} (hm : 0 < m) (V : Windows (Fields.Index ranks)) :
    PC141.Tensor.Scalar.Trials Free.rank (2*m)
      (StressPair.exactData (StressPair.values (ht := Free.rank) (V := V)
        (Free.distributions hm))) :=
  (Free.stress_trials hm V (2*m)).mpr ⟨by positivity,le_rfl⟩

example {m : ℝ} (hm : 0 < m) {V : Windows (Fields.Index ranks)}
    (a : StressRows.Anchors Free.rank V) :
    PC141.Tensor.Scalar.Trials Free.rank (2*m)
      (StressRows.rowData a (StressRows.row a (Free.distributions hm))) :=
  (Free.row_trials hm a (2*m)).mpr ⟨by positivity, le_rfl⟩

#print axioms PC141.Tensor.StressPair.gap_of_trials
#print axioms PC141.Tensor.Free.stress_rational
#print axioms PC141.Tensor.Free.stress_separation
#print axioms PC141.Tensor.Free.balanced_saturation
#print axioms PC141.Tensor.Free.row_rational
#print axioms PC141.Tensor.Free.row_separation
#print axioms PC141.Tensor.Free.fixed_saturation
