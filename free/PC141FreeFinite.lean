module

public import PC141Free
public import PC141Finite

@[expose] public section

/-!
# Sharpness from the first two Euclidean sectors

The full target theory need not be specified by a Fock construction.
Equality of the indicated truncated local matrix gives the lower
bound by stress transfer. The scalar two-point function supplies the
opposite inequality, hence the exact physical bottom. We do not
identify the higher moments of the two theories.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.JointVacuum TensorWightman.QFT.ComponentData
open Last.Bochner (SpectralZero)
open SpinGap.Pilot.Fock (φ data scalar_form)
open SpinGap.Pilot.Covariance (ranks)
open SpinGap.Pilot.Shell (energy_cut)
open SpinGap.Pilot.Dynamics (char_zero_iff)
open SpinGap.Pilot.Wightman.FieldsOn (energyWindow energyWindow_open)

namespace PC141.Tensor.Free

variable {m : ℝ} {hm : 0 < m} {B : Kernels ranks} {M : Model (Space ranks)}

theorem low (hm : 0 < m) : LowOrders rank (distributions hm) :=
  (low_orders_iff (axioms hm)).mpr ⟨equations hm,charge hm⟩

theorem low_excited (he : SameThrough (distributions hm) B 4) : Excited B := by
  refine ⟨scalarWord,?_⟩
  have h₁ := he.read_eq scalarWord (by decide : 1 ≤ 4)
  have h₂ := he.read_eq (adjointList scalarWord ++ scalarWord) (by decide : 2 ≤ 4)
  rw [← h₁,← h₂]
  exact scalar_variance hm

theorem scalar_coefficient (he : SameThrough (distributions hm) B 4) :
    ComponentData.coefficient B scalarWord scalarWord =
    (data m).coefficient [(φ,scalarTest)] [(φ,scalarTest)] := by
  funext x
  rw [ComponentData.coefficient,
    ← he.read_eq (adjointList scalarWord ++ shiftWord x scalarWord) (by decide : 2 ≤ 4),
    scalar_matrix]
  rfl

theorem energy_ceiling (he : SameThrough (distributions hm) B 4)
    (h : Represents B M) : bounds M ⊆ Iic m := by
  intro b hb
  have hz : M.data.J.projection (SpinGap.Pilot.Wightman.FieldsOn.energyWindow b) = 0 :=
    (M.data.energy_gap_iff b).mpr hb
  have hv := (h.projection_iff (energyWindow_open b)).mp hz scalarWord
  rw [scalar_coefficient he] at hv
  obtain ⟨μ,hμ,hr,heq⟩ := (scalar_form m).heat hm
  rw [scalarTest,heq] at hv
  exact (energy_cut hm hr b).mp ((char_zero_iff (energyWindow_open b)).mp hv)

theorem low_saturation (he : SameThrough (distributions hm) B 4) (h : Represents B M) :
    Gap M (2*m) ∧ bounds M = Iic m ∧
    physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧ probeMass rank B = Ici (2*m) := by
  have hd : 0 < 2*m := by positivity
  have hg := low_gap h he (low hm) hd ((edge hm _ hd).mpr le_rfl)
  obtain ⟨q,hc⟩ := (low_orders_iff h.axioms).mp ((low hm).transfer he)
  obtain ⟨μ,_,hμ,hS,_⟩ := exact_spectrum h q hc (low_excited he)
  have hm' : m ∈ bounds M := by
    have hq := hg.coercive
    rwa [mul_div_cancel_left₀ m (two_ne_zero (α := ℝ))] at hq
  have hupper : μ ≤ m := energy_ceiling he h (show μ ∈ bounds M by rw [hμ,mem_Iic])
  have hlower : m ≤ μ := by rwa [hμ,mem_Iic] at hm'
  have eq := le_antisymm hupper hlower
  subst μ
  exact ⟨hg,hμ,hS,(probe_transfer rank he).1.symm.trans (support hm)⟩

theorem degree_two_saturation (k : WightmanAxioms B) (V : EuclideanStates.Windows (Fields.Index ranks))
    (he : (axioms hm).GramThrough k V 2) (h : Represents B M) :
    Gap M (2*m) ∧ bounds M = Iic m ∧
    physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧ probeMass rank B = Ici (2*m) :=
  low_saturation (((axioms hm).gram_through_iff k V).mp he) h

end PC141.Tensor.Free
