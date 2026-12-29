module

public import TensorWightman.MassBand
public import TensorWightman.Rayleigh
public import PC141Gap
public import TensorWightman.LocalExcitation

@[expose] public section

/-!
# Sharp physical edges

This interface compares the optimal lower bound on the Hamiltonian
orthogonal to the vacuum with the invariant-mass support of the stress
probe. The probe and the nontriviality test use only the input components.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open SpinGap.Pilot.Wightman.FieldsOn (probeSupport energyTests)

namespace PC141.Tensor

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2} {δ : ℝ}
variable {M : Model (Space r)}

def Excited (D : Kernels r) : Prop :=
  ComponentData.HasExcitation (@D)

theorem excited (h : WightmanAxioms D) (he : Excited D) : (theory h).Excited := by
  obtain ⟨a,ha⟩ := he
  refine ⟨liftList a,?_⟩
  rw [← read_lift h,← read_lift h,lift_append,lift_adjoint] at ha
  exact ha

/-- All lower bounds on the Hamiltonian in the vacuum complement. -/
def bounds (M : Model (Space r)) : Set ℝ :=
  {b | ∀ u y, (u,y) ∈ M.data.hamiltonian.graph → ⟪M.data.o.Ω,u⟫_ℂ = 0 →
    b * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re}

theorem bounds_eq (h : WightmanAxioms D) (hm : Represents D M) :
    bounds M = energyTests (fun l => (theory h).coefficient l l) := by
  ext b
  have ho : IsOpen {p : H4 | p 3 ∈ Ioo 0 b} := Last.energy_open b
  exact (M.data.energy_gap_iff b).symm.trans ((hm.realizes h).projection_iff ho)

theorem hamiltonian_gap (q : Equations ht D) (hc : Charge ht D) (hd : 0 < δ)
    (hs : Threshold ht D δ) (hm : Represents D M) :
    ∀ u y, (u,y) ∈ M.data.hamiltonian.graph → ⟪M.data.o.Ω,u⟫_ℂ = 0 →
      δ/2 * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re :=
  (M.data.energy_gap_iff (δ/2)).mp (all_models q hc hd hs hm).2

def probeMass (ht : r t = 2) (D : Kernels r) :=
  probeSupport (read D) shiftTest (index ht)

theorem edges (q : Equations ht D) (hc : Charge ht D) (he : Excited D)
    (hm : Represents D M) :
    ∃ m Δ : ℝ, bounds M = Iic m ∧ IsLeast (probeMass ht D) Δ ∧
      (∀ b : ℝ, 0 < b → (Threshold ht D b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  let h := hm.axioms
  have hg := SpinGap.Pilot.Reconstruction.Functionals.inequality_two (axioms h) (fields h)
    (tensorData h q) (TensorLabels.span r) (charge h hc) (excited h he)
  obtain ⟨m,Δ,h1,h2,h3,h4⟩ := hg
  refine ⟨m,Δ,(bounds_eq h hm).trans h1,?_,?_,h4⟩
  · rw [probeMass,support_eq h ht]
    exact h2
  · intro b hb
    exact (threshold_iff h ht b).symm.trans (h3 b hb)

theorem positive_iff (q : Equations ht D) (hc : Charge ht D) (he : Excited D)
    (hm : Represents D M) :
    (∃ b : ℝ, 0 < b ∧ b ∈ bounds M) ↔ ∃ δ : ℝ, 0 < δ ∧ Threshold ht D δ := by
  obtain ⟨m,Δ,hb,_,hs,_,hmΔ,_,_⟩ := edges q hc he hm
  constructor
  · rintro ⟨b,hp,hb'⟩
    rw [hb,mem_Iic] at hb'
    exact ⟨b,hp,(hs b hp).mpr (hb'.trans hmΔ)⟩
  · rintro ⟨δ,hp,hδ⟩
    exact ⟨δ/2,half_pos hp,hamiltonian_gap q hc hp hδ hm⟩

end PC141.Tensor
