module

public import PC141Edges

@[expose] public section

/-!
# Operator statements on the original Hilbert space

Use the given model's polynomial vectors for the PC-141 cyclic
realization. Equality of translations identifies the generators.
In particular the resolvent statement refers to the Hamiltonian
of the given model, without a change of Hilbert space.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData

namespace PC141.Tensor

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2} {δ : ℝ}
    {M : Model (Space r)}

def vacuum (M : Model (Space r)) : SpinGap.Vacuum.State M.Space :=
  M.data.o

def physicalSpectrum (M : Model (Space r)) :=
  SpinGap.reducedSpectrum M.data.hamiltonian (vacuum M)

variable (hm : Represents D M)

def cyclic (hm : Represents D M) : SpinGap.Pilot.Reconstruction.Cyclic
    (theory hm.axioms).kernel M.Space :=
  (hm.realizes hm.axioms).cyclic

def system (hm : Represents D M) := (cyclic hm).data (axioms hm.axioms)

theorem translations (x : H4) : (system hm).M.shift x = M.data.M.shift x := by
  apply sub_eq_zero.mp
  apply (cyclic hm).total.annihilates
  intro l
  rw [sub_apply]
  apply sub_eq_zero.mpr
  exact ((cyclic hm).translate (axioms hm.axioms).covariant x l).trans
    ((hm.realizes hm.axioms).ket_translation x l).symm

theorem generator (H : M.Space →ₗ.[ℂ] M.Space) :
    SpinGap.Pilot.Wightman.Generates (system hm) H ↔ Wightman.Generates M.data H := by
  have he (u : M.Space) :
      (fun t : ℝ => (system hm).M.shift (Last.pos (t,0)) u) =
      (fun t : ℝ => M.data.M.shift (Last.pos (t,0)) u) := by
    funext t
    rw [translations]
  unfold Wightman.Generates
  refine forall_congr' fun u => forall_congr' fun y => ?_
  exact iff_congr Iff.rfl (iff_of_eq (congrArg (fun f : ℝ → M.Space =>
    HasDerivAt f (Complex.I • y) 0) (he u)))

theorem same_generator (H : M.Space →ₗ.[ℂ] M.Space) :
    SpinGap.Pilot.Wightman.Generates (system hm) H ↔ H = M.data.hamiltonian :=
  (generator hm H).trans ⟨M.data.generator_unique,fun he => he.symm ▸ M.data.generates⟩

def heat (hm : Represents D M) := SpinGap.Pilot.Wightman.System.heatOp (system hm)

theorem operator_gap (q : Equations ht D) (hc : Charge ht D) (hd : 0 < δ)
    (hs : Threshold ht D δ) :
    (∀ z ∈ physicalSpectrum M, z.im = 0 ∧ δ/2 ≤ z.re) ∧
    (∀ u : M.Space, ⟪M.data.o.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖heat hm s u‖ ≤ Real.exp (-(δ/2*s)) * ‖u‖) := by
  have hh := (cyclic hm).theorem_one (axioms hm.axioms) (fields hm.axioms)
    (tensorData hm.axioms q) (TensorLabels.span r) (charge hm.axioms hc) hd
    (threshold hm.axioms hs)
  obtain ⟨_,_,⟨H,⟨hH,_,hS⟩,_⟩,hE⟩ := hh
  have he := (same_generator hm H).mp hH
  subst H
  exact ⟨hS,hE⟩

include hm in
theorem exact_spectrum (q : Equations ht D) (hc : Charge ht D) (he : Excited D) :
    ∃ m Δ : ℝ, bounds M = Iic m ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeMass ht D) Δ ∧
      (∀ b : ℝ, 0 < b → (Threshold ht D b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  let h := hm.axioms
  have hg := (cyclic hm).inequality_two (axioms h) (fields h)
    (tensorData h q) (TensorLabels.span r) (charge h hc) (excited h he)
    ((generator hm _).mpr M.data.generates)
  obtain ⟨m,Δ,h1,_,hS,h2,h3,h4,h5,h6,h7,_⟩ := hg
  refine ⟨m,Δ,(bounds_eq h hm).trans h1,hS,?_,?_,h4,h5,h6,h7⟩
  · rw [probeMass,support_eq h ht]
    exact h2
  · intro b hb
    exact (threshold_iff h ht b).symm.trans (h3 b hb)

end PC141.Tensor
