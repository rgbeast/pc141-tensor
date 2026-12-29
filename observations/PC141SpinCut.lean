module

public import PC141Free
public import PC141Compare

@[expose] public section

open Set Filter Function Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open PC141.Tensor

noncomputable section
set_option autoImplicit false
namespace PC141.Observations
variable {S : Type} {r : S → ℕ} {t : S} {ht : r t = 2} {D B : Kernels r}
    {M : Model (Space r)} {δ : ℝ}

/-!
Spin-two support in a cyclic realization of the component distributions.
Here the full coefficient measure lives on four-momentum. Its pushforward
is compared by support or null sets, never by equality of weights.
-/
open SpinGap.Pilot.Wightman.FieldsOn (probe_support)
open SpinGap.Pilot.Covariance (ranks)

set_option maxHeartbeats 1000000

def tensorIn (hm : Represents D M) (q : Equations ht D) :=
  (cyclic hm).stress (axioms hm.axioms) (tensorData hm.axioms q)

def spinIn (hm : Represents D M) (q : Equations ht D) :=
  (tensorIn hm q).tensor.spin.map SpinGap.KL.mass

/-- No charge or excitation is required for this identification. -/
theorem cut_equivalence (hm : Represents D M) (q : Equations ht D) (hp : 0 < δ) :
    Threshold ht D δ ↔ spinIn hm q (Ioo 0 δ) = 0 :=
  (PC141.Tensor.threshold_iff hm.axioms ht δ).symm.trans
    ((cyclic hm).threshold_spin_iff (axioms hm.axioms) (tensorData hm.axioms q) hp)

theorem support_equivalence (hm : Represents D M) (q : Equations ht D) :
    probeMass ht D = SpinGap.massSupport (spinIn hm q) := by
  let V := cyclic hm
  let h := axioms hm.axioms
  let Z := V.stress h (tensorData hm.axioms q)
  have hZ := probe_support (t := V.tests h) Z
  change SpinGap.Pilot.Wightman.FieldsOn.probeSupport
    (V.fields h).vacuumWord (V.fields h).translated (stress ht) = _ at hZ
  rw [V.vacuum_words, V.translations] at hZ
  exact (support_eq hm.axioms ht).trans (hZ.trans Z.support)

/-- The commutator implies the separated Euclidean identity in the
upstream convention. Its constant is minus one. -/
theorem ward_sign (hm : Represents D M) (q : Equations ht D) (hc : Charge ht D) :
    ((cyclic hm).components (axioms hm.axioms) (fields hm.axioms)).family.EquationOne
      (tensorIn hm q).tensor (-1) :=
  (cyclic hm).proposition_one_b (axioms hm.axioms) (fields hm.axioms)
    (tensorData hm.axioms q) (TensorLabels.span r) (charge hm.axioms hc)

/-- A formulation directly with the mass pushforward in a supplied realization. -/
theorem from_spin (hm : Represents D M) (q : Equations ht D) (hc : Charge ht D)
    (hp : 0 < δ) (hs : spinIn hm q (Ioo 0 δ) = 0) :
    Gap M δ ∧ ∀ u : M.Space, ⟪M.data.o.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖heat hm s u‖ ≤ Real.exp (-(δ/2*s)) * ‖u‖ := by
  have ht' := (cut_equivalence hm q hp).mpr hs
  exact ⟨in_model hm q hc hp ht', (operator_gap hm q hc hp ht').2⟩

/-- Equality through order two suffices to transport the probe, even
before any assumptions on completions have been made. -/
theorem cut_through_two (ht : r t = 2) (h : SameThrough D B 2) :
    probeMass ht D = probeMass ht B ∧ ∀ b, Threshold ht D b ↔ Threshold ht B b := by
  open SpinGap.Pilot.Wightman.FieldsOn in
    have hp (x : H4) (i j : Fields.Index r) (a b : Fin 4) :
        pairRead (read D) shiftTest x i j a b = pairRead (read B) shiftTest x i j a b :=
      h.read_eq _ le_rfl
    have hh : probeCoefficient (read D) shiftTest (index ht) =
        probeCoefficient (read B) shiftTest (index ht) := by
      funext x
      simp only [probeCoefficient, hp]
    unfold probeMass probeSupport Threshold ScalarThreshold
    rw [hh]
    exact ⟨rfl, fun _ => Iff.rfl⟩

theorem low_to_all (h : WightmanAxioms D) (hl : LowOrders ht D)
    (hp : 0 < δ) (hs : Threshold ht D δ) :
    (∃ N : Model (Space r), Represents D N) ∧
    ∀ N : Model (Space r), Represents D N → Gap N δ := by
  obtain ⟨q,c⟩ := (low_orders_iff h).mp hl
  exact ⟨⟨_,h.represents⟩, fun _ hn => in_model hn q c hp hs⟩

/-- Simultaneously test nonvacuity, both endpoints and failure of every
larger universal coefficient. Here one fixed mass suffices. -/
theorem optimal (c : ℝ) (hc : 1/2 < c) :
    ∃ F : Kernels ranks, WightmanAxioms F ∧ LowOrders Free.rank F ∧ Excited F ∧
      Threshold Free.rank F 2 ∧ (2 : ℝ) ∈ probeMass Free.rank F ∧
      ∃ N : Model (Space ranks), Represents F N ∧ Gap N 2 ∧
        (1 : ℂ) ∈ physicalSpectrum N ∧ c * 2 ∉ bounds N := by
  obtain ⟨F,h,q,k,e,p,s,N,hn,_,_,g,b,y,_⟩ := Free.saturation (m := 1) zero_lt_one
  rw [mul_one] at s g
  refine ⟨F,h,(low_orders_iff h).mpr ⟨q,k⟩,e,(p 2 (by norm_num)).mpr (by norm_num),
    by rw [s]; exact le_rfl,N,hn,g,?_,?_⟩
  · rw [y]
    exact ⟨Complex.one_im, Complex.one_re.ge⟩
  · rw [b, mem_Iic]
    linarith

end PC141.Observations
