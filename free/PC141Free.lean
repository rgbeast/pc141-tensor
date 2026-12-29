module

public import PC141FreeStress

@[expose] public section

/-!
# A non-vacuous sharp example in any representation

Energy m, the stress continuum from 2m and the shell plus the joint
continuum are recovered from the same family of joint distributions.
The lower bound and the reduced Hamiltonian spectrum are conclusions
of the adapter's general argument applied to this family.
-/
noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.JointVacuum TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (component)
open Last.Bochner (SpectralZero)
open SpinGap.Pilot.Fock (data)
open SpinGap.Pilot.Covariance (ranks component_span)
open SpinGap.Pilot.Dynamics (region joint)
open SpinGap.Pilot.Wightman.FieldsOn (energyWindow energyWindow_open)

namespace PC141.Tensor.Free

variable {m : ℝ} {hm : 0 < m} {M : Model (Space ranks)} (h : Represents (distributions hm) M)

include h in
lemma tests {S : Set H4} (hs : IsOpen S) :
    M.data.J.projection S = 0 ↔
      ∀ l, SpectralZero ((data m).coefficient l l) S := by
  rw [(h.realizes (axioms hm)).projection_iff hs]
  change (∀ l, SpectralZero (((fields m).data (conditions hm)).distributions.words.coefficient l l)
    S) ↔ _
  rw [(fields m).recover_words]
  exact (fields m).tests_iff component_span (fun f => SpectralZero f S)

include h in
theorem joint_spectrum {S : Set H4} (hs : IsOpen S) :
    M.data.J.projection S = 0 ↔ Disjoint S (region m) :=
  (tests h hs).trans (joint hm hs)

include h in
theorem energy : bounds M = Iic m := by
  rw [← (SpinGap.Pilot.Dynamics.edges hm).energy]
  ext b
  exact (M.data.energy_gap_iff b).symm.trans (tests h (energyWindow_open b))

include h in
theorem sharp :
    Gap M (2*m) ∧ bounds M = Iic m ∧
    physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
    probeMass rank (distributions hm) = Ici (2*m) ∧
    ∀ S : Set H4, IsOpen S → (M.data.J.projection S = 0 ↔ Disjoint S (region m)) := by
  have hd : 0 < 2*m := by positivity
  have hg := in_model h (equations hm) (charge hm) hd ((edge hm _ hd).mpr le_rfl)
  obtain ⟨μ,_,hμ,hs,_⟩ := exact_spectrum h (equations hm) (charge hm) (excited hm)
  have he : μ = m := Iic_injective (hμ.symm.trans (energy h))
  subst μ
  exact ⟨hg,energy h,hs,support hm,fun _ => joint_spectrum h⟩

theorem saturation (hm : 0 < m) :
    ∃ D : Kernels ranks, WightmanAxioms D ∧ Equations rank D ∧ Charge rank D ∧
      Excited D ∧ (∀ b : ℝ, 0 < b → (Threshold rank D b ↔ b ≤ 2*m)) ∧
      probeMass rank D = Ici (2*m) ∧
      ∃ M : Model (Space ranks), Represents D M ∧
        (∀ {n : ℕ} (i : Fin n → Fields.Index ranks), M.distribution (component ∘ i) = D i) ∧
        Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) ∧ Gap M (2*m) ∧
        bounds M = Iic m ∧ physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
        (∀ S : Set H4, IsOpen S → (M.data.J.projection S = 0 ↔ Disjoint S (region m))) ∧
        ∀ N : Model (Space ranks), Represents D N →
          ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U := by
  have hd : 0 < 2*m := by positivity
  obtain ⟨M,h,hr,ht,hg,hu⟩ := from_distributions (axioms hm) (equations hm)
    (charge hm) hd ((edge hm _ hd).mpr le_rfl)
  obtain ⟨_,he,hs,_,hj⟩ := sharp h
  exact ⟨distributions hm,axioms hm,equations hm,charge hm,excited hm,edge hm,support hm,
    M,h,hr,ht,hg,he,hs,hj,hu⟩

open EuclideanStates

/-- The sharp physical bound can be read in any of the rational
reflection windows of this free tensor theory. -/
theorem gram_saturation (hm : 0 < m) (V : Windows (Fields.Index ranks)) (b : ℝ) :
    (GramBound ((axioms hm).sampled V).gram b ↔ b ≤ m) ∧
    ((∀ a, checkEnergy ((axioms hm).sampled V).gram b a) ↔ b ≤ m) ∧
    (∀ s : ℝ, 0 < s → (Bound (axioms hm).evaluate (configuration (V := V)) s b ↔ b ≤ m)) := by
  have he : (axioms hm).reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔ b ≤ m := by
    rw [(axioms hm).reconstruct.data.energy_gap_iff]
    change b ∈ bounds (axioms hm).reconstruct ↔ b ∈ Iic m
    rw [energy (axioms hm).represents]
  exact ⟨((axioms hm).local_gram_iff V b).symm.trans he,
    ((axioms hm).countable_gap_iff V (axioms hm).represents b).symm.trans he,
    fun _ hs => ((axioms hm).sampled_gap_iff V hs b).symm.trans he⟩

end PC141.Tensor.Free
