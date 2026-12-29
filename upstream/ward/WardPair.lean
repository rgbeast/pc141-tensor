module

public import WardSeparated

@[expose] public section

open scoped ContDiff

/-! The two reflected halves move in opposite directions. A common
translation converts the displacement into a shift of their separation. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary Multi
open Fields (Args)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {M : Multiplet F.system rank} {i : Fin n} {u : Fin n → Args rank} {q : Points n}
    {a : Four} {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

variable {P Q : Config rank} {s : ℝ} {χ : Four → ℝ}

lemma paired_simple (hp : Upper P) (hq : Upper Q) (hs : 0 ≤ s) :
    Simple (Multi.pair s P Q) :=
  (hp.translate (v := (s/2,0)) (div_nonneg hs zero_le_two)).separate
    (hq.translate (v := (s/2,0)) (div_nonneg hs zero_le_two))

lemma displace_pair (hp : Upper P) (hq : Upper Q) (hs : 0 ≤ s)
    (hc : ∀ e ∈ Multi.pair s P Q, χ e.2 = if 0 < e.2.1 then 1 else 0) (t : ℝ) :
    displace χ (t-s) (Multi.pair s P Q) =
      Multi.translate ((t-s)/2,0) (Multi.pair t P Q) := by
  have hl (e) (he : e ∈ P) : χ (Corr.rt (e.2 + (s/2,0))) = 0 := by
    have hn : ¬0 < (Corr.rt (e.2 + (s/2,0))).1 :=
      not_lt.mpr (neg_nonpos.mpr (add_nonneg (hp.2 _ he).le (div_nonneg hs zero_le_two)))
    have ht : ((Fields.T ∘ Fields.adj) e.1,Corr.rt (e.2 + (s/2,0))) ∈ theta (delay s P) :=
      mem_change.mpr ⟨(e.1,e.2+(s/2,0)),mem_change.mpr ⟨e,he,rfl⟩,rfl⟩
    exact (hc _ (Multiset.mem_add.mpr (Or.inl ht))).trans (ite_eq_right hn)
  have hr (e) (he : e ∈ Q) : χ (e.2 + (s/2,0)) = 1 := by
    have hn : 0 < (e.2 + (s/2,0)).1 := add_pos_of_pos_of_nonneg (hq.2 _ he) (div_nonneg hs zero_le_two)
    have ht : (e.1,e.2+(s/2,0)) ∈ delay s Q := mem_change.mpr ⟨e,he,rfl⟩
    exact (hc _ (Multiset.mem_add.mpr (Or.inr ht))).trans (ite_eq_left hn)
  simp only [displace,Multi.pair,change_add,theta,delay,Multi.translate,change_comp]
  apply congrArg₂ (· + ·)
  · apply Multiset.map_congr rfl
    intro e he
    apply Prod.ext
    · rfl
    change Corr.rt (e.2 + (s/2,0)) + (t-s) • (χ (Corr.rt (e.2 + (s/2,0))) • unitTime) =
      Corr.rt (e.2 + (t/2,0)) + ((t-s)/2,0)
    rw [hl e he,zero_smul,smul_zero,add_zero]
    apply Prod.ext
    · change -(e.2.1 + s/2) = -(e.2.1 + t/2) + (t-s)/2
      ring
    simp [Corr.rt]
  · apply Multiset.map_congr rfl
    intro e he
    apply Prod.ext
    · rfl
    change e.2 + (s/2,0) + (t-s) • (χ (e.2 + (s/2,0)) • unitTime) =
      e.2 + (t/2,0) + ((t-s)/2,0)
    rw [hr e he,one_smul]
    apply Prod.ext
    · simp [unitTime]
      ring
    simp [unitTime]

theorem pair_derivative (C : F.Components r) (J : M.Contains A.tensor)
    (hp : Upper P) (hq : Upper Q) (hs : 0 < s)
    (h : ∀ e ∈ Multi.pair s P Q, A.Charged (M.label e.1))
    (hχ : ContDiff ℝ ∞ χ) (hkχ : HasCompactSupport χ)
    (hc : ∀ e ∈ Multi.pair s P Q, χ =ᶠ[𝓝 e.2] fun _ => if 0 < e.2.1 then 1 else 0) :
    HasDerivAt (fun t => M.evaluate (Multi.pair t P Q)) (pointFlux J (Multi.pair s P Q) χ) s := by
  have hw := (C.family.generators C.span).fixed
  have hf := FlatCut.of_values hχ hkχ (P := Multi.pair s P Q) (fun e he => ⟨_,hc e he⟩)
  have hd := configuration_ward C J (paired_simple hp hq hs.le) h hf
  have ht : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id' s).sub_const s
  have hg := hd.scomp_of_eq s ht (sub_self s).symm
  rw [one_smul] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht'
  rw [comp_apply,displace_pair hp hq hs.le (fun e he => (hc e he).eq_of_nhds),
    M.evaluate_translate hw (paired_simple hp hq ht'.le)]

end SpinGap.Pilot.Wightman.FieldsOn
