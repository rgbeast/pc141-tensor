module

public import WardTensor
public import RimGerms

@[expose] public section

/-! The concrete common germ of the conserved rim. Only a flat spatial
cutoff at the origin and ordered external positions are required. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Multi
open Fields (Args)

def baseEvents (i : Fin n) (q : Points n) (x : Space3) :=
  expanded i true q (0,x)

def eventTime (i : Fin n) := spike (some i) unitTime

lemma base_continuous (i : Fin n) (q : Points n) : Continuous (baseEvents i q) := by
  apply continuous_pi
  intro j
  by_cases hj : j = slot i true
  · subst j
    simp only [baseEvents,expanded,put_here]
    exact continuous_const.add (continuous_const.prodMk continuous_id)
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simp only [baseEvents,expanded,put_other]
  exact continuous_const

lemma expanded_time (i : Fin n) (q : Points n) (t : ℝ) (x : Space3) :
    baseEvents i q x + t • eventTime (slot i true) = expanded i true q (t,x) := by
  funext j
  by_cases hj : j = slot i true
  · subst j
    simp only [baseEvents,expanded,Pi.add_apply,Pi.smul_apply,put_here,
      eventTime,spike,↓reduceIte,add_assoc]
    simp [unitTime]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simp [baseEvents,expanded,eventTime,spike,put_other,Ne.symm (Fin.succAbove_ne _ _)]

lemma injective_of_order {q : Points n} (h : ordered q) : Injective q :=
  fun _ _ he => h.injective (congrArg Prod.fst he)

lemma base_injective {q : Points n} (h : ordered q) (i : Fin n) {x : Space3} (hx : x ≠ 0) :
    Injective (baseEvents i q x) := by
  have he (j : Fin n) : q i + (0,x) ≠ q j := by
    intro e
    have hij : i = j := h.injective (by simpa using! congrArg Prod.fst e)
    subst j
    exact hx (by simpa using! congrArg Prod.snd (add_left_cancel (e.trans (add_zero _).symm)))
  intro j k hjk
  change put i true (q i + (0,x)) q j = put i true (q i + (0,x)) q k at hjk
  by_cases hj : j = slot i true
  · subst j
    rw [put_here] at hjk
    by_cases hk : k = slot i true
    · exact hk.symm
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    rw [put_other] at hjk
    exact (he _ hjk).elim
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [put_other] at hjk
  by_cases hk : k = slot i true
  · subst k
    rw [put_here] at hjk
    exact (he _ hjk.symm).elim
  obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq hk
  rw [put_other] at hjk
  exact congrArg _ (injective_of_order h hjk)

lemma nonzero_rim {b : Space3 → ℝ} (ho : b =ᶠ[𝓝 0] fun _ => 1)
    {k : Fin 3} {x : Space3} (hx : x ∈ tsupport (gradient b k)) : x ≠ 0 := by
  rintro rfl
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : (0:Space3) ∉ tsupport (gradient b k)) hx
  filter_upwards [ho.eventuallyEq_nhds] with y hy
  rw [gradient,hy.fderiv_eq,fderiv_const_apply,zero_apply]
  rfl

open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet F r} {A : StressTensor F}

theorem rim_comparison (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r)
    (i : Fin n) {a : Four} {q : Points n} (hy : gaps a q ∈ positive n)
    (k : Fin 3) (x : Space3) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x), p.1 ≠ 0 →
      rimValue A (M.label ∘ u) i (gaps a q) k (axisTime p.1) p.2 =
        M.schwinger (put i true (J.put (rawMixed k)) u)
          (baseEvents i q p.2 + p.1 • eventTime (slot i true)) := by
  filter_upwards [(continuous_fst.tendsto ((0:ℝ),x)).eventually (time_room hy)] with p hp
  intro hn
  have he := density_schwinger M hw u (J.put (rawMixed k)) i hn hp p.2
  rw [rawMixed_label] at he
  simp only [rimValue,axis_im,expanded_time]
  exact he

theorem rim_common (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r)
    (i : Fin n) {a : Four} {q : Points n} (ha : 0 < a.1) (hq : ordered q)
    {b : Space3 → ℝ} (ho : b =ᶠ[𝓝 0] fun _ => 1) (k : Fin 3) :
    Common (gradient b k) (rimValue A (M.label ∘ u) i (gaps a q) k)
      (fill (rimValue A (M.label ∘ u) i (gaps a q) k)) :=
  rim_of_euclidean M hw (put i true (J.put (rawMixed k)) u) (baseEvents i q)
    (eventTime (slot i true)) (base_continuous i q) A _ i ((gaps_positive ha).mpr hq) k
    (fun _ hx => base_injective hq i (nonzero_rim ho hx))
    (fun x _ => rim_comparison J hw u i ((gaps_positive ha).mpr hq) k x)

lemma delta_event (i : Fin n) : delta n (eventTime i) = direction i :=
  (delta_spike i unitTime).trans (shiftGap_time i)

lemma move_gaps (i : Fin (n+1)) (a : Four) (q : Points (n+1)) (t : ℝ) :
    gaps a q + t • direction i = gaps (a + t • eventTime i 0) (q + t • eventTime i) := by
  rw [← delta_event,delta_first]
  funext j
  cases j using Fin.cases <;> simp only [gaps_zero,gaps_succ,Pi.add_apply,Pi.smul_apply]
  rw [smul_sub]
  abel

lemma response_axis (M : Multiplet F r) (hw : F.Fixed) (u : Fin n → Args r) (i : Fin n)
    {a : Four} {q : Points n} (hy : gaps a q ∈ positive n) :
    response F (M.label ∘ u) i (gaps a q) =
      -deriv (fun t : ℝ => M.schwinger u (q + t • eventTime i)) 0 := by
  unfold response
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hc : Continuous (fun t : ℝ => gaps a q + t • direction i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hp := hc.continuousAt.eventually ((positive_open _).mem_nhds
      (by simpa using! hy : gaps a q + (0:ℝ) • direction i ∈ positive (n+1)))
    filter_upwards [hp] with t ht
    rw [move_gaps] at ht ⊢
    exact (M.schwinger_ordered hw u ht).symm

end SpinGap.Pilot.ChargeBoundary
