module

public import MultiPosition

@[expose] public section

open scoped ContDiff

/-! Well-definedness and cutoff independence for every signed real word in equation (1). -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

structure RealTest (n : ℕ) where
  f : Points n → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  ordered : ∀ x ∈ tsupport f, (∀ j, 0 < (x j).1) ∧ StrictMono (fun j => (x j).1)

namespace RealTest
variable (v : RealTest n) (u : Fin n → Args r)
abbrev X := ↥(tsupport v.f)
def μ : Measure v.X := Measure.comap Subtype.val volume
def word (x : v.X) := pack u x.val
def weight (x : v.X) : ℂ := v.f x.val

instance compactX : CompactSpace v.X := isCompact_iff_compactSpace.mp v.compact

instance finiteX : IsFiniteMeasure v.μ where
  measure_univ_lt_top := by
    let := volumePositions n
    rw [μ,(MeasurableEmbedding.subtype_coe (isClosed_tsupport v.f).measurableSet).comap_apply,
      image_univ,Subtype.range_coe]
    exact v.compact.measure_lt_top

lemma cont : Continuous v.weight :=
  Complex.continuous_ofReal.comp (v.smooth.continuous.comp continuous_subtype_val)
lemma moving : Moving (v.word u) := moving_pack u continuous_subtype_val
lemma upper (x : v.X) : Upper (v.word u x) :=
  strict_upper _ (full_strict (v.ordered x x.property).1 (v.ordered x x.property).2)

def vector := M.superpose v.μ (v.word u) v.weight

variable (A : StressTensor W) {s : ℝ}

include A in
theorem heat (hw : W.Fixed) (hs : 0 ≤ s) :
    M.smearedAt u v.f s 0 = ⟪d.o.Q (v.vector M u),System.heatOp d s (d.o.Q (v.vector M u))⟫_ℂ :=
  M.profile_empty A v.μ hw (v.moving u) v.cont (v.upper u) hs

include A in
theorem derivative (hw : W.Fixed) (hs : 2 ≤ s) :
    HasDerivAt (fun t => M.smearedAt u v.f t 0) (-response d (v.vector M u) s) s := by
  let ψ := v.vector M u
  apply ((A.original_response ψ hs).sub_const ⟪ψ,d.o.P ψ⟫_ℂ).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by linarith : 0 < s)] with t ht
  exact (v.heat M u A hw ht.le).trans (centered_heat A ψ t)

def cut (hs : 2 < s) (χ : Four → ℝ) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : separates v.f s χ) : Flux.WardCut (locus (pairs (v.word u) s)) where
  χ := χ
  smooth := hc
  compact := hk
  values := by
    rintro z ⟨p,e,h,rfl⟩
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨a,ha,rfl⟩ := mem_change.mp h
      have hh := delay_time (Upper.slot (v.upper u p.1.1) p.1.2) ha
      have ht : ¬0 < (TensorWightman.QFT.Corr.rt a.2).1 := not_lt.mpr (neg_nonpos.mpr (by linarith))
      obtain ⟨b,hb,rfl⟩ := mem_change.mp ha
      have hb' : b ∈ v.word u p.1.1 := by
        simp only [choices,Multi.slot] at hb
        split_ifs at hb <;> simp_all only [Multiset.notMem_zero]
      obtain ⟨i,rfl⟩ := mem_pack.mp hb'
      exact (he _ p.1.1.property i).2.trans (EventuallyEq.of_eq (by rw [ite_eq_right ht]))
    · have ht := delay_time (Upper.slot (v.upper u p.2.1) p.2.2) h
      have ht' : 0 < e.2.1 := by linarith
      obtain ⟨b,hb,rfl⟩ := mem_change.mp h
      have hb' : b ∈ v.word u p.2.1 := by
        simp only [choices,Multi.slot] at hb
        split_ifs at hb <;> simp_all only [Multiset.notMem_zero]
      obtain ⟨i,rfl⟩ := mem_pack.mp hb'
      exact (he _ p.2.1.property i).1.trans (EventuallyEq.of_eq (by rw [ite_eq_left ht']))

variable {M} {A : StressTensor W} (J : M.Contains A)
open Flux (Ix)

def summand (χ : Four → ℝ) (s : ℝ) (c : Ix) (q : Four) :=
  (Flux.partialD c χ q : ℂ) *
    M.smearedAt u v.f s (single (J.put (stressArg 0 c)) q)

theorem integrable (hw : W.Fixed) (hs : 2 < s)
    {χ : Four → ℝ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : separates v.f s χ) (c : Ix) : Integrable (v.summand u J χ s c) := by
  have h := (J.classicalPair v.μ hw (v.moving u) v.cont (v.upper u)
    (show 0 ≤ s by linarith)).smooth 0 c
  exact h.cont.int ((v.cut u hs χ hc hk he).grad c)

theorem unique (hw : W.Fixed) (hs : 2 < s)
    {χ χ' : Four → ℝ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : separates v.f s χ) (hc' : ContDiff ℝ ∞ χ') (hk' : HasCompactSupport χ')
    (he' : separates v.f s χ') (κ : ℂ) :
    κ * ∑ c, ∫ q, v.summand u J χ s c q = κ * ∑ c, ∫ q, v.summand u J χ' s c q :=
  J.flux_unique v.μ hw (v.moving u) v.cont (v.upper u) (by linarith : 0 ≤ s) κ
    (v.cut u hs χ hc hk he) (v.cut u hs χ' hc' hk' he')

end RealTest

namespace RealTest
variable (v : RealTest n) (u : Fin n → Args r)
lemma enclosed : ∃ R : ℝ, ∀ y, Enclosed R (v.word u y) := by
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn (show IsCompact (tsupport v.f)
    from v.compact) continuous_id.continuousOn
  refine ⟨C+1,fun y z hz => ?_⟩
  obtain ⟨i,rfl⟩ := mem_pack.mp hz
  exact lt_of_le_of_lt ((norm_le_pi_norm y.val i).trans (hC y y.property)) (lt_add_one _)

include u in
lemma exists_cut {s : ℝ} (hs : 2 < s) :
    ∃ χ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ separates v.f s χ := by
  let S := region (v.upper u) (v.enclosed u).choose_spec hs.le
  let w := S.cut (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  refine ⟨w.χ,w.smooth,w.compact,?_⟩
  intro x hx i
  let y : v.X := ⟨x,hx⟩
  let p : Copies v.X := ((y,false),(y,false))
  have h : (u i,x i) ∈ v.word u y := mem_pack.mpr ⟨i,rfl⟩
  let e := (u i,x i + (s/2,0))
  have hd : e ∈ delay s (v.word u y) := mem_change.mpr ⟨_,h,rfl⟩
  have h₁ : e.2 ∈ locus (pairs (v.word u) s) :=
    ⟨p,e,Multiset.mem_add.mpr (Or.inr hd),rfl⟩
  have h₂ : Corr.rt e.2 ∈ locus (pairs (v.word u) s) :=
    ⟨p,_,Multiset.mem_add.mpr (Or.inl (mem_change.mpr ⟨_,hd,rfl⟩)),rfl⟩
  have hp : 0 < e.2.1 :=
    add_pos ((v.ordered x hx).1 i) (by linarith : (0:ℝ) < s/2)
  have hn : ¬0 < (Corr.rt e.2).1 := not_lt.mpr (neg_nonpos.mpr hp.le)
  constructor
  · simpa only [ite_eq_left hp] using! w.values _ h₁
  · simpa only [ite_eq_right hn] using! w.values _ h₂

end RealTest

open Fields (Index)

def SingleCut (A : StressTensor W) (κ : ℂ) : Prop :=
  ∀ {m : ℕ} (i : Fin (m+1) → Index r) (v : RealTest (m+1)) (s : ℝ), 2 < s →
    ∃ χ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ separates v.f s χ ∧
      response d (v.vector (M.adjoin A) (polarizations i)) s =
        κ * ∑ c, ∫ q, v.summand (polarizations i) (M.contains A) χ s c q

theorem equation_one_iff (A : StressTensor W) (κ : ℂ) (hw : W.Fixed) :
    M.EquationOne A κ ↔ M.SingleCut A κ := by
  constructor
  · intro h m i v s hs
    obtain ⟨χ,hc,hk,he⟩ := v.exists_cut (polarizations i) hs
    refine ⟨χ,hc,hk,he,?_⟩
    have hh := h i v.f v.smooth v.compact v.ordered s hs χ hc hk he
    rw [(v.derivative _ _ A hw hs.le).deriv,neg_neg] at hh
    exact hh
  · intro h m i f hf hk ho s hs χ hc hj he
    let v : RealTest (m+1) := ⟨f,hf,hk,ho⟩
    obtain ⟨χ',hc',hj',he',hh⟩ := h i v s hs
    have h₁ := (v.derivative (M.adjoin A) (polarizations i) A hw hs.le).deriv
    have h₂ := v.unique (polarizations i) (M.contains A) hw hs hc' hj' he' hc hj he κ
    exact ((congrArg Neg.neg h₁).trans (neg_neg _)).trans (hh.trans h₂)

end SpinGap.Pilot.Wightman.Multiplet
