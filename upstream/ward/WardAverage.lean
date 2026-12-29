module

public import WardContinuous

@[expose] public section

/-! Fubini for arbitrary compact families of separated configurations
and continuous complex weights. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet F r} {A : StressTensor F}
open Multi
open Flux (Ix)
variable {Y : Type} [TopologicalSpace Y] {P : Y → Config r} {a : Y → ℂ}
    {χ : Four → ℝ}

lemma moving_term (J : M.Contains A) (hw : F.Fixed) (hm : Moving P)
    (hp : ∀ y, Simple (P y)) (hc : ∀ y, FlatCut (P y) χ) (c : Ix) :
    Continuous (fun p : Y × Four => term J (P p.1) χ c p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨y,z⟩
  obtain ⟨n,u,q,hq,he⟩ := hm y
  have hi := hp y
  have ht := hc y
  rw [he.eq_of_nhds,simple_pack] at hi
  rw [he.eq_of_nhds] at ht
  have hj : ContinuousAt (fun p : Y × Four => (q p.1,p.2)) (y,z) :=
    (hq.comp continuousAt_fst).prodMk continuousAt_snd
  apply ((term_continuous J hw hi ht c z).comp (f := fun p : Y × Four => (q p.1,p.2)) hj).congr
  filter_upwards [continuousAt_fst.eventually he] with p he'
  simp only [comp_apply,he']

variable [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

lemma weighted_term_int (J : M.Contains A) (hw : F.Fixed) (hm : Moving P)
    (hp : ∀ y, Simple (P y)) (hc : ∀ y, FlatCut (P y) χ)
    (hk : HasCompactSupport χ) (ha : Continuous a) (c : Ix) :
    Integrable (fun p : Y × Four => a p.1 * term J (P p.1) χ c p.2) (μ.prod volume) := by
  have ht := (ha.comp continuous_fst).fun_mul (moving_term J hw hm hp hc c)
  let := Measure.prod.instIsFiniteMeasureOnCompacts μ (volume : Measure Four)
  apply ht.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (show IsCompact (tsupport χ) from hk))
  intro p hx
  refine ⟨mem_univ _,?_⟩
  by_contra hn
  exact hx (by simp only [term_zero J _ c hn,mul_zero])

lemma average_term (J : M.Contains A) (hw : F.Fixed) (hm : Moving P)
    (hp : ∀ y, Simple (P y)) (hc : ∀ y, FlatCut (P y) χ)
    (hk : HasCompactSupport χ) (ha : Continuous a) (c : Ix) :
    Integrable (fun y => a y * ∫ x, term J (P y) χ c x) μ ∧
    (∫ y, a y * (∫ x, term J (P y) χ c x) ∂μ) =
      ∫ x, (Flux.partialD c χ x : ℂ) * ∫ y, a y * J.component (P y) 0 c x ∂μ := by
  have hi := weighted_term_int μ J hw hm hp hc hk ha c
  have he (y : Y) : a y * (∫ x, term J (P y) χ c x) = ∫ x, a y * term J (P y) χ c x :=
    (integral_const_mul _ _).symm
  simp_rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun y x => a y * term J (P y) χ c x) hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [term,mul_left_comm]

theorem average_flux (J : M.Contains A) (hw : F.Fixed) (hm : Moving P)
    (hp : ∀ y, Simple (P y)) (hc : ∀ y, FlatCut (P y) χ)
    (hk : HasCompactSupport χ) (ha : Continuous a) :
    (∫ y, a y * pointFlux J (P y) χ ∂μ) =
      ∑ c : Ix, ∫ x, (Flux.partialD c χ x : ℂ) * ∫ y, a y * J.component (P y) 0 c x ∂μ := by
  have ht := average_term μ J hw hm hp hc hk ha
  simp only [pointFlux,Finset.mul_sum]
  rw [integral_finsetSum _ (fun c _ => (ht c).1)]
  exact Finset.sum_congr rfl (fun c _ => (ht c).2)

end SpinGap.Pilot.ChargeBoundary
