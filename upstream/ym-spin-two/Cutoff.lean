module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Schwartz
public import TensorWightman.Carriers
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open scoped ContDiff

open Set Filter Topology MeasureTheory ContinuousLinearMap Metric
open scoped Convolution
namespace SpinGap
noncomputable section

/-- Haar measure on the product of two four-momentum spaces. -/
abbrev μ8 : Measure Momenta := TensorWightman.Residual.haarP Momenta
local instance reg8 : μ8.Regular := TensorWightman.Residual.regP
local instance neg8 : μ8.IsNegInvariant := TensorWightman.Residual.negP

lemma conv_bound (n : ℕ) {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] ℝ →L[ℝ] V) (f : Momenta → U)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (g : Momenta → ℝ) (hg : LocallyIntegrable g μ8) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (f ⋆[L, μ8] g) x‖ ≤ B := by
  obtain ⟨B,h⟩ := TensorWightman.Residual.conv_bound n L f hc hf
  exact ⟨B,h g hg hb⟩

variable {τ m : ℝ}

def shell (m : ℝ) : Set Momenta := {z |
  ‖z.1.2‖ ≤ z.1.1 ∧ ‖z.2.2‖ ≤ z.2.1 ∧
  m^2+z.1.2.1^2 ≤ z.1.1^2 ∧ m^2+z.2.2.1^2 ≤ z.2.1^2}

def bump8 (ht : 0 < τ) : ContDiffBump (0 : Momenta) :=
  TensorWightman.Residual.bumpP Momenta ht

def mask (S : Set Momenta) (τ : ℝ) := TensorWightman.Residual.mask S τ

def cutoff (S : Set Momenta) (ht : 0 < τ) := TensorWightman.Residual.cutoff S ht

lemma mask_local (S : Set Momenta) (τ : ℝ) : LocallyIntegrable (mask S τ) μ8 :=
  TensorWightman.Residual.mask_local S τ

lemma cutoff_smooth (S : Set Momenta) (ht : 0 < τ) : ContDiff ℝ ∞ (cutoff S ht) :=
  TensorWightman.Residual.cutoff_smooth S ht

lemma cutoff_bounds (S : Set Momenta) (ht : 0 < τ) (n : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (cutoff S ht) x‖ ≤ B := by
  obtain ⟨B,h⟩ := TensorWightman.Residual.cutoff_bounds Momenta ht n
  exact ⟨B,h S⟩

lemma cutoff_one {S : Set Momenta} (ht : 0 < τ) {x : Momenta}
    (hx : x ∈ thickening (τ/8) S) : cutoff S ht x = 1 :=
  TensorWightman.Residual.cutoff_one ht hx

lemma cutoff_support (S : Set Momenta) (ht : 0 < τ) :
    tsupport (cutoff S ht) ⊆ thickening (τ/2) S :=
  TensorWightman.Residual.cutoff_support S ht

lemma shell_geometry {x : Momenta} (hx : x ∈ thickening (τ/2) (shell m)) :
    InTube τ x ∧ ∃ t : Tube m τ,
      t.energy = (x.1.1+x.2.1)/2 ∧ t.transfer = x.1.2.1-x.2.2.1 := by
  obtain ⟨z,⟨ha,hb,hp,ht⟩,hz⟩ := mem_thickening_iff.mp hx
  rw [dist_eq_norm] at hz
  refine ⟨⟨z,hz.le,ha,hb⟩,⟨_,_,?_⟩,rfl,rfl⟩
  refine ⟨z.1.2.1,z.2.2.1,z.1.1,z.2.1,(norm_nonneg _).trans ha,(norm_nonneg _).trans hb,hp,ht,?_⟩
  have a : ‖x.1.1-z.1.1‖ ≤ τ/2 := (norm_fst_le (x-z).1).trans ((norm_fst_le (x-z)).trans hz.le)
  have b : ‖x.2.1-z.2.1‖ ≤ τ/2 := (norm_fst_le (x-z).2).trans ((norm_snd_le (x-z)).trans hz.le)
  have c : ‖x.1.2.1-z.1.2.1‖ ≤ τ/2 :=
    (norm_fst_le (x-z).1.2).trans ((norm_snd_le (x-z).1).trans ((norm_fst_le (x-z)).trans hz.le))
  have d : ‖x.2.2.1-z.2.2.1‖ ≤ τ/2 :=
    (norm_fst_le (x-z).2.2).trans ((norm_snd_le (x-z).2).trans ((norm_snd_le (x-z)).trans hz.le))
  rw [Real.norm_eq_abs,abs_le] at a b c d
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma cutoff_jet_zero {S : Set Momenta} (ht : 0 < τ) {x : Momenta}
    (hx : x ∉ thickening (τ/2) S) (j : ℕ) :
    iteratedFDeriv ℝ j (cutoff S ht) x = 0 :=
  TensorWightman.Residual.cutoff_jet_zero ht hx j

/-- Local bounds on derivatives suffice for all Schwartz seminorms. -/
lemma cutoff_product (S : Set Momenta) (ht : 0 < τ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Momenta → ℂ), ContDiff ℝ ∞ g →
      ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ j, ∀ x ∈ thickening (τ/2) S, ‖x‖^k * ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => cutoff S ht y • g y) x‖ ≤ C*B := by
  obtain ⟨C,hC,h⟩ := TensorWightman.Residual.cutoff_product (P := Momenta) ht j
  exact ⟨C,hC,h S⟩

def meanE (x : Momenta) := (x.1.1+x.2.1)/2
def transfer (x : Momenta) := x.1.2.1-x.2.2.1

/-- Derivative bounds for the uncut heat and kernel product. -/
structure HeatProfile where
  g : ℝ → ℝ → ℝ → Momenta → ℂ
  regular : ∀ s q r, ContDiff ℝ ∞ (g s q r)
  localize : ∀ s q r : ℝ, 5 ≤ s → 0 < r → r ≤ 1 → ∀ j x,
    iteratedFDeriv ℝ j (g s q r) x ≠ 0 → |q-transfer x| ≤ r
  bound : ∀ K : ℕ, ∃ (D : ℝ) (N P : ℕ), 0 ≤ D ∧
    ∀ s q r : ℝ, 5 ≤ s → 0 < r → r ≤ 1 → ∀ j ≤ K, ∀ x,
    ‖iteratedFDeriv ℝ j (g s q r) x‖ ≤
      D * s^P / r^N * Real.exp (-(s-4)*meanE x)

namespace HeatProfile
variable (H : HeatProfile)

lemma local_weight (m : ℝ) (K : ℕ) :
    ∃ (C : ℝ) (N P : ℕ), 0 ≤ C ∧ ∀ (η τ R s q r : ℝ),
    0 < η → τ ≤ 1 → τ ≤ η/2 → 5 ≤ s → edgeR m q ≤ R → 0 < r → r ≤ τ →
    ∀ k ≤ K, ∀ j ≤ K, ∀ x ∈ thickening (τ/2) (shell m),
      ‖x‖^k * ‖iteratedFDeriv ℝ j (H.g s q r) x‖ ≤
        C * Real.exp (5*R) * s^P / r^N * Real.exp (s*(η-edgeR m q)) := by
  obtain ⟨D,N,P,hD,hb⟩ := H.bound K
  obtain ⟨A,hA,ha⟩ := absorb_weight K
  refine ⟨4^K*D*A,N,P,by positivity,?_⟩
  intro η τ R s q r hη ht ht' hs hq hr hr' k hk j hj x hx
  obtain ⟨hu,t,he,hp⟩ := shell_geometry hx
  have he' : t.energy = meanE x := he
  by_cases hz : iteratedFDeriv ℝ j (H.g s q r) x = 0
  · rw [hz,norm_zero,mul_zero]
    positivity
  have hl := H.localize s q r hs hr (hr'.trans ht) j x hz
  have hed := t.edge ht' hr' (q := q) (by rw [hp]; exact hl)
  have hlow := t.lower ht
  have hw := heat_weight hA (ha _ hlow) hs hed hq hη
  rw [he'] at hw hlow
  have h1 : 1 ≤ 2+meanE x := by linarith
  have hn : ‖x‖^k ≤ (4:ℝ)^K * (2+meanE x)^K := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hu.weight ht) k).trans
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
      (pow_le_pow_right₀ h1 hk) (pow_nonneg (zero_le_one.trans h1) _) (by positivity)
  apply (mul_le_mul hn (hb s q r hs hr (hr'.trans ht) j hj x) (norm_nonneg _) (by positivity)).trans
  calc
    _ = (4^K * (D*s^P/r^N)) * ((2+meanE x)^K * Real.exp (-(s-4)*meanE x)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

def test (m : ℝ) (ht : 0 < τ) (ht1 : τ ≤ 1) (s q r : ℝ)
    (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ) : Tests where
  toFun x := cutoff (shell m) ht x • H.g s q r x
  smooth' := (cutoff_smooth _ ht).smul (H.regular s q r)
  decay' := by
    intro k j
    obtain ⟨C,N,P,hC,h⟩ := H.local_weight m (max k j)
    obtain ⟨B,_,hb⟩ := cutoff_product (shell m) ht j
    have hl := h 2 τ (edgeR m q) s q r (by norm_num) ht1 (by linarith) hs le_rfl hr hr'
      k (le_max_left _ _)
    exact ⟨_,hb _ (H.regular s q r) k
      (C*Real.exp (5*edgeR m q)*s^P/r^N*Real.exp (s*(2-edgeR m q))) (by positivity)
      (fun i hi => hl i (hi.trans (le_max_right _ _)))⟩

lemma test_near (m : ℝ) (ht : 0 < τ) (ht1 : τ ≤ 1) (s q r : ℝ)
    (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ) {x : Momenta} (hx : x ∈ shell m) :
    ⇑(H.test m ht ht1 s q r hs hr hr') =ᶠ[𝓝 x] H.g s q r := by
  have h : x ∈ thickening (τ/8) (shell m) :=
    mem_thickening_iff.mpr ⟨x,hx,by rw [dist_self]; positivity⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with y hy
  change cutoff (shell m) ht y • H.g s q r y = _
  rw [cutoff_one ht hy,one_smul]

end HeatProfile

structure CutoffSpectrum (m : ℝ) (a : ℝ → Space3 → ℂ) extends Kernel where
  W : Tempered
  H : HeatProfile
  pairing : ∀ τ : ℝ, ∀ ht : 0 < τ, ∀ ht1 : τ ≤ 1, ∀ᶠ s in atTop,
    ∀ (q r : ℝ) (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ),
    W (H.test m ht ht1 s q r hs hr hr') = smooth a φ s q r

def CutoffSpectrum.toAverage {a : ℝ → Space3 → ℂ} (T : CutoffSpectrum m a) :
    SpectralAverage m a where
  toKernel := T.toKernel
  distribution := by
    intro S hS η hη
    let τ := min 1 (η/2)
    have ht : 0 < τ := lt_min zero_lt_one (half_pos hη)
    have ht1 : τ ≤ 1 := min_le_left _ _
    have hη' : τ ≤ η/2 := min_le_right _ _
    obtain ⟨K,C,hC,hw⟩ := finite_order T.W
    obtain ⟨D,N,P,hD,hb⟩ := T.H.local_weight m K
    obtain ⟨R,hR⟩ := (hS.image (show Continuous (edgeR m) by unfold edgeR; fun_prop)).bddAbove
    choose A hA ha using cutoff_product (shell m) ht
    let L := ∑ i ∈ Finset.range (K+1), A i
    have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hA i)
    refine ⟨N,P,C*L*D*Real.exp (5*R),τ,by positivity,ht,?_⟩
    filter_upwards [T.pairing τ ht ht1, eventually_ge_atTop (5:ℝ)] with s he hs q hq r hr hr'
    let B := D * Real.exp (5*R) * s^P / r^N * Real.exp (s*(η-edgeR m q))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hl := hb η τ R s q r hη ht1 hη' hs (hR (mem_image_of_mem _ hq)) hr hr'
    rw [← he q r hs hr hr']
    have hf := hw (T.H.test m ht ht1 s q r hs hr hr') (L*B) (mul_nonneg hL hB)
    apply le_trans _ (show r^N * (C*(L*B)) ≤ _ from le_of_eq (by
      dsimp only [B]
      field_simp))
    apply mul_le_mul_of_nonneg_left (hf ?_) (by positivity)
    intro k hk j hj x
    have hjL : A j ≤ L := Finset.single_le_sum (f := A) (fun i _ => hA i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (ha j _ (T.H.regular s q r) k B hB (fun i hi => hl k hk i (hi.trans hj)) x).trans
      (mul_le_mul_of_nonneg_right hjL hB)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Operator.cutoff_gap [Nontrivial E] {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (CutoffSpectrum m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply Operator.average_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toAverage⟩⟩

#print axioms cutoff_smooth
#print axioms cutoff_bounds
#print axioms cutoff_one
#print axioms cutoff_support
#print axioms shell_geometry
#print axioms cutoff_jet_zero
#print axioms cutoff_product
#print axioms HeatProfile.local_weight
#print axioms HeatProfile.test
#print axioms HeatProfile.test_near
#print axioms CutoffSpectrum.toAverage
#print axioms Operator.cutoff_gap
end
end SpinGap
