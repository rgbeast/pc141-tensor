module

public import MultiIndex

@[expose] public section

/-! One Fourier–Laplace test for the two words with the stress event as the origin. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open TensorWightman.QFT.Wightman.System (lower sharp)
open Wightman.System (wickTest wickPair)
open Residual (Form packet)
variable {n m : ℕ} {x : Points n} {y : Points m}

lemma lower_involutive (q : Points n) : lower n (lower n q) = q := by
  funext i
  change ((q i).1,-(-(q i).2)) = _
  rw [neg_neg]

lemma lower_norm (q : Points n) : ‖lower n q‖ = ‖q‖ := by
  have hb (p : Points n) : ‖lower n p‖ ≤ ‖p‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change ‖((p i).1,-(p i).2)‖ ≤ ‖p‖
    simpa only [Prod.norm_def,norm_neg] using! norm_le_pi_norm p i
  exact le_antisymm (hb _) (by simpa only [lower_involutive] using! hb (lower n q))

lemma lower_forward {q : Points n} (hq : q ∈ Cone.cone n) : lower n q ∈ Cone.cone n := by
  intro i
  change ‖-(q i).2‖ ≤ (q i).1
  rw [norm_neg]
  exact hq i

def energySide (x : Points n) := (Cone.exponent n x).comp (lower n).toContinuousLinearMap

def energyPair (x : Points n) (y : Points m) : Form (Sides n m) :=
  (Complex.conjCLE.toContinuousLinearMap.comp (energySide x)).comp
    (ContinuousLinearMap.fst ℝ _ _) + (energySide y).comp (ContinuousLinearMap.snd ℝ _ _)

lemma pair_eval (x : Points n) (y : Points m) (q : Sides n m) :
    energyPair x y q = conj (energySide x q.1) + energySide y q.2 := rfl

lemma pair_damping (hx : x ∈ positive n) (hy : y ∈ positive m) :
    energyPair x y ∈ Residual.interior (chamberMom n m) := by
  obtain ⟨a,ha,ha'⟩ := Cone.damping hx
  obtain ⟨b,hb,hb'⟩ := Cone.damping hy
  refine ⟨min a b,lt_min ha hb,fun p hp => ?_⟩
  have hl := ha' _ (lower_forward hp.1)
  have hr := hb' _ (lower_forward hp.2)
  rw [lower_norm] at hl hr
  rw [pair_eval,Complex.add_re,Complex.conj_re,Prod.norm_def]
  refine (add_le_add hl hr).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left a b) (norm_nonneg p.1)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right a b) (norm_nonneg p.2)
  have h₃ := mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
    (lt_min ha hb).le
  rw [mul_add] at h₃
  linarith

lemma wick_germ (hx : x ∈ positive n) {p : Points n} (hp : p ∈ Cone.cone n) :
    ⇑(wickTest x) =ᶠ[𝓝 p] fun q => Complex.exp (energySide x q) :=
  (Residual.packet_near (Cone.damping hx) (lower_forward hp)).comp_tendsto
    ((lower n).continuous.tendsto p)

lemma pair_germ (hx : x ∈ positive n) (hy : y ∈ positive m)
    {p : Sides n m} (hp : p ∈ chamberMom n m) :
    ⇑(wickPair x y) =ᶠ[𝓝 p] fun q => Complex.exp (energyPair x y q) := by
  filter_upwards [(wick_germ hx hp.1).comp_tendsto continuousAt_fst,
    (wick_germ hy hp.2).comp_tendsto continuousAt_snd] with q h₁ h₂
  change conj (wickTest x q.1) * wickTest y q.2 = _
  rw [show wickTest x q.1 = _ from h₁,show wickTest y q.2 = _ from h₂,pair_eval]
  simp only [comp_apply,Complex.exp_add,Complex.exp_conj]

def packetPair (x : Points n) (y : Points m) :=
  packet (chamberMom n m) (energyPair x y)

lemma wick_kernel {T : Kernel n m} (h : Carriers.OnCompact (chamberMom n m) T)
    (hx : x ∈ positive n) (hy : y ∈ positive m) :
    T (wickPair x y) = T (packetPair x y) :=
  germ_eq h (chamber_closed _ _) (fun _ hp =>
    (pair_germ hx hy hp).trans (Residual.packet_near (pair_damping hx hy) hp).symm)

def freq (x : Four) : Form Four := Intervals.exponent x.1 (-x.2)

lemma freq_formula (x p : Four) :
    freq x p = ↑(-(x.1*p.1)) - Complex.I * ↑(Pairing.dot p.2 x.2) := by
  change ↑(-(x.1*p.1)) + Complex.I * ↑(Pairing.dot p.2 (-x.2)) = _
  rw [dot_neg'',Complex.ofReal_neg,Complex.ofReal_neg,mul_neg,sub_eq_add_neg]

lemma energy_one (x p : Four) : Lists.Cut.term x p = freq x p := by
  apply Complex.ext <;>
    simp [Lists.Cut.term,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,
      Pair.single,Corr.down_apply,freq_formula,Pairing.dot]
  ring

lemma energy_split (x p : Points (n+1)) :
    energySide x p = freq (x 0) (p 0) + energySide (Fin.tail x) (Fin.tail p) := by
  change Cone.exponent (n+1) x (lower (n+1) p) = _
  rw [TensorWightman.QFT.Wightman.System.scalar_split,← energy_one]
  rfl

lemma side_product (x p : Points n) :
    Complex.exp (energySide x p) = ∏ i, Complex.exp (freq (x i) (p i)) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim p 0,map_zero,Complex.exp_zero,Finset.prod_of_isEmpty]
  | succ n ih =>
    rw [energy_split,Complex.exp_add,ih,Fin.prod_univ_succ]
    rfl

def fromLeftGap (s : ℝ) (q u : Four) : Four := (u.1 + s/2 + q.1,u.2 - q.2)
def fromRightGap (s : ℝ) (q v : Four) : Four := (v.1 + s/2 - q.1,v.2 - q.2)

def leftList (s : ℝ) (x : Points (n+1)) (q : Four) :=
  TensorWightman.QFT.Wightman.System.prepend (fromLeftGap s q (x 0)) (Fin.tail x)

def rightList (s : ℝ) (y : Points (m+1)) (q : Four) :=
  TensorWightman.QFT.Wightman.System.prepend (fromRightGap s q (y 0)) (Fin.tail y)

variable {x : Points (n+1)} {y : Points (m+1)} {s : ℝ} {q : Four}

lemma positive_lists (hx : x ∈ positive (n+1)) (hy : y ∈ positive (m+1))
    (hs : 2 ≤ s) (hq : |q.1| < 1) :
    leftList s x q ∈ positive (n+1) ∧ rightList s y q ∈ positive (m+1) := by
  rw [abs_lt] at hq
  have hx' : 0 < (x 0).1 := hx 0
  have hy' : 0 < (y 0).1 := hy 0
  exact ⟨TensorWightman.QFT.Wightman.System.positive_prepend (by change 0 < (x 0).1 + s/2 + q.1; linarith)
    (fun k => hx k.succ),TensorWightman.QFT.Wightman.System.positive_prepend
      (by change 0 < (y 0).1 + s/2 - q.1; linarith) (fun k => hy k.succ)⟩

end SpinGap.Pilot.Multi
