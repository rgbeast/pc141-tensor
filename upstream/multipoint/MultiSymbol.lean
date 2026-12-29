module

public import MultiAxes

@[expose] public section

/-! Trace subtraction commutes with each signed quarter-turn and yields the physical curl symbol. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

open Polarization (Momentum metric)
variable {B C : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
abbrev Jet (B : Type) := Ix → Ix → Ix → B

def diagonalPart (f : Jet B) (a b c : Ix) :=
  if b = c then ∑ j, f a j j else 0

def adjust (f : Jet B) (a b c : Ix) : B :=
  f a b c - f b a c - (3⁻¹ : ℂ) • (diagonalPart f a b c - diagonalPart f b a c)

lemma map_adjust (L : B →ₗ[ℂ] C) (f : Jet B) (a b c : Ix) :
    L (adjust f a b c) = adjust (fun i j k => L (f i j k)) a b c := by
  simp only [adjust,diagonalPart,map_sub,_root_.map_smul,map_sum,apply_ite L,map_zero]

/-- A common scalar everywhere in a first jet includes the exponential
and the Fourier derivative phase. -/
def jetSymbol (D : Direction) (z : ℂ) (p : Momentum) (T : Polarization.Tensor) : Jet ℂ :=
  fun a b c => z * gamma D a * ↑(p (exchange D a)) *
    (gamma D b * gamma D c) * T (exchange D b) (exchange D c)

def phase3 (D : Direction) (a b c : Ix) := gamma D a * gamma D b * gamma D c

lemma symbol_trace (D : Direction) (z : ℂ) (p : Momentum) (T : Polarization.Tensor) (a : Ix) :
    (∑ i, jetSymbol D z p T a i i) =
    -(z * gamma D a * ↑(p (exchange D a))) * Polarization.trace T := by
  rw [Polarization.trace,Finset.mul_sum,← Equiv.sum_comp (exchange D)
    (fun i => -(z * gamma D a * ↑(p (exchange D a))) * (↑(Polarization.sign i) * T i i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [jetSymbol,← pow_two,gamma_sq]
  ring

lemma diagonal_symbol (D : Direction) (z : ℂ) (p : Momentum) (T : Polarization.Tensor)
    (a b c : Ix) :
    diagonalPart (jetSymbol D z p T) a b c =
    z * phase3 D a b c * ↑(metric (exchange D b) (exchange D c)) * ↑(p (exchange D a)) *
      Polarization.trace T := by
  rw [diagonalPart,metric]
  by_cases h : b = c
  · subst c
    rw [ite_eq_left rfl,ite_eq_left rfl,symbol_trace,phase3,mul_assoc (gamma D a),
      ← pow_two,gamma_sq]
    unfold Polarization.sign
    split <;> simp
  · rw [ite_eq_right h,ite_eq_right ((exchange D).injective.ne h)]
    simp

theorem adjust_symbol (D : Direction) (z : ℂ) (p : Momentum) (T : Polarization.Tensor)
    (a b c : Ix) :
    adjust (jetSymbol D z p T) a b c =
      z * phase3 D a b c * Polarization.curl p T (exchange D a) (exchange D b) (exchange D c) := by
  simp only [adjust,diagonal_symbol,jetSymbol,Polarization.curl,smul_eq_mul,phase3]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : P.Family)

lemma psi_diagonal (f : Jet E) (a b c : Ix) :
    ∀ᵐ x ∂F.measure, F.ψ (diagonalPart f a b c) x =
      diagonalPart (fun i j k => F.ψ (f i j k) x) a b c := by
  by_cases h : b = c
  · simp only [diagonalPart,h,ite_true]
    exact Source.psi_sum F _ _
  · simp only [diagonalPart,ite_eq_right h]
    exact F.psi_zero

lemma psi_adjust (f : Jet E) (a b c : Ix) :
    ∀ᵐ x ∂F.measure, F.ψ (adjust f a b c) x =
      adjust (fun i j k => F.ψ (f i j k) x) a b c := by
  let u := diagonalPart f a b c
  let v := diagonalPart f b a c
  filter_upwards [F.sub (f a b c - f b a c) ((3⁻¹:ℂ) • (u-v)),F.sub (f a b c) (f b a c),
    Source.psi_smul F (3⁻¹:ℂ) (u-v),F.sub u v,psi_diagonal F f a b c,
    psi_diagonal F f b a c] with x hx ht hs hu ha hb
  change F.ψ (f a b c - f b a c - (3⁻¹:ℂ) • (u-v)) x = _
  rw [hx,ht,hs,hu]
  dsimp only [u,v]
  rw [ha,hb]
  rfl

omit [CompleteSpace E] in
lemma inner_adjust (f : Jet E) (w : E) (a b c : Ix) :
    ⟪w,adjust f a b c⟫_ℂ = adjust (fun i j k => ⟪w,f i j k⟫_ℂ) a b c :=
  map_adjust (innerSL ℂ w).toLinearMap f a b c

end SpinGap.Pilot.Multi

namespace SpinGap.Diagonal.Resolution
open Flux (Ix)
open Polarization (curl)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : Resolution E}

def Silent (R : Resolution E) (x : R.X) : Prop :=
  ∀ a b c, curl (R.p x) (R.t x) a b c = 0

theorem created_iff {u : E} :
    R.Created u ↔ ∀ᵐ x ∂R.μ, R.Silent x → R.ψ u x = 0 := by
  constructor
  · intro h
    filter_upwards [h] with x hx he
    obtain ⟨f,hf⟩ := hx
    unfold Silent at he
    simp only [hf,he,mul_zero,Finset.sum_const_zero]
  intro h
  filter_upwards [h] with x hx
  by_cases hs : R.Silent x
  · exact ⟨fun _ _ _ => 0,by simp [hx hs]⟩
  unfold Silent at hs
  push Not at hs
  obtain ⟨a,b,c,hc⟩ := hs
  refine ⟨fun i j k => if i = a then if j = b then if k = c then
    R.ψ u x / curl (R.p x) (R.t x) a b c else 0 else 0 else 0,?_⟩
  simp [ite_mul,Finset.sum_ite_irrel,div_mul_cancel₀ _ hc]

lemma created_symbol {u : E} (a b c : Ix) {g : R.X → ℂ}
    (h : ∀ᵐ x ∂R.μ, R.ψ u x = g x * curl (R.p x) (R.t x) a b c) : R.Created u := by
  apply created_iff.mpr
  filter_upwards [h] with x hx he
  rw [hx,he a b c,mul_zero]

end SpinGap.Diagonal.Resolution
