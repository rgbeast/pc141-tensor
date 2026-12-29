module

public import PilotVector
public import PilotDirectional
public import KallenLehmann
public import TensorWightman.Translation
import TensorWightman.SpectralLimits

@[expose] public section

/-! Construct the stress amplitudes from smeared vacuum vectors.
Everything through conservation is derived with the PVM. The null
cone relation is isolated as a statement about projected vectors
on the original Hilbert space. -/

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.Source
open Profile Flux Polarization Diagonal
open Modulation (Test product)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

abbrev Stress (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Ix → Ix → Test →L[ℂ] E

export TensorWightman.QFT.Source (component times times_apply)

def light := {p : Four | mass2 (KL.lower p) = 0}
lemma light_meas : MeasurableSet light :=
  measurableSet_eq_fun KL.invariant_continuous.measurable measurable_const

structure Laws (A : Action E) (D : Stress E) : Prop where
  translates : ∀ a b, Intertwines A (D a b)
  symmetric : ∀ a b, D a b = D b a
  conserved : ∀ b f, (∑ a, (sign a:ℂ) • D a b (times a f)) = 0

/-- A separate, physically nontrivial target. On the null spectrum the
component p₀² T_ab coincides with p_a p_b T₀₀, also at the vertex. -/
def NullRelation (P : PVM E) (D : Stress E) := ∀ a b,
  P.P light (D a b (times 0 (times 0 heat))) = P.P light (D 0 0 (times a (times b heat)))

variable (F : P.Family) (D : Stress E)

def amp (x : F.X) : Polarization.Tensor := fun a b => F.amplitude (D a b) x
def lower (x : F.X) : Momentum := KL.lower (F.momentum x)

lemma lower_m2 (x : F.X) : mass2 (lower F x) = mink (F.momentum x) (F.momentum x) := by
  rw [mass2_eq]
  simp [lower,KL.lower,mink,Pairing.dot]
  ring

lemma psi_add (u v : E) :
    ∀ᵐ x ∂F.measure, F.ψ (u+v) x = F.ψ u x + F.ψ v x := by
  unfold TensorWightman.QFT.PVM.Family.ψ
  rw [map_add]
  exact Lp.coeFn_add (F.U u) (F.U v)

lemma psi_smul (c : ℂ) (u : E) :
    ∀ᵐ x ∂F.measure, F.ψ (c • u) x = c * F.ψ u x :=
  F.psi_smul c u

lemma psi_sum {ι : Type} (s : Finset ι) (g : ι → E) :
    ∀ᵐ x ∂F.measure, F.ψ (∑ a ∈ s, g a) x = ∑ a ∈ s, F.ψ (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! F.psi_zero
  | @insert a s ha ih =>
    filter_upwards [psi_add F (g a) (∑ i ∈ s, g i),ih] with x h₁ h₂
    rw [Finset.sum_insert ha,Finset.sum_insert ha,h₁,h₂]

lemma heat_ne (hp : P.Positive) : ∀ᵐ x ∂F.measure, heat (F.momentum x) ≠ 0 := by
  filter_upwards [F.supported closed_cone.measurableSet hp] with x hx
  rw [heat_value hx]
  exact_mod_cast (Real.exp_pos _).ne'

variable {D}
theorem conserved (h : A.Represents P.μ) (hp : P.Positive) (hd : Laws A D) :
    ∀ᵐ x ∂F.measure, ∀ b, trans (lower F x) (amp F D x) b = 0 := by
  apply eventually_all.mpr
  intro b
  let v := fun a => D a b (times a heat)
  have hw : ∀ᵐ x ∂F.measure, ∀ a, F.ψ (v a) x =
      heat (F.momentum x) * ↑(lower F x a) * amp F D x a b :=
    eventually_all.mpr fun a => F.value h hp (hd.translates a b) (times a heat)
  have hs : ∀ᵐ x ∂F.measure, ∀ a,
      F.ψ ((sign a : ℂ) • v a) x = ↑(sign a) * F.ψ (v a) x :=
    eventually_all.mpr (fun _ => psi_smul F _ _)
  filter_upwards [psi_sum F Finset.univ (fun a => (sign a : ℂ) • v a),hw,hs,
    F.psi_zero,heat_ne F hp] with x he hw' hs' hz hn
  have he' : (∑ a, (sign a : ℂ) • v a) = 0 := hd.conserved b heat
  rw [he',hz] at he
  apply mul_left_cancel₀ hn
  rw [mul_zero,he,Polarization.trans,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hs',hw']
  ring

theorem null_eq (h : A.Represents P.μ) (hp : P.Positive) (hd : Laws A D)
    (hn : NullRelation P D) :
    ∀ᵐ x ∂F.measure, ∀ a b, mass2 (lower F x) = 0 →
      ↑(lower F x 0)^2 * amp F D x a b =
        amp F D x 0 0 * ↑(lower F x a) * ↑(lower F x b) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  let f := times 0 (times 0 heat)
  let g := times a (times b heat)
  have he : P.P light (D a b f) = P.P light (D 0 0 g) := hn a b
  filter_upwards [F.projection light_meas (D a b f), F.projection light_meas (D 0 0 g),
    F.value h hp (hd.translates a b) f,F.value h hp (hd.translates 0 0) g,
    heat_ne F hp] with x h₁ h₂ h₃ h₄ hx
  intro h₀
  have hi : x ∈ F.momentum ⁻¹' light := h₀
  rw [he,h₂,indicator_of_mem hi,indicator_of_mem hi,h₃,h₄] at h₁
  simp only [f,g,times_apply] at h₁
  apply mul_left_cancel₀ hx
  unfold lower amp
  linear_combination -h₁

lemma lower_zero (hp : P.Positive) :
    ∀ᵐ x ∂F.measure, lower F x ≠ 0 → (↑(lower F x 0) : ℂ) ≠ 0 := by
  filter_upwards [F.supported closed_cone.measurableSet hp] with x hx
  intro h he
  have he' : (F.momentum x).1 = 0 := Complex.ofReal_eq_zero.mp he
  apply h
  rw [lower,cone_tip hx.2 he']
  funext i
  fin_cases i <;> simp [KL.lower]

lemma null_gram {p : Momentum} {t : Polarization.Tensor} (hz : (↑(p 0):ℂ) ≠ 0)
    (he : ∀ a b, ↑(p 0)^2 * t a b = t 0 0 * ↑(p a) * ↑(p b)) : NullGram p t := by
  refine ⟨1,0,0,0,(fun _ => t 0 0 / ↑(p 0)^2),0,0,0,0,0,?_,?_⟩
  · intro a b
    simp only [Pi.zero_apply,zero_mul,zero_div,add_zero]
    field_simp
    linear_combination he a b
  · intro r s
    simp

theorem physical (h : A.Represents P.μ) (hp : P.Positive) (hd : Laws A D)
    (hn : NullRelation P D) : ∀ᵐ x ∂F.measure, Physical (lower F x) (amp F D x) := by
  filter_upwards [F.supported closed_cone.measurableSet hp,conserved F h hp hd,
    null_eq F h hp hd hn,lower_zero F hp] with x hx hc he hz
  refine ⟨hx.1,?_,?_,hc,fun hm hz' => null_gram (hz hz') (fun a b => he a b hm)⟩
  · rw [lower_m2]
    exact hx.2
  · intro a b
    rw [amp,amp,hd.symmetric a b]

variable (h : A.Represents P.μ) (hp : P.Positive) (hd : Laws A D) (hn : NullRelation P D)

/-- All the fields of the published Resolution, including the same
stress tensor and the original translation spectral laws. -/
def resolution : Resolution E where
  X := F.X
  μ := F.measure
  p := lower F
  t := amp F D
  momentum_meas := fun i => (measurable_pi_apply i).comp
    (KL.lower_continuous.measurable.comp F.measurable)
  tensor_meas := fun i j => F.amplitude_meas (D i j)
  physical := physical F h hp hd hn
  ψ := F.ψ
  square := F.square
  norm := F.norm
  pair := F.pair
  sub := F.sub
  scale := F.scale
  point := by
    intro a b
    refine ⟨D a b heat,?_⟩
    filter_upwards [F.value h hp (hd.translates a b) heat,
        F.supported closed_cone.measurableSet hp] with x hx hx'
    rw [hx,heat_value hx',Complex.real_smul]
    rfl
  mult := F.mult
  eval := F.eval

lemma momentum (x : F.X) :
    (resolution F h hp hd hn).momentum x = F.momentum x := by
  change ((F.momentum x).1, - (KL.lower (F.momentum x) 1), -(KL.lower (F.momentum x) 2),
    -(KL.lower (F.momentum x) 3)) = _
  simp [KL.lower]

theorem diagonal : Diagonalizes A (resolution F h hp hd hn) := by
  intro q u
  change ∀ᵐ x ∂F.measure, F.ψ (A.T q u) x =
    character q ((resolution F h hp hd hn).momentum x) * F.ψ u x
  simp only [momentum]
  exact F.translate h q u

theorem original (v : E) : joint (resolution F h hp hd hn) v = P.μ v :=
  identifies A _ P h (diagonal F h hp hd hn) v

theorem boost_law : (resolution F h hp hd hn).LawCovariance :=
  lawCovariance A _ (represents_of_diagonal A _ (diagonal F h hp hd hn))

/-- The cyclic family is constructed internally. No hypothesis about
the covariance of projections or the diagonalization occurs. -/
theorem realize (h : A.Represents P.μ) (hp : P.Positive) (hd : Laws A D)
    (hn : NullRelation P D) :
    ∃ R : Resolution E, Diagonalizes A R ∧ (∀ v, joint R v = P.μ v) ∧ R.LawCovariance ∧
      ∀ a b f, ∀ᵐ x ∂R.μ, R.ψ (D a b f) x = f (R.momentum x) * R.t x a b := by
  obtain ⟨G⟩ := P.cyclic
  refine ⟨resolution G h hp hd hn,diagonal G h hp hd hn,original G h hp hd hn,
    boost_law G h hp hd hn,fun a b f => ?_⟩
  change ∀ᵐ x ∂G.measure, G.ψ (D a b f) x =
    f ((resolution G h hp hd hn).momentum x) * G.amplitude (D a b) x
  simp only [momentum]
  exact G.value h hp (hd.translates a b) f

end SpinGap.Pilot.Source
