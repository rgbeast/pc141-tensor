module

public import FockRapid

@[expose] public section

/-! Continuous linear responses to spacetime tests. Fatou gives
closed sublevel sets for families of absolutely integrable responses. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Corr (SpaceTest)
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p q : SpaceTest → ℂ} {F : SpaceTest → X → ℂ}

structure Slot (p : SpaceTest → ℂ) : Prop where
  add : ∀ f g, p (f + g) = p f + p g
  scale : ∀ c : ℂ, ∀ f, p (c • f) = c * p f
  cont : Continuous p

def Slot.map (h : Slot p) : SpaceTest →L[ℂ] ℂ :=
  ⟨⟨⟨p,h.add⟩,h.scale⟩,h.cont⟩

lemma Slot.of_map (D : SpaceTest →L[ℂ] ℂ) : Slot (fun f => D f) :=
  ⟨map_add D,_root_.map_smul D,D.continuous⟩

lemma Slot.zero : Slot (fun _ => 0) := ⟨by simp,by simp,continuous_const⟩

lemma Slot.plus (hp : Slot p) (hq : Slot q) : Slot (fun f => p f + q f) :=
  Slot.of_map (hp.map + hq.map)

lemma Slot.left (hp : Slot p) (c : ℂ) : Slot (fun f => c * p f) :=
  Slot.of_map (c • hp.map)

lemma Slot.right (hp : Slot p) (c : ℂ) : Slot (fun f => p f * c) := by
  simpa only [mul_comm c] using! hp.left c

lemma Slot.sum {I : Type} {p : I → SpaceTest → ℂ} (s : Finset I) (h : ∀ i, Slot (p i)) :
    Slot (fun f => ∑ i ∈ s, p i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! Slot.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a).plus ih

variable (h : ∀ x, Slot (fun f => F f x)) (hi : ∀ f, Integrable (F f) μ)
include h hi

lemma closed_norm (k : ℕ) :
    IsClosed {f | (∫ x, ‖F f x‖ ∂μ) ≤ (k:ℝ)} := by
  have he (f : SpaceTest) : (∫ x, ‖F f x‖ ∂μ) ≤ (k:ℝ) ↔
      (∫⁻ x, ENNReal.ofReal ‖F f x‖ ∂μ) ≤ ENNReal.ofReal k := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi f).norm
      (ae_of_all _ fun _ => norm_nonneg _),ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simp_rw [he]
  apply IsSeqClosed.isClosed
  intro u f hu ht
  let G (n : ℕ) (x : X) := ENNReal.ofReal ‖F (u n) x‖
  have hm (n : ℕ) : AEMeasurable (G n) μ := (hi (u n)).norm.aemeasurable.ennreal_ofReal
  have hl (x) : ENNReal.ofReal ‖F f x‖ = liminf (fun n => G n x) atTop :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (((h x).cont.tendsto _).comp ht).norm).liminf_eq.symm
  change (∫⁻ x, ENNReal.ofReal ‖F f x‖ ∂μ) ≤ ENNReal.ofReal k
  simp_rw [hl]
  exact (lintegral_liminf_le' hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hu).frequently)

end SpinGap.Pilot.Fock
