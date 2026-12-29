module

public import PilotStressVector

@[expose] public section

/-! A threshold test on the original Hilbert space using only a finite
list of vectors obtained by applying polynomial Schwartz tests to the
stress tensor. There is no assumed Källén–Lehmann disintegration. -/

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.Source
open Profile Flux Polarization Diagonal
open Modulation (Test product)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

def m2 (f : Test) := ∑ a : Ix, (sign a:ℂ) • times a (times a f)
def pairTest (a b : Ix) (f : Test) :=
  times a (times b f) - (metric a b : ℂ) • m2 f

lemma m2_apply (f : Test) (p : Four) : m2 f p = f p * ↑(mass2 (KL.lower p)) := by
  simp only [m2,Fin.sum_univ_four,add_apply,smul_apply,
    smul_eq_mul,times_apply,mass2,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma pair_apply (a b : Ix) (f : Test) (p : Four) :
    pairTest a b f p = f p * (↑(KL.lower p a) * ↑(KL.lower p b) -
      ↑(mass2 (KL.lower p)) * ↑(metric a b)) := by
  rw [pairTest,sub_apply,times_apply,times_apply,smul_apply,
    smul_eq_mul,m2_apply]
  ring

def probe (D : Stress E) (a b : Ix) (f : Test) : E :=
  (3:ℂ) • D a b (m2 f) + ∑ i, (sign i:ℂ) • D i i (pairTest a b f)

def region (B : Set ℝ) := {p : Four | 0 < mass2 (KL.lower p) ∧ KL.mass p ∈ B}

lemma region_meas {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (region B) :=
  (measurableSet_lt measurable_const KL.invariant_continuous.measurable).inter
    (KL.mass_continuous.measurable hB)

/-- No excitation detected by any of the polynomial TT components
over a Borel set of positive masses. -/
def Absent (P : PVM E) (D : Stress E) (B : Set ℝ) : Prop :=
  ∀ a b, P.P (region B) (probe D a b heat) = 0

variable (F : P.Family) {D : Stress E} (h : A.Represents P.μ)
    (hp : P.Positive) (hd : Laws A D)

include h hp hd in
theorem probe_value (a b : Ix) (f : Test) :
    ∀ᵐ x ∂F.measure, F.ψ (probe D a b f) x = f (F.momentum x) *
      TT (lower F x) (amp F D x) a b := by
  let w := fun i => D i i (pairTest a b f)
  have hs : ∀ᵐ x ∂F.measure, ∀ i, F.ψ ((sign i:ℂ) • w i) x =
      ↑(sign i) * F.ψ (w i) x := eventually_all.mpr fun _ => psi_smul F _ _
  have hw : ∀ᵐ x ∂F.measure, ∀ i, F.ψ (w i) x =
      pairTest a b f (F.momentum x) * amp F D x i i :=
    eventually_all.mpr fun i => F.value h hp (hd.translates i i) (pairTest a b f)
  let u := D a b (m2 f)
  let v := fun i => (sign i:ℂ) • w i
  filter_upwards [hs,hw,psi_add F ((3:ℂ) • u) (∑ i, v i),psi_smul F 3 u,
    psi_sum F Finset.univ v,F.value h hp (hd.translates a b) (m2 f)] with x hs' hw' he h₁ h₂ h₃
  change F.ψ ((3:ℂ) • u + ∑ i, v i) x = _
  change F.ψ u x = m2 f (F.momentum x) * amp F D x a b at h₃
  rw [he,h₁,h₂,h₃,m2_apply,TT,scalar,Polarization.trace,mul_add,Finset.sum_mul,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rw [lower]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change F.ψ ((sign i:ℂ) • w i) x = _
    rw [hs',hw',pair_apply,lower]
    ring

include h hp hd in
theorem projected {B : Set ℝ} (hB : MeasurableSet B) (a b : Ix) :
    P.P (region B) (probe D a b heat) = 0 ↔
    ∀ᵐ x ∂F.measure, F.momentum x ∈ region B →
      TT (lower F x) (amp F D x) a b = 0 := by
  let u := probe D a b heat
  have hh := F.projection (region_meas hB) u
  have hv := probe_value F h hp hd a b heat
  constructor
  · intro hz
    change P.P (region B) u = 0 at hz
    rw [hz] at hh
    filter_upwards [hh,hv,F.psi_zero,heat_ne F hp] with x h₁ h₂ h₃ hn
    intro hx
    rw [h₃,indicator_of_mem (show x ∈ F.momentum ⁻¹' region B from hx)] at h₁
    change 0 = F.ψ (probe D a b heat) x at h₁
    rw [h₂] at h₁
    exact (mul_eq_zero.mp h₁.symm).resolve_left hn
  · intro he
    apply F.inject
    filter_upwards [hh,hv,F.psi_zero,he] with x h₁ h₂ hz hx
    change F.ψ (P.P (region B) u) x = _
    rw [h₁,hz]
    by_cases hs : x ∈ F.momentum ⁻¹' region B
    · rw [indicator_of_mem hs]
      exact h₂.trans (by rw [hx hs,mul_zero])
    · rw [indicator_of_notMem hs]

include h hp hd in
theorem spin_test (hn : NullRelation P D) {B : Set ℝ} (hB : MeasurableSet B) :
    (resolution F h hp hd hn).σ₂ B = 0 ↔ Absent P D B := by
  rw [Resolution.spin_null _ hB]
  change (∀ᵐ x ∂F.measure, SpinTwo (lower F x) (amp F D x) →
    KL.mass (F.momentum x) ∉ B) ↔ _
  simp only [Absent,projected F h hp hd hB,← eventually_all]
  apply eventually_congr
  filter_upwards with x
  constructor
  · intro he a b hx
    by_contra hn'
    exact he ⟨hx.1,fun ht => hn' (congrFun (congrFun ht a) b)⟩ hx.2
  · rintro he ⟨h₁,h₂⟩ hm
    exact h₂ (funext fun a => funext fun b => he a b ⟨h₁,hm⟩)

end SpinGap.Pilot.Source
