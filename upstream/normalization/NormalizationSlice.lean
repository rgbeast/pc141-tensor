module

public import NormalizationChart

@[expose] public section

/-! The majorant is integrable in the first shell momentum and
independent of the second. It controls every width of the plateau. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
variable {C : ℝ} {F : Space3 → ℂ} {B : Pair → ℂ} {L : Pair → H4}

variable (c : Chart L)

def envelope (m : ℝ) (q : Window) := Shell.unitWeight / (2*m) * mass q

lemma mass_nonneg (q : Window) : 0 ≤ mass q := integral_nonneg fun _ => norm_nonneg _

lemma envelope_nonneg (hm : 0 < m) (q : Window) : 0 ≤ envelope m q :=
  mul_nonneg (div_nonneg Shell.unit_pos.le (mul_pos two_pos hm).le) (mass_nonneg q)

lemma slice_le (hm : 0 < m) (q : Window) (L : Pair → H4) (k p : Space3)
    (he : ‖B (k,p)‖ ≤ C) : ‖slice m q L B k p‖ ≤ envelope m q * C := by
  rw [slice,norm_mul,norm_mul,envelope,mul_right_comm _ (mass q)]
  exact mul_le_mul (mul_le_mul (weight_le hm _) he (norm_nonneg _)
      (div_nonneg Shell.unit_pos.le (mul_pos two_pos hm).le)) (time_bound q _)
    (norm_nonneg _) (mul_nonneg (div_nonneg Shell.unit_pos.le (mul_pos two_pos hm).le)
      ((norm_nonneg _).trans he))

lemma Chart.slice_cont (m : ℝ) (q : Window) (hB : Continuous B) :
    Continuous (fun z : Pair => slice m q L B z.1 (c.solve z.1 z.2)) := by
  have hc : Continuous (fun z : Pair => (z.1,c.solve z.1 z.2)) := continuous_fst.prodMk c.regular
  have ht : Continuous (fun z : Pair => L (z.1,c.solve z.1 z.2) 3) := by
    have h := c.cont.comp hc
    exact (show Continuous (fun y : H4 => y 3) by fun_prop).comp h
  exact (((Complex.continuous_ofReal.comp (Shell.weight_cont m)).comp c.regular).mul
    (hB.comp hc)).mul ((time_cont q).comp ht)

include c in
lemma Chart.average_cont (m : ℝ) (q : Window) (n : ℕ) (hB : Rapid B) :
    Continuous (average m (expand q n) L B) := by
  have h := hB.times (response_growth c.cont (expand q n).test)
  exact (integrate (rapid_swap h) (σ m)).cont

lemma Chart.average_limit (hm : 0 < m) (hq : q.b 0 = 1) (hB : Rapid B) (k : Space3) :
    Tendsto (fun n => average m (expand q n) L B k) atTop
      (𝓝 (constant * slice m q L B k (c.solve k 0))) := by
  simp only [c.average_eq hm]
  obtain ⟨C,_,h⟩ := hB.bound 0
  simp only [pow_zero,one_mul] at h
  have hc := (c.slice_cont m q hB.cont).comp ((continuous_const (y := k)).prodMk continuous_id)
  exact sample_limit hq hc fun z => slice_le hm q L k _ (h _)

include c in
lemma Chart.average_majorant (hm : 0 < m) (q : Window) (hB : Rapid B) :
    ∃ M : Space3 → ℝ, Integrable M (σ m) ∧
      ∀ n k, ‖average m (expand q n) L B k‖ ≤ M k := by
  obtain ⟨D,hD,h⟩ := Fock.majorant hB (σ m) 0
  simp only [pow_zero,one_mul] at h
  refine ⟨fun k => total q * (envelope m q * D k),
    (hD.const_mul _).const_mul _,fun n k => ?_⟩
  rw [c.average_eq hm]
  exact sample_bound q n fun z => slice_le hm q L k _ (h _ _)

end SpinGap.Pilot.Normalization
