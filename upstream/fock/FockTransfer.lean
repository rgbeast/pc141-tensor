module

public import FockExchange

@[expose] public section

/-! Restriction of a Schwartz pulse to the difference of two positive
shell momenta. The external test and incoming state control all variables. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

open Wightman
open Reeh (response)
open Corr (SpaceTest)

def transfer (m : ℝ) (p : FreeScalar.Pair) := point m p.1 - point m p.2
lemma transfer_cont (m : ℝ) : Continuous (transfer m) :=
  ((point_cont _).comp continuous_fst).sub ((point_cont _).comp continuous_snd)

lemma transfer_spatial (m : ℝ) (k l : Space3) : (mom (transfer m (k,l))).2 = -(k-l) := rfl

lemma transfer_bound (m : ℝ) (k l : Space3) :
    ‖k‖ ≤ ‖mom (transfer m (k,l))‖ + ‖l‖ := by
  have h := norm_snd_le (mom (transfer m (k,l)))
  rw [transfer_spatial,norm_neg] at h
  calc
    ‖k‖ = ‖k-l+l‖ := by rw [sub_add_cancel]
    _ ≤ ‖k-l‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h le_rfl

theorem pulse_mixed (m : ℝ) (f : SpaceTest) :
    Mixed (fun p => response (transfer m p) f) := by
  obtain ⟨a,rfl⟩ := TensorWightman.QFT.Wightman.System.onto f
  have he : (fun p => response (transfer m p) (TensorWightman.QFT.Wightman.System.smear a)) =
      fun p => a (mom (transfer m p)) := funext (fun p => response_smear _ _)
  rw [he]
  intro X _ g hg
  let F : Space3 × (Space3 × X) → Four × (Space3 × X) :=
    fun z => (mom (transfer m (z.2.1,z.1)),(z.1,z.2.2))
  have hc : Continuous F :=
    (mom.continuous.comp ((transfer_cont m).comp (continuous_snd.fst.prodMk continuous_fst))).prodMk
      (continuous_fst.prodMk continuous_snd.snd)
  refine ((Rapid.of_schwartz a).tensor hg).pull (p := F) hc zero_le_two ?_
  intro z
  have h₁ : ‖z.1‖ ≤ ‖F z‖ := (norm_fst_le (F z).2).trans (norm_snd_le (F z))
  have h₂ : ‖z.2.2‖ ≤ ‖F z‖ := (norm_snd_le (F z).2).trans (norm_snd_le (F z))
  have h₃ : ‖z.2.1‖ ≤ ‖F z‖ + ‖F z‖ :=
    (transfer_bound m z.2.1 z.1).trans (add_le_add (norm_fst_le (F z)) h₁)
  have h₄ : ‖z‖ ≤ 2 * ‖F z‖ := by
    rw [Prod.norm_def,Prod.norm_def z.2]
    rw [two_mul]
    have h₀ := norm_nonneg (F z)
    exact max_le (h₁.trans (le_add_of_nonneg_right h₀))
      (max_le h₃ (h₂.trans (le_add_of_nonneg_right h₀)))
  unfold Shell.size
  rw [mul_add]
  exact add_le_add (by norm_num) h₄

theorem Mixed.times (h : Mixed K) (hg : Growth L) :
    Mixed (fun p => K p * L p) := by
  intro X _ g hf
  let F : Space3 × (Space3 × X) → FreeScalar.Pair := fun z => (z.2.1,z.1)
  have hc : Continuous F := continuous_snd.fst.prodMk continuous_fst
  have he (z : Space3 × (Space3 × X)) : ‖F z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact max_le ((norm_fst_le z.2).trans (norm_snd_le z)) (norm_fst_le z)
  have ha := (h X g hf).times (hg.comp hc he)
  simpa only [F,mul_right_comm _ (L _) (g _)] using! ha

end SpinGap.Pilot.Fock
