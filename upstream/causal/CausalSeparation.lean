module

public import CausalDistribution

@[expose] public section

/-! The cross-correlation test is supported in the compact set of
differences. This transfers distributional causality to separated smears. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Causal
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open Covariance (four)
variable {m s t r a b : ℝ} {d : Axis} {k : Space3} {z : ℂ} {x : H4}

open Wightman Cluster Reeh
variable {f g : SpaceTest}

def reverseTest : SpaceTest →L[ℂ] SpaceTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := H4)).toContinuousLinearEquiv

lemma reverse_apply (g : SpaceTest) (x : H4) : reverseTest g x = g (-x) := rfl

lemma reverse_response (g : SpaceTest) (p : H4) :
    response p (reverseTest g) = response (-p) g := by
  rw [response_apply,response_apply,← integral_neg_eq_self (fun x => reverseTest g x * wave x p)]
  simp only [reverse_apply,neg_neg,opposite_wave]

def difference (f g : SpaceTest) := convolution f (reverseTest g)

lemma diff_test (f g : SpaceTest) (z : H4) :
    difference f g z = ∫ x, f x * g (x-z) := by
  let δ : SpaceTest →L[ℂ] ℂ := SpinGap.pointEvaluation z
  change δ (convolution f (reverseTest g)) = _
  rw [convolution_apply]
  apply integral_congr_ae
  filter_upwards with x
  change f x * shiftTest x (reverseTest g) z = _
  rw [shift_value,reverse_apply,neg_sub]

lemma diff_support (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) :
    HasCompactSupport ⇑(difference f g) ∧ ∀ z ∈ tsupport (difference f g), square z < 0 := by
  let S := (fun a : H4 × H4 => a.1 - a.2) '' (tsupport f ×ˢ tsupport g)
  have hc : IsCompact S := (IsCompact.prod hf hg).image (continuous_fst.sub continuous_snd)
  have ht : tsupport (difference f g) ⊆ S := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    by_contra h
    apply hz
    rw [diff_test]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change f x * g (x-z) = 0
    by_cases hx : x ∈ tsupport f
    · have hy : x-z ∉ tsupport g :=
        fun hy => h ⟨(x,x-z),⟨hx,hy⟩,sub_sub_cancel _ _⟩
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) ht,fun z hz => ?_⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := ht hz
  exact hs _ hx _ hy

def contraction (m : ℝ) (f g : SpaceTest) :=
  ∫ k, negative m f k * scalar m g k ∂σ m

theorem crossing_symmetry (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) : contraction m f g = contraction m g f := by
  obtain ⟨hc,he⟩ := diff_support hf hg hs
  have h := pauli_jordan hm hc he
  simpa only [scalar,negative,difference,response_convolution,reverse_response,neg_neg,
    contraction,mul_comm (response (point m _) f)] using! h.symm

end SpinGap.Pilot.Causal
