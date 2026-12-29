module

public import WardPoint
import TensorWightman.RationalDetermination

@[expose] public section

/-! Joint continuity of the compact integrand against a moving
external word. This includes neighborhoods of coincident arguments
where the derivative of the cutoff vanishes identically. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Multi
open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet F r} {A : StressTensor F}
open Flux (Ix)
variable {χ : Four → ℝ} {q : Points n} {u : Fin n → Args r}

lemma term_zero (J : M.Contains A) (P : Config r) (c : Ix) {x : Four}
    (hx : x ∉ tsupport χ) : term J P χ c x = 0 := by
  rw [term,Flux.partialD,fderiv_of_notMem_tsupport ℝ hx,zero_apply,
    Complex.ofReal_zero,zero_mul]

lemma term_continuous (J : M.Contains A) (hw : F.Fixed) (hi : Injective q)
    (hc : FlatCut (pack u q) χ) (c : Ix) (z : Four) :
    ContinuousAt (fun p : Points n × Four => term J (pack u p.1) χ c p.2) (q,z) := by
  by_cases hz : z ∈ sites (pack u q)
  · obtain ⟨e,he,rfl⟩ := hz
    apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [continuousAt_snd.eventually (Flux.d_constant c (hc.flat e he))] with p hp
    rw [term,hp,Complex.ofReal_zero,zero_mul]
  have ht := (J.packed_analytic hw u 0 c q z (simple_pack.mpr hi) (away hz)).continuousAt
  exact ((Complex.continuous_ofReal.comp ((Flux.d_smooth c hc.smooth).continuous.comp
    continuous_snd)).continuousAt.mul ht)

lemma FlatCut.stable (hc : FlatCut (pack u q) χ) :
    ∀ᶠ y in 𝓝 q, FlatCut (pack u y) χ := by
  have ht : ∀ᶠ y in 𝓝 q, ∀ i, χ =ᶠ[𝓝 (y i)] fun _ => χ (q i) :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto q).eventually
      (hc.flat _ (mem_pack.mpr ⟨i,rfl⟩)).eventuallyEq_nhds
  filter_upwards [ht] with y hy
  apply FlatCut.of_values hc.smooth hc.compact
  intro z hz
  obtain ⟨j,rfl⟩ := mem_pack.mp hz
  exact ⟨_,hy j⟩

lemma stable_inj (hi : Injective q) : ∀ᶠ y in 𝓝 q, Injective y :=
  TensorWightman.QFT.ComponentData.eventually_injective hi

lemma flux_continuous (J : M.Contains A) (hw : F.Fixed) (hi : Injective q)
    (hc : FlatCut (pack u q) χ) :
    ContinuousAt (fun y => pointFlux J (pack u y) χ) q := by
  let S := {y : Points n | Injective y ∧ FlatCut (pack u y) χ}
  have hs : S ∈ 𝓝 q := (stable_inj hi).and hc.stable
  apply ContinuousOn.continuousAt _ hs
  apply continuousOn_finsetSum
  intro c _
  apply continuousOn_integral_of_compact_support (f := fun y z => term J (pack u y) χ c z)
    (show IsCompact (tsupport χ) from hc.compact)
  · intro p hp
    exact (term_continuous J hw hp.1.1 hp.1.2 c p.2).continuousWithinAt
  exact fun _ _ _ hx => term_zero J _ _ hx

lemma perturb_times (q : Points n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Injective (fun i => (stagger q t i).1) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      (stagger q t i).1 ≠ (stagger q t j).1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : (q i).1 = (q j).1
    · filter_upwards [self_mem_nhdsWithin] with t ht hij
      simp only [stagger,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst,ranks,he,
        smul_eq_mul,ne_eq,add_right_inj]
      intro h'
      exact hij (Fin.ext (Nat.cast_injective (add_right_cancel
        (mul_left_cancel₀ (show 0 < t from ht).ne' h'))))
    have hne : ∀ᶠ y : Points n in 𝓝 q, (y i).1 ≠ (y j).1 :=
      (isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
        (continuous_fst.comp (continuous_apply j))).mem_nhds he
    filter_upwards [(stagger_tendsto q).eventually hne] with t ht _
    exact ht
  filter_upwards [h] with t ht i j he
  exact by_contra fun hn => ht i j hn he

def tangent (q : Points n) (χ : Four → ℝ) : Points n := fun j => χ (q j) • unitTime

lemma tangent_fixed (hc : FlatCut (pack u q) χ) :
    ∀ᶠ y in 𝓝 q, tangent y χ = tangent q χ := by
  have hn : ∀ᶠ y in 𝓝 q, ∀ i, χ (y i) = χ (q i) :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto q).eventually
      (hc.flat _ (mem_pack.mpr ⟨i,rfl⟩))
  filter_upwards [hn] with y hy
  funext j
  rw [tangent,hy,tangent]

end SpinGap.Pilot.ChargeBoundary
