module

public import Universal
public import TensorWightman.Tubes
public import TensorWightman.ReehSchlieder
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

open scoped ContDiff

/-! Real-time cyclicity implies totality of positive Euclidean words.
Resolve the continuation one complex line at a time. We take ordinary
analyticity inside the ordered tube and the distributional boundary
values as input. No Euclidean totality is required. -/
open Set Filter Topology MeasureTheory Metric
open scoped InnerProductSpace
namespace SpinGap.Tube
open Profile Residual
noncomputable section

export TensorWightman.Tube (Points RawTest volumeN positive positive_open)

abbrev Times (n : ℕ) := Fin n → ℂ
abbrev Positions (n : ℕ) := Fin n → Space3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ}

def spatial (y : Points n) : Positions n := fun i => (y i).2
def euclidean (y : Points n) : Times n := fun i => ((y i).1 : ℂ)
def line (s : ℝ) (y : Points n) (z : ℂ) : Times n :=
  fun i => (s : ℂ) - z * ((y i).1 : ℂ)
def strip (s : ℝ) (y : Points n) := {z : ℂ | ∀ i, z.re * (y i).1 < s}

lemma strip_open (s : ℝ) (y : Points n) : IsOpen (strip s y) := by
  rw [strip,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (Complex.continuous_re.mul continuous_const)
    continuous_const

lemma strip_connected (s : ℝ) (y : Points n) : IsPreconnected (strip s y) := by
  apply Convex.isPreconnected
  intro z hz w hw a b ha hb he i
  rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h : a*(s-z.re*(y i).1)+b*(s-w.re*(y i).1) > 0 := by
    rcases ha.eq_or_lt with rfl|hp
    · simp only [zero_add] at he
      rw [he]
      simpa using! hw i
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr (hz i)))
        (mul_nonneg hb (sub_nonneg.mpr (hw i).le))
  linarith [congrArg (fun r => r*s) he]

export TensorWightman.Tube (Smear)

namespace Smear
export TensorWightman.Tube.Smear (mk f smooth compact inside nonneg mass integrable approximates_family)
end Smear

/-- A single ordered list of field components. The Hilbert-valued real
distribution is paired with a Schwartz test in the difference variables.
Its boundary value is weak, at one common imaginary time separation s. -/
structure Product (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) where
  field : RawTest n → E
  F : Times n → Positions n → E
  euclid : ContinuousOn (fun y => F (euclidean y) (spatial y)) (positive n)
  hol : ∀ (y : Points n) (s : ℝ), 0 < s → ∀ v : E,
    DifferentiableOn ℂ (fun z => ⟪v,F (line s y z) (spatial y)⟫_ℂ) (strip s y)
  boundary : ∀ (φ : RawTest n) (v : E),
    Tendsto (fun s => ∫ y, φ y * ⟪v,F (line s y Complex.I) (spatial y)⟫_ℂ ∂volumeN n)
      (𝓝[>] 0) (𝓝 ⟪v,field φ⟫_ℂ)

namespace Smear

lemma small {x : Points n} {U : Set (Points n)} (hx : x ∈ positive n) (h : U ∈ 𝓝 x) :
    ∃ φ : Smear n, tsupport φ.f ⊆ U := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem ((positive_open n).mem_nhds hx) h)
  let p : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hi : tsupport (p.normed (volumeN n)) ⊆ positive n ∩ U := by
    rw [p.tsupport_normed_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hr'
  exact ⟨⟨p.normed (volumeN n),p.contDiff_normed,p.hasCompactSupport_normed,
    hi.trans inter_subset_left,p.nonneg_normed,p.integral_normed⟩,hi.trans inter_subset_right⟩

theorem approximates {g : Points n → E} (hg : ContinuousOn g (positive n))
    {x : Points n} (hx : x ∈ positive n) :
    g x ∈ closure (range (fun φ : Smear n => ∫ y, φ.f y • g y ∂volumeN n)) :=
  approximates_family id hg hx (fun _ => small hx)

end Smear


namespace Product
variable (P : Product E n) {v : E}

def smeared (φ : Smear n) :=
  ∫ y, φ.f y • P.F (euclidean y) (spatial y) ∂volumeN n

theorem ordered_zero (h : ∀ φ, ⟪v,P.smeared φ⟫_ℂ = 0)
    {y : Points n} (hy : y ∈ positive n) : ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0 := by
  have hs : IsClosed {u : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (show range P.smeared ⊆ _ by rintro _ ⟨φ,rfl⟩; exact h φ)
    hs (Smear.approximates P.euclid hy)

omit [CompleteSpace E] in
lemma real_zero (h : ∀ y ∈ positive n, ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0)
    (s : ℝ) (y : Points n) {r : ℝ} (hr : (r:ℂ) ∈ strip s y) :
    ⟪v,P.F (line s y r) (spatial y)⟫_ℂ = 0 := by
  let x : Points n := fun i => (s-r*(y i).1,(y i).2)
  have hx : x ∈ positive n := fun i => sub_pos.mpr (hr i)
  have he : euclidean x = line s y r := by ext i; simp [x,euclidean,line]
  rw [← he]
  exact h x hx

omit [CompleteSpace E] in
/-- One complex variable suffices. The line starts in the Euclidean
section and reaches arbitrary real time differences at z = i. -/
theorem line_zero (h : ∀ y ∈ positive n, ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0)
    {s : ℝ} (hs : 0 < s) (y : Points n) :
    ⟪v,P.F (line s y Complex.I) (spatial y)⟫_ℂ = 0 := by
  let g := fun z => ⟪v,P.F (line s y z) (spatial y)⟫_ℂ
  have h0 : 0 ∈ strip s y := by intro i; simpa
  have hi : Complex.I ∈ strip s y := by intro i; simpa
  have hc : (0 : ℂ) ∈ closure ({z | g z = 0} \ {0}) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((strip_open s y).mem_nhds h0)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr hε)
    have he : ‖(b:ℂ)‖ = b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    have hm : (b:ℂ) ∈ strip s y := hr' (by
      rw [Metric.mem_ball,dist_zero_right,he]; exact (lt_min_iff.mp hb').1)
    refine ⟨(b:ℂ),⟨P.real_zero h s y hm,
      Complex.ofReal_ne_zero.mpr hb.ne'⟩,?_⟩
    rw [dist_zero_left,he]
    exact (lt_min_iff.mp hb').2
  have hg : AnalyticOnNhd ℂ g (strip s y) :=
    (P.hol y s hs v).analyticOnNhd (strip_open s y)
  exact hg.eqOn_of_preconnected_of_mem_closure (analyticOnNhd_const (v := 0))
    (strip_connected s y) h0 hc hi

omit [CompleteSpace E] in
theorem boundary_zero (h : ∀ y ∈ positive n, ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0)
    (φ : RawTest n) :
    ⟪v,P.field φ⟫_ℂ = 0 := by
  apply tendsto_nhds_unique (P.boundary φ v)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [P.line_zero h hp,mul_zero,integral_zero]

theorem field_zero (h : ∀ φ, ⟪v,P.smeared φ⟫_ℂ = 0) (φ : RawTest n) :
    ⟪v,P.field φ⟫_ℂ = 0 :=
  P.boundary_zero (fun _ hy => P.ordered_zero h hy) φ

end Product

/-- The ordered lists may have different lengths, including zero. The
only cyclicity is on the real spacetime boundary. -/
structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  I : Type
  length : I → ℕ
  fields : ∀ i, Product E (length i)
  cyclic : Dense (Submodule.span ℂ (range
    (fun j : Σ i, RawTest (length i) => (fields j.1).field j.2)) : Set E)

namespace Family
variable (P : Family E)

abbrev Index := Σ i, Smear (P.length i)
def word (j : P.Index) := (P.fields j.1).smeared j.2

/-- A criterion for either all positive smears or the selected patch samples.
Only the implication from the smears to the real boundary depends on the family. -/
lemma total_of_boundary {J : Type} (a : J → E)
    (hb : ∀ v : E, (∀ j, ⟪v,a j⟫_ℂ = 0) → ∀ i φ, ⟪v,(P.fields i).field φ⟫_ℂ = 0) :
    Dense (Submodule.span ℂ (range a) : Set E) := by
  apply TensorWightman.QFT.Reeh.total_of_inner
  intro v h
  apply TensorWightman.QFT.Last.Total.test P.cyclic v
  rintro ⟨i,φ⟩
  rw [← inner_conj_symm,hb v h i φ,map_zero]

theorem total : Dense (Submodule.span ℂ (range P.word) : Set E) :=
  P.total_of_boundary P.word fun v h i =>
    (P.fields i).field_zero (v := v) (fun ψ => h ⟨i,ψ⟩)

end Family

end
end SpinGap.Tube

#print axioms SpinGap.Tube.Smear.small
#print axioms SpinGap.Tube.Smear.integrable
#print axioms SpinGap.Tube.Smear.approximates
#print axioms SpinGap.Tube.Product.ordered_zero
#print axioms SpinGap.Tube.Product.line_zero
#print axioms SpinGap.Tube.Product.field_zero
#print axioms SpinGap.Tube.Family.total

namespace SpinGap.Tube
open TopologicalSpace
noncomputable section

export TensorWightman.Tube (Patch Samples)

namespace Patch
export TensorWightman.Tube.Patch (mk U isOpen inside nonempty)
end Patch
namespace Samples
export TensorWightman.Tube.Samples (mk test inside fine)
end Samples

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Patch.samples (B : Patch n) : Nonempty (Samples B) := by
  obtain ⟨D,hd,hne,hbase⟩ := exists_countable_basis (Points n)
  let C := {V ∈ D | V ⊆ B.U}
  have hC : C.Countable := hd.mono (fun _ h => h.1)
  have hm : C.Nonempty := by
    obtain ⟨y,hy⟩ := B.nonempty
    obtain ⟨V,hV,_,hs⟩ := hbase.mem_nhds_iff.mp (B.isOpen.mem_nhds hy)
    exact ⟨V,hV,hs⟩
  let := hC.to_subtype
  let := hm.to_subtype
  obtain ⟨W,hW⟩ := exists_surjective_nat C
  have hh (i : ℕ) : ∃ φ : Smear n, tsupport φ.f ⊆ (W i).val := by
    have hv : (W i).val.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro he
      exact hne (he ▸ (W i).property.1))
    obtain ⟨y,hy⟩ := hv
    exact Smear.small (B.inside ((W i).property.2 hy))
      ((hbase.isOpen (W i).property.1).mem_nhds hy)
  choose f hf using hh
  refine ⟨f,fun i => (hf i).trans (W i).property.2,?_⟩
  intro y hy V hV
  obtain ⟨U,hu,_,hs⟩ := hbase.mem_nhds_iff.mp (inter_mem (B.isOpen.mem_nhds hy) hV)
  obtain ⟨i,hi⟩ := hW ⟨U,hu,hs.trans inter_subset_left⟩
  refine ⟨i,(hf i).trans ?_⟩
  rw [hi]
  exact hs.trans inter_subset_right

lemma positive_connected (n : ℕ) : IsPreconnected (positive n) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb he i
  change 0 < a * (x i).1 + b * (y i).1
  rcases ha.eq_or_lt with rfl|hp
  · rw [zero_add] at he
    rw [he,zero_mul,one_mul,zero_add]
    exact hy _
  exact add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg hb (hy i).le)

/-- Real analyticity on the Euclidean section is only used for
localization to an arbitrarily small open set of configurations. -/
def Product.SectionAnalytic (P : Product E n) := ∀ v : E,
  AnalyticOnNhd ℝ (fun x => ⟪v,P.F (euclidean x) (spatial x)⟫_ℂ) (positive n)

theorem Product.samples_zero (P : Product E n) (ha : P.SectionAnalytic) {B : Patch n}
    (S : Samples B) {v : E} (h : ∀ j, ⟪v,P.smeared (S.test j)⟫_ℂ = 0) (φ : RawTest n) :
    ⟪v,P.field φ⟫_ℂ = 0 := by
  have hs : IsClosed {u : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hu : ∀ x ∈ B.U, ⟪v,P.F (euclidean x) (spatial x)⟫_ℂ = 0 := by
    intro x hx
    have he := Smear.approximates_family S.test P.euclid (B.inside hx) (S.fine x hx)
    exact closure_minimal (show range (fun i => P.smeared (S.test i)) ⊆ _ by
      rintro _ ⟨i,rfl⟩; exact h i) hs he
  obtain ⟨x,hx⟩ := B.nonempty
  apply P.boundary_zero _ φ
  exact (ha v).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
    (positive_connected n) (B.inside hx) (Filter.eventually_of_mem (B.isOpen.mem_nhds hx) hu)

namespace Family

variable (P : Family E) {U : ∀ i, Patch (P.length i)} (S : ∀ i, Samples (U i))

def sample (j : P.I × ℕ) := (P.fields j.1).smeared ((S j.1).test j.2)

/-- A countable family in each patch is total. The patch and test
functions can be chosen before knowing the Hamiltonian spectrum. -/
theorem sample_total (ha : ∀ i, (P.fields i).SectionAnalytic) :
    Dense (Submodule.span ℂ (range (P.sample S)) : Set E) :=
  P.total_of_boundary (P.sample S) fun v h i =>
    (P.fields i).samples_zero (ha i) (S i) (v := v) (fun k => h (i,k))

end Family
end
end SpinGap.Tube

#print axioms SpinGap.Tube.Smear.approximates_family
#print axioms SpinGap.Tube.Patch.samples
#print axioms SpinGap.Tube.Product.samples_zero
#print axioms SpinGap.Tube.Family.sample_total
