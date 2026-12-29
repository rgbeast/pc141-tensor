module

public import MultiEquation

@[expose] public section

/-! State the translation hypothesis using only the Schwinger functions of the given fields. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Fields (Index)
variable (A : StressTensor W) (κ : ℂ)

def Tests.full (r : Tag → ℕ) : Tests r where
  patch {n} _ := TensorWightman.QFT.Wightman.System.allOrdered n
  samples {n} _ := Classical.choice (Patch.samples (TensorWightman.QFT.Wightman.System.allOrdered n))

/-- Sufficient restriction of (1) to normalized nonnegative compact
tests and nonempty lists of field components. -/
def Ward : Prop :=
  ∀ {m : ℕ} (i : Fin (m+1) → Index r) (φ : Smear (m+1)) (s : ℝ), 2 < s →
    (M.contains A).equation φ (polarizations i) κ s

/-- One cutoff, eventually in the separation of each sampled word. -/
def SampleWard (B : Tests r) : Prop :=
  ∀ {m : ℕ} (i : Fin (m+1) → Index r) (k : ℕ), ∀ᶠ s in atTop,
    ∃ w : Contains.WordCut ((B.samples i).test k) (polarizations i) s,
      -deriv ((M.adjoin A).correlation ((B.samples i).test k) (polarizations i)) s =
        (M.contains A).wordFlux ((B.samples i).test k) (polarizations i) κ s w

/-- Equation (1a) on one fine test sequence per list. -/
def SparseWard (B : Tests r) : Prop :=
  ∀ {m : ℕ} (i : Fin (m+1) → Index r) (k : ℕ),
    (M.contains A).sparseEquation ((B.samples i).test k) (polarizations i) κ

theorem timeLaw (hs : Submodule.span ℂ (range M.C) = ⊤) (B : Tests r) :
    M.TimeLaw A B :=
  fun _ _ => (M.contains A).temporal (M.generators hs).fixed _ _

variable {M A κ} {B : Tests r}

lemma Ward.sample (h : M.Ward A κ) (B : Tests r) : M.SampleWard A κ B := by
  intro m i k
  filter_upwards [eventually_gt_atTop (2:ℝ)] with s hs
  exact ⟨Contains.cutoff _ _ hs.le,h i _ s hs _⟩

theorem sample_iff (hw : W.Fixed) : M.SampleWard A κ B ↔ M.TranslationLaw A κ B := by
  constructor
  · intro h n i k
    apply ((M.contains A).equation_iff _ _ _ hw).mp
    cases n with
    | zero => exact Eventually.of_forall ((M.contains A).empty_equation κ hw _ _)
    | succ m =>
      filter_upwards [h i k,eventually_ge_atTop (0:ℝ)] with s h₁ hs
      obtain ⟨w,hw'⟩ := h₁
      intro w'
      exact hw'.trans ((M.contains A).unique_flux _ _ κ hw hs w w')
  · intro h m i k
    filter_upwards [((M.contains A).equation_iff _ _ _ hw).mpr (h i k),
      eventually_ge_atTop (2:ℝ)] with s he hs
    exact ⟨Contains.cutoff _ _ hs,he _⟩

theorem sparse_iff (hw : W.Fixed) : M.SparseWard A κ B ↔ M.SparseLaw A κ B := by
  constructor
  · intro h n i k
    cases n with
    | zero =>
      apply Contains.Normalized.sparse
      apply ((M.contains A).equation_iff _ _ _ hw).mp
      exact Eventually.of_forall ((M.contains A).empty_equation κ hw _ _)
    | succ m => exact ((M.contains A).sparse_iff _ _ _ hw).mp (h i k)
  · intro h m i k
    exact ((M.contains A).sparse_iff _ _ _ hw).mpr (h i k)

lemma SampleWard.sparse (h : M.SampleWard A κ B) (hw : W.Fixed) : M.SparseWard A κ B :=
  (sparse_iff hw).mpr (TranslationLaw.sparse ((sample_iff hw).mp h))

lemma Ward.sparse (h : M.Ward A κ) (hw : W.Fixed) : M.SparseWard A κ (Tests.full r) :=
  SampleWard.sparse (h.sample _) hw

/-- The theory is constructed, including the family, both orderings,
the original generator and the charge derivative. -/
def SparseWard.theory (h : M.SparseWard A κ B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0) : Theory A.input.R :=
  SparseLaw.theory ((sparse_iff (M.generators hs).fixed).mp h) (M.timeLaw A hs B) hs hk

def Ward.theory (h : M.Ward A κ)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0) : Theory A.input.R :=
  SparseWard.theory (h.sparse (M.generators hs).fixed) hs hk

end SpinGap.Pilot.Wightman.Multiplet
