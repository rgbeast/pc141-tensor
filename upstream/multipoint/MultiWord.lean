module

public import MultiWard

@[expose] public section

/-! The exact and sparse versions of the compact law on a single ordered word. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)


variable (φ : Smear n) (u : Fin n → Args r) (κ : ℂ)

/-- Only the identification of the temporal Fourier reading remains
in the two-reading part of the argument. The prescribed profile is
the derivative of the same full Schwinger insertion in both readings. -/
def Temporal : Prop := ∀ j, Vacuum.FourierData A.input.R d.o (J.wordMiddle φ u j)

def Normalized : Prop :=
  ∀ᶠ s in atTop, J.FluxAt (domainMeasure φ) (gapWord φ u) (density φ) s κ
    (response d (W.average (M.label ∘ u) φ) s)

def Sparse : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, ∃ B : ℂ,
    J.FluxAt (domainMeasure φ) (gapWord φ u) (density φ) s κ B ∧
    Real.exp (-(s*ε)) * ‖response d (W.average (M.label ∘ u) φ) s‖ ≤ ‖B‖

variable {J φ u κ}

lemma Normalized.sparse (h : J.Normalized φ u κ) : J.Sparse φ u κ := by
  intro ε hε
  apply Eventually.frequently
  filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with s hs h0
  exact ⟨_,hs,mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h0 hε.le)))⟩

lemma word_continuous (J : M.Contains A) (hw : W.Fixed) (φ : Smear n)
    (u : Fin n → Args r) {s : ℝ} (hs : 2 ≤ s) (j : Fin 3) :
    Continuous (J.wordMiddle φ u j s) :=
  J.continuous_middle (domainMeasure φ) hw (word_moves φ u) (density_cont φ)
    (word_upper φ u) (word_enclosed φ u).choose_spec.2 hs j

def wordWard (hw : W.Fixed) {s : ℝ} (hs : 2 ≤ s) {B : ℂ}
    (h : J.FluxAt (domainMeasure φ) (gapWord φ u) (density φ) s κ B) :
    Flux.ClassicalWard A.input.R (fun j => J.wordMiddle φ u j s) κ B :=
  J.classicalWard (domainMeasure φ) hw (word_moves φ u) (density_cont φ)
    (word_upper φ u) (word_enclosed φ u).choose_spec.2 hs h

/-- The local (sparse) form of Theorem 1a. No spatial approximation
records or separate continuity hypotheses are supplied. -/
def Sparse.word (h : J.Sparse φ u κ) (hw : W.Fixed) (ht : J.Temporal φ u) :
    Word A.input.R d.o κ (W.average (M.label ∘ u) φ) where
  v := J.wordMiddle φ u
  spatial := J.wordSpatial hw φ u
  fourier := ht
  regular := (eventually_ge_atTop (2 : ℝ)).mono fun _ hs => J.word_continuous hw φ u hs
  response := by
    intro ε hε
    apply ((h ε hε).and_eventually (eventually_ge_atTop (2:ℝ))).mono
    rintro s ⟨⟨B,hB,hb⟩,hs⟩
    exact ⟨_,B,A.original_response _ hs,⟨wordWard hw hs hB⟩,hb⟩

def Normalized.word (h : J.Normalized φ u κ) (hw : W.Fixed) (ht : J.Temporal φ u) :
    Word A.input.R d.o κ (W.average (M.label ∘ u) φ) :=
  h.sparse.word hw ht

/-- A weak real-time jump on the actual compact reading is sufficient
for the sign convention κ = -1. -/
def Jump (J : M.Contains A) (φ : Smear n) (u : Fin n → Args r) : Prop :=
  ∀ᶠ s in atTop, ∃ w : Flux.WardCut (locus (pairs (gapWord φ u) s)),
    Nonempty (Charge.Slice (response d (W.average (M.label ∘ u) φ) s)
      (J.flux (domainMeasure φ) (gapWord φ u) (density φ) s (-1) w))

theorem Jump.normalized (h : J.Jump φ u) : J.Normalized φ u (-1) := by
  filter_upwards [h] with s hs
  obtain ⟨w,⟨hw⟩⟩ := hs
  exact ⟨w,hw.identity.symm⟩

end SpinGap.Pilot.Wightman.Multiplet.Contains
