module

public import ReconGap

@[expose] public section

/-! The two exact edges under the charge law and one nonzero
connected variance, with no positivity assumption on either edge. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
    {R : Labels L} {Tag : Type} {r : Tag → ℕ}
open Flux (Ix)
open Null (U entry)
open Fields (Index basis realBoost)

open Wightman.FieldsOn Diagonal
variable {G : Set L} {D : ℝ}

namespace Cyclic
variable [CompleteSpace E] (h : Conditions W R) (C : Components W R r) (A : TensorData W R)

include C in
theorem inequality_two (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (he : W.Excited) {H : E →ₗ.[ℂ] E} (hh : Generates (V.data h) H) :
    ∃ m Δ : ℝ, energyTests (fun l => W.coefficient l l) = Iic m ∧
      IsLeast (Complex.re '' reducedSpectrum H V.vacuum) m ∧
      reducedSpectrum H V.vacuum = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) ∧ (V.stress h A).probe ≠ 0 ∧
      Tendsto (fun s => -Real.log ((V.stress h A).tensor.signal s) / s) atTop (𝓝 Δ) := by
  obtain ⟨u,hu,hn⟩ := V.excited.mp he
  have g := inequality_two_scalar (t := V.tests h) (Z := V.stress h A) (V.components h C) hg
    (V.charge h A hq) hh hu hn
  have hs : (fun l x => ⟪V.ket l,(V.motion h.covariant).shift x (V.ket l)⟫_ℂ)
      = fun l => W.coefficient l l := funext (fun l => V.coefficient h.covariant l l)
  erw [hs,V.vacuum_words,V.translations] at g
  exact g

include A in
theorem generator : ∃! H : E →ₗ.[ℂ] E, Generates (V.data h) H :=
  (V.stress h A).tensor.generator

end Cyclic

namespace Functionals
variable (h : Conditions W R) (C : Components W R r) (A : TensorData W R)

include h C in
/-- Theorem 1 as an implication between tests on scalar distributions.
The two words can have different lengths and different labels. -/
theorem theorem_one (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (l j : Words L) :
    SpectralZero (W.coefficient l j) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient l j) {p | p 3 ∈ Ioo 0 (D/2)} :=
  W.space.vectors.word_gap h C A hg hq hD ht l j

include h C in
/-- Formula (2) on vacuum functions, with both endpoints identified by
the full sets of empty test intervals. -/
theorem inequality_two (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : W.Excited) :
    ∃ m Δ : ℝ, energyTests (fun l => W.coefficient l l) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  obtain ⟨H,hh,_⟩ := W.space.vectors.generator h A
  obtain ⟨m,Δ,h₁,_,_,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ :=
    W.space.vectors.inequality_two h C A hg hq he hh
  exact ⟨m,Δ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Functionals

end SpinGap.Pilot.Reconstruction
