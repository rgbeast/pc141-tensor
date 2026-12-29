module

public import LawFourier
public import PilotGram
public import TensorWightman.Bochner

@[expose] public section

/-! Each scalar coefficient gives a concrete cyclic isometry. It may
land in a proper closed subspace of the original Hilbert space. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

export TensorWightman.QFT.Last (MomentumL2)

variable [IsFiniteMeasure μ]

export TensorWightman.QFT.Last (wave_mem modeL mode_ae mode_inner modes_gram)

theorem modes_total (μ : Measure H4) [IsFiniteMeasure μ] : Gram.Total (modeL μ) :=
  TensorWightman.QFT.Last.modes_total μ

lemma gram_embed {X Y I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    {a : I → X} {b : I → Y}
    (h : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) (ha : Gram.Total a) :
    ∃ W : X →ₗᵢ[ℂ] Y, ∀ i, W (a i) = b i :=
  TensorWightman.QFT.Last.gram_embed h ha

lemma Law.apply_zero (h : Law M u μ) : h.W (modeL μ 0) = u := by
  rw [h.apply_mode,M.shift_zero]

end SpinGap.Pilot.Last
