module

public import ClustBumps
public import TensorWightman.ClusterTests

@[expose] public section

/-! A determining family of tests and spanning field labels suffice,
even when the correlations are only separately continuous. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

variable {X : Set SpaceTest}

export TensorWightman.QFT.Cluster (Sample sample_append Slots)

theorem Determines.words (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    {c : Words L → ℂ} (hc : Slots c) (h : ∀ p, Sample G X p → c p = 0)
    (r : Words L) : c r = 0 :=
  TensorWightman.QFT.Cluster.Determines.words hx hg hc h r

variable (V)

export TensorWightman.QFT.Cluster (vectorSlot vector_slots)

omit [CompleteSpace E] in
theorem Determines.annihilates (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (P : E →L[ℂ] E) (h : ∀ p, Sample G X p → P (V.ket p) = 0) : P = 0 :=
  TensorWightman.QFT.Cluster.Determines.annihilates V hx hg P h

end SpinGap.Pilot.Cluster
