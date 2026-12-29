module

public import ClustSample
public import TensorWightman.ClusterTests

@[expose] public section

/-! Open spectral exclusions are tested on diagonal coefficients of
sampled words. This precedes any positive-energy or simplicity condition. -/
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

export TensorWightman.QFT.Cluster (absent)

theorem Determines.diagonal (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (h : W.Covariant R) {S : Set H4} (hs : IsOpen S) :
    (∀ p, Sample G X p → SpectralZero (W.coefficient p p) S) ↔
    (∀ p, SpectralZero (W.coefficient p p) S) :=
  TensorWightman.QFT.Cluster.Determines.diagonal hx hg h hs

namespace WordSystem
variable (s : WordSystem M V)
include s

theorem sampled_iff (hx : Determines X) (hg : Submodule.span ℂ G = ⊤) :
    Simple M V ↔ ∀ p, Sample G X p →
      ⟪s.P (V.ket p),V.ket p⟫_ℂ = conj (W.W p) * W.W p :=
  TensorWightman.QFT.Cluster.WordSystem.sampled_iff s hx hg

end WordSystem

end SpinGap.Pilot.Cluster
