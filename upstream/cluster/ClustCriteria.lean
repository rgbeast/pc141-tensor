module

public import ClustDiagonal
public import TensorWightman.ClusterTests

@[expose] public section

/-! A sampled word may use either of two tests for simplicity,
independently of the other words. Spectral exclusions use the same words. -/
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

export TensorWightman.QFT.Cluster (Test Checks)

theorem Determines.checks (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (h : W.Covariant R) (hl : W.Local) : Checks W G X ↔ Conditions W R :=
  TensorWightman.QFT.Cluster.Determines.checks hx hg h hl

theorem sampled_conditions (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    Conditions W R ↔ W.Covariant R ∧ W.Local ∧ Checks W G (samples N) :=
  TensorWightman.QFT.Cluster.sampled_conditions hg N

open Wightman.FieldsOn
def sampledEnergy (W : Functionals L) (G : Set L) (X : Set SpaceTest) :=
  {b | ∀ p, Sample G X p → SpectralZero (W.coefficient p p) (energyWindow b)}

theorem Determines.energy (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (h : W.Covariant R) : sampledEnergy W G X = energyTests (fun p => W.coefficient p p) := by
  ext b
  exact hx.diagonal hg h (energyWindow_open b)

end SpinGap.Pilot.Cluster
