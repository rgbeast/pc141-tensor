module

public import ClustInput
public import ChargePin
public import TensorWightman.ClusterTests

@[expose] public section

/-! A fixed countable set of real test functions determines all
tempered functionals. Each member is a compact bump of unit mass. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
open Residual ChargeBoundary

abbrev Determines (X : Set SpaceTest) :=
  TensorWightman.QFT.Cluster.Determines X

export TensorWightman.QFT.Cluster (convolution)

lemma convolution_apply (D : SpaceTest →L[ℂ] ℂ) (f g : SpaceTest) :
    D (convolution f g) = ∫ x, f x * D (shiftTest x g) :=
  TensorWightman.QFT.Cluster.convolution_apply D f g

lemma convolution_swap (f g : SpaceTest) : convolution f g = convolution g f :=
  TensorWightman.QFT.Cluster.convolution_swap f g

theorem smooth_limit_test (D : SpaceTest →L[ℂ] ℂ) (f : SpaceTest) :
    Tendsto (fun k => D (convolution (center k) f)) atTop (𝓝 (D f)) :=
  TensorWightman.QFT.Cluster.smooth_limit_test D f

export TensorWightman.QFT.Cluster (samples)

theorem samples_countable (N : ℕ) : (samples N).Countable :=
  TensorWightman.QFT.Cluster.samples_countable N

theorem samples_determine (N : ℕ) : Determines (samples N) :=
  TensorWightman.QFT.Cluster.samples_determine N

theorem samples_shape {N : ℕ} {f : SpaceTest} (hf : f ∈ samples N) :
    HasCompactSupport ⇑f ∧ (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧ (∫ x, f x) = 1 :=
  TensorWightman.QFT.Cluster.samples_shape hf

end SpinGap.Pilot.Cluster
