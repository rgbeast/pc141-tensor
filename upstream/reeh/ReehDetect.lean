module

public import ReehWaveTest
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! A positive spectral multiplier detects the zero vector, also
when the support of the spectral measure is unbounded. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {p : Words L} {f g : SpaceTest} {U : Set H4} {u v : E}
    {μ : Measure H4}
variable [IsFiniteMeasure μ]

omit [CompleteSpace E] in
lemma integrate_response (h : Law M v μ) (f : SpaceTest) :
    (∫ p, response p f ∂μ) = (∫ x, f x * ⟪v,M.shift x v⟫_ℂ) :=
  TensorWightman.QFT.Reeh.integrate_response h f

omit [CompleteSpace E] in
theorem WaveTest.detect (hf : WaveTest U f) (h : Law M v μ)
    (hz : (∫ x, f x * ⟪v,M.shift x v⟫_ℂ) = 0) : v = 0 :=
  TensorWightman.QFT.Reeh.WaveTest.detect hf h hz

end SpinGap.Pilot.Reeh
