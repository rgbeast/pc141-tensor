module

public import ClustFilter
public import TensorWightman.Cluster

@[expose] public section

/-! Uniform approximation of a mixed coefficient after spectral
projection. The pointwise cutoff limit is required almost everywhere
for the scalar law on the first vector only. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}

export TensorWightman.QFT.Cluster (mark norm_mark error_tends filter_error)

lemma uniform [IsFiniteMeasure μ] (h : Law M u μ) (v : E)
    {g : ℕ → H4 → ℂ} {S : Set H4} (hs : MeasurableSet S)
    (hc : ∀ n, Continuous (g n)) (hb : ∀ n p, ‖g n p‖ ≤ 1)
    (ht : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop (𝓝 (mark S p))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, dist (filtered h v (g n) z) (pair M (h.cut hs) v z) < ε :=
  TensorWightman.QFT.Cluster.uniform h v hs hc hb ht hε

end SpinGap.Pilot.Cluster
