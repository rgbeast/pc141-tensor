module

public import ClustUniform
public import ClustExchange
public import TensorWightman.Cluster

@[expose] public section

/-! Positive energy separates the two orderings away from zero.
The cutoff error is uniform in the translation. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}

export TensorWightman.QFT.Cluster (forward_pos)

lemma positive_tests :
    ∃ f : ℕ → Test, (∀ n p, ‖f n p‖ ≤ 1) ∧ ∀ p ∈ futureSet,
      Tendsto (fun n => f n p) atTop (𝓝 (mark ({0} : Set H4)ᶜ p)) ∧
      Tendsto (fun n => f n (-p)) atTop (𝓝 (mark ∅ p)) :=
  TensorWightman.QFT.Cluster.positive_tests

export TensorWightman.QFT.Cluster (on_cone nonzero)

theorem off_origin [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hm : μ futureSetᶜ = 0) (hn : ν futureSetᶜ = 0)
    (hv : Regular M v) (hb : Regular M b) (he : Exchange M u v a b l z) :
    Tendsto (fun i => pair M (h.cut nonzero) v (z i)) l (𝓝 0) :=
  TensorWightman.QFT.Cluster.off_origin h k hm hn hv hb he

end SpinGap.Pilot.Cluster
