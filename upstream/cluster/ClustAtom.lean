module

public import ClustFocus
public import TensorWightman.Cluster

@[expose] public section

/-! Only the fixed subspace survives exchange at large separations.
When the invariant vacuum is simple this gives factorization. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}

export TensorWightman.QFT.Cluster (origin)

section Cut
variable [IsFiniteMeasure μ] (h : Law M u μ)

export TensorWightman.QFT.Cluster (split at_zero fixed cut_fixed)

lemma vacuum_cut (o : Vacuum.State E) (ho : ∀ x, M.shift x o.Ω = o.Ω)
    (hu : ∀ v, (∀ x, M.shift x v = v) → ∃ c : ℂ, c • o.Ω = v) :
    h.cut origin = o.P u :=
  TensorWightman.QFT.Cluster.vacuum_cut h o ho hu

end Cut

theorem fixed_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hm : μ futureSetᶜ = 0) (hn : ν futureSetᶜ = 0)
    (hv : Regular M v) (hb : Regular M b) (he : Exchange M u v a b l z) :
    Tendsto (fun i => pair M u v (z i)) l (𝓝 ⟪h.cut origin,v⟫_ℂ) :=
  TensorWightman.QFT.Cluster.fixed_limit h k hm hn hv hb he

theorem simple_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hm : μ futureSetᶜ = 0) (hn : ν futureSetᶜ = 0)
    (hv : Regular M v) (hb : Regular M b) (he : Exchange M u v a b l z)
    (o : Vacuum.State E) (ho : ∀ x, M.shift x o.Ω = o.Ω)
    (hu : ∀ w, (∀ x, M.shift x w = w) → ∃ c : ℂ, c • o.Ω = w) :
    Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 (⟪u,o.Ω⟫_ℂ * ⟪o.Ω,v⟫_ℂ)) := by
  have ht := fixed_limit h k hm hn hv hb he
  rw [vacuum_cut h o ho hu,o.project,inner_smul_left,inner_conj_symm] at ht
  exact ht

end SpinGap.Pilot.Cluster
