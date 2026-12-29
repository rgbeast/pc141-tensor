module

public import PC141Experiments

@[expose] public section

/-!
# Completion from sparse interior cuts

All approximants satisfy the tensor Wightman axioms, but for each
interior cut only an unbounded set of indices must meet the stress
and spin tests. The indices can depend on the cut. The limiting
reflection data are not assumed to come from any prescribed theory.
-/

noncomputable section

open Function Filter Topology
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData

namespace PC141.Tensor.InteriorCuts
open Fields (Index)
open EuclideanStates

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {ht : r t = 2}
    {δ : ℝ} {A : ℕ → Kernels r}
    (cuts : InteriorCuts ht A δ) (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (V : Windows (Index r))

include cuts hd

/-- Convergence of a single vacuum row at all orders determines a unique
full hierarchy including the endpoint stress law and probe threshold. -/
theorem vacuum_completion
    (he : ∀ s : Sample V, ∃ z, Tendsto
      (fun k => ((ha k).sampled V).gram (emptySample V) s) atTop (𝓝 z)) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ Certified ht D δ := by
  obtain ⟨D,w,hu⟩ := (vacuum_rows_iff ha hd V).mp he
  exact ⟨D,⟨w,cuts.limit w⟩,fun B h => hu B h.1⟩

/-- Degree-two reflection data give a full certified completion. Every
admissible completion agrees through order four and inherits the same cut.
No uniform positive gap on the original sequence is assumed. -/
theorem degree_two_completion
    (he : ∀ s t : Sample V, s.1 ≤ 2 → t.1 ≤ 2 →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, ∃ g : Certified ht D δ, GramConvergence ha g.axioms V 2 ∧
      ∀ B : Kernels r, ∀ k : WightmanAxioms B, GramConvergence ha k V 2 →
        SameThrough D B 4 ∧ Certified ht B δ := by
  obtain ⟨D,g,w,hu⟩ := cuts.fourth_completion hd ha V he
  refine ⟨D,g,(finite_gram_iff (hd.through 2) ha g.axioms V).mpr w,?_⟩
  intro B k hb
  exact hu B k ((finite_gram_iff (hd.through 2) ha k V).mp hb)

/-- One degree pair for each of the five orders is sufficient. -/
theorem sparse_completion
    (he : ∀ s t : Sample V, Balanced 4 s.1 t.1 →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, Certified ht D δ ∧ WeakThrough A D 4 ∧
      ∀ B : Kernels r, WightmanAxioms B → WeakThrough A B 4 →
        SameThrough D B 4 ∧ Certified ht B δ :=
  cuts.balanced_completion hd ha V he

omit hd in
/-- For a prescribed theory, all the estimates stop at order four. -/
theorem prescribed_gap (hf : DiagonalThrough A 2) {D : Kernels r}
    (h : WightmanAxioms D) (hg : GramConvergence ha h V 2)
    {M : Model (Space r)} (m : Represents D M) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 :=
  (cuts.finite_gap hf hg m).mass

omit cuts hd

/-- Different finite experiments may use different theories. -/
theorem finite_observation_gap {D : Kernels r} {M : Model (Space r)} (m : Represents D M)
    (h : FiniteCuts ht D V δ) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 :=
  (h.gap m).mass

/-- A target can also be specified entirely by functions on the tubes. -/
theorem analytic_target {S : ℕ → AnalyticData.Family r} {F : AnalyticData.Family r}
    (h : InteriorCuts ht A δ)
    (hw : ∀ k, AnalyticData.RepresentsThrough (S k) (A k) 4)
    (hr : AnalyticData.ShortRays S 4) (hf : AnalyticData.Axioms F V)
    (he : AnalyticData.SampleLimit S atTop F V (Balanced 4)) :
    ∃ X : OperatorTheory.System r, AnalyticData.Represents F X.kernels ∧
      X.domain = X.borchers ∧ Gap X.model δ := by
  obtain ⟨X,hx,hd',hg,_⟩ := InteriorCutsAt.analytic_gap h hw hr hf he
  exact ⟨X,hx,hd',hg⟩

end PC141.Tensor.InteriorCuts

#print axioms PC141.Tensor.InteriorCuts.vacuum_completion
#print axioms PC141.Tensor.InteriorCuts.degree_two_completion
#print axioms PC141.Tensor.InteriorCuts.sparse_completion
#print axioms PC141.Tensor.InteriorCuts.prescribed_gap
#print axioms PC141.Tensor.InteriorCuts.finite_observation_gap
#print axioms PC141.Tensor.InteriorCuts.analytic_target
