module

public import PC141Scalar

@[expose] public section

/-! Independent uses of the limit results. Proof paths are checked in verification/Replay.lean. -/

set_option autoImplicit false
noncomputable section
open Function Set Filter Topology
open TensorWightman.QFT
open ComponentData JointVacuum EuclideanStates
open PC141.Tensor

variable {S : Type} {rank : S → ℕ} {a : S} {ha : rank a = 2}
    {A : ℕ → Kernels rank} {D : Kernels rank} {δ : ℝ}

example (h : Approximants ha A δ) (w : WeakLimit A atTop D) :
    Charge ha D := (h.closed w).charge

example {d : ℕ → ℝ} (hδ : 0 < δ) (hd : Tendsto d atTop (𝓝 δ))
    (ha' : ∀ k, Certified ha (A k) (d k)) (w : WeakLimit A atTop D)
    {M : Model (Space rank)} (m : Represents D M) : Gap M δ :=
  ((InteriorCuts.of_thresholds hδ hd ha').limit w).gap m

example (h : InteriorCuts ha A δ) (hd : DiagonalThrough A 2)
    {hw : ∀ k, WightmanAxioms (A k)} {k : WightmanAxioms D}
    {V : Windows (Fields.Index rank)} (hg : GramConvergence hw k V 2)
    {M : Model (Space rank)} (m : Represents D M) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 :=
  (h.finite_gap hd hg m).mass

example (h : Approximants ha A δ) (hd : DiagonalBounds A)
    (V : Windows (Fields.Index rank))
    (he : ∀ s t : Sample V, s.1 ≤ 2 → t.1 ≤ 2 →
      ∃ z, Tendsto (fun k => ((h.axioms k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ B : Kernels rank, WightmanAxioms B ∧ Charge ha B ∧ WeakThrough A B 4 := by
  obtain ⟨B,g,w,_⟩ := h.fourth_completion hd V he
  exact ⟨B,g.axioms,g.charge,w⟩

example [Countable S] {b : ℝ} (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (hd : DiagonalBounds A) (h : WightmanAxioms D) (V : Windows (Fields.Index rank)) :
    GramConvergence (fun k => (hg k).axioms) h V 2 ↔ WeakThrough A D 4 :=
  gram_convergence_iff hd hb hg h V 2

example (hd : DiagonalBounds A) (hw : ∀ k, WightmanAxioms (A k))
    (h : WightmanAxioms D) (V : Windows (Fields.Index rank)) :
    GramConvergence hw h V 2 ↔ WeakThrough A D 4 :=
  gram_convergence_iff_of_bounds hd hw h V 2

example {I : Type} {L : Filter I} {F : I → Kernels rank} (cuts : InteriorCutsAt ha F L δ)
    (w : WeakLimitThrough F L D 4) (k : WightmanAxioms D) :
    Certified ha D δ := cuts.certify k w

example {M : Model (Space rank)} (m : Represents D M) {V : Windows (Fields.Index rank)}
    (h : FiniteCuts ha D V δ) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 :=
  (h.gap m).mass

example {P : Set (FiniteTests.Test rank)} (h : PC141.Tensor.Scalar.Trials ha δ P) :
    ∃ X : OperatorTheory.System rank, Certified ha X.kernels δ ∧ Gap X.model δ := by
  obtain ⟨X,hx,_,_,hg⟩ := h.reconstruct
  exact ⟨X,hx,hg⟩

#print axioms PC141.Tensor.Scalar.norm_value
#print axioms PC141.Tensor.Scalar.spin_value
#print axioms PC141.Tensor.Scalar.window_fits
#print axioms PC141.Tensor.Scalar.law_iff
#print axioms PC141.Tensor.Scalar.trials_iff
#print axioms PC141.Tensor.Scalar.Trials.reconstruct
#print axioms PC141.Tensor.Scalar.rational_criterion
#print axioms PC141.Tensor.Scalar.excited_iff
#print axioms PC141.Tensor.Scalar.Trials.transfer
#print axioms PC141.Tensor.Scalar.balanced
#print axioms PC141.Tensor.Scalar.analytic
#print axioms PC141.Tensor.certified_of_experiments
#print axioms PC141.Tensor.FiniteCuts.certify
#print axioms PC141.Tensor.finite_cuts_iff
#print axioms PC141.Tensor.FiniteCuts.gap
#print axioms PC141.Tensor.finite_obstruction
#print axioms PC141.Tensor.InteriorCutsAt.certify_analytic
#print axioms PC141.Tensor.InteriorCutsAt.analytic_gap
#print axioms PC141.Tensor.Certified.closed_through
#print axioms PC141.Tensor.Certified.closed
#print axioms PC141.Tensor.InteriorCutsAt.cluster_point
#print axioms PC141.Tensor.InteriorCutsAt.certify_entries
#print axioms PC141.Tensor.InteriorCutsAt.completion
#print axioms PC141.Tensor.InteriorCuts.fourth_completion
#print axioms PC141.Tensor.InteriorCuts.balanced_completion
#print axioms PC141.Tensor.InteriorCuts.finite_gap
#print axioms TensorWightman.QFT.ComponentData.gram_convergence_iff_of_bounds
#print axioms TensorWightman.QFT.ComponentData.weak_through_iff
#print axioms PC141.Tensor.LowOrders.fixed
#print axioms PC141.Tensor.Approximants.closed
#print axioms PC141.Tensor.Approximants.certified_nontrivial
#print axioms PC141.Tensor.Approximants.certified_euclidean
#print axioms PC141.Tensor.Approximants.fourth_completion
#print axioms PC141.Tensor.InteriorCuts.limit
#print axioms PC141.Tensor.InteriorCuts.nontrivial
#print axioms PC141.Tensor.InteriorCuts.reflected_gap
#print axioms TensorWightman.QFT.ComponentData.gram_convergence_iff
#print axioms TensorWightman.QFT.ComponentData.full_gram_convergence_iff
#print axioms TensorWightman.QFT.ComponentData.gram_completion
