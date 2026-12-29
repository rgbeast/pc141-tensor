module

public import PC141Limits

@[expose] public section

/-! Independent consumer of the component-to-gap and sharp-edge statements. -/

set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped InnerProductSpace
open TensorWightman.QFT TensorWightman.QFT.ComponentData
open TensorWightman.QFT.JointVacuum
open PC141.Tensor

variable {S : Type} {rank : S → ℕ} {a : S} {ha : rank a = 2}
    {D : Kernels rank} {δ : ℝ}

example (h : WightmanAxioms D) (e : Equations ha D) (c : Charge ha D)
    (p : 0 < δ) (s : Threshold ha D δ) :
    ∃ M : Model (Space rank), Represents D M ∧
      M.data.J.projection {q | q ≠ 0 ∧ Last.square q < (δ/2)^2} = 0 := by
  obtain ⟨M,hm,_,_,hg,_⟩ := from_distributions h e c p s
  exact ⟨M,hm,hg.mass⟩

example {M : Model (Space rank)} (hm : Represents D M)
    (e : Equations ha D) (c : Charge ha D) (p : 0 < δ) (s : Threshold ha D δ)
    (u y : M.Space) (hg : (u,y) ∈ M.data.hamiltonian.graph) (hu : ⟪M.data.o.Ω,u⟫_ℂ = 0) :
    δ/2 * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re := (in_model hm e c p s).coercive u y hg hu

example {M : Model (Space rank)} (hm : Represents D M)
    (e : Equations ha D) (c : Charge ha D) (hne : Excited D) :
    ∃ m Δ : ℝ, physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeMass ha D) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m := by
  obtain ⟨m,Δ,_,h1,h2,_,_,h3,h4,_⟩ := exact_spectrum hm e c hne
  exact ⟨m,Δ,h1,h2,h3,h4⟩

example (h : WightmanAxioms D) (e : Equations ha D) (c : Charge ha D) (p : 0 < δ)
    (s : Threshold ha D δ) (V : EuclideanStates.Windows (Fields.Index rank)) :
    EuclideanStates.GramBound (h.sampled V).gram (δ/2) :=
  (reflected_bound h e c p s V).2.1

example {B : Kernels rank} (h : WightmanAxioms D) (k : WightmanAxioms B)
    (V : EuclideanStates.Windows (Fields.Index rank)) (he : h.GramThrough k V 2)
    (q : LowOrders ha D) (hd : 0 < δ) (hs : Threshold ha D δ)
    {M : Model (Space rank)} (hb : Represents B M) : Gap M δ :=
  degree_two_gap h k V he q hd hs hb

example {B : Kernels rank} {M N : Model (Space rank)}
    (h : Represents D M) (k : Represents B N)
    (V : EuclideanStates.Windows (Fields.Index rank)) (he : h.axioms.GramThrough k.axioms V 2)
    (q : LowOrders ha D) (b : ℝ) (lb : b ∈ bounds M) : b/2 ∈ bounds N :=
  (degree_two_compare h k V he q).1 b lb

open Filter

example {A : ℕ → Kernels rank} (h : Approximants ha A δ) (w : WeakLimit A atTop D)
    {M : Model (Space rank)} (m : Represents D M) : δ/2 ∈ bounds M :=
  ((h.weak w).2 M m).2

example {A : ℕ → Kernels rank} (h : Approximants ha A δ) (w : WeakLimit A atTop D) :
    Equations ha D ∧ Threshold ha D δ :=
  h.stress w

#print axioms PC141.Tensor.Approximants.nontrivial
#print axioms PC141.Tensor.Approximants.of_euclidean
#print axioms PC141.Tensor.Approximants.normalized
#print axioms PC141.Tensor.threshold_closed
#print axioms PC141.Tensor.low_orders_iff
#print axioms PC141.Tensor.degree_two_fields
#print axioms PC141.Tensor.degree_two_compare
#print axioms PC141.Tensor.compare_edges
#print axioms PC141.Tensor.reflected_bound
#print axioms PC141.Tensor.gram_edge
#print axioms PC141.Tensor.from_distributions
#print axioms PC141.Tensor.same_gap
#print axioms PC141.Tensor.exact_spectrum
#print axioms PC141.Tensor.positive_iff
#print axioms PC141.Tensor.operator_gap
