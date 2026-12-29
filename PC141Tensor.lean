module

public import PC141Operators
public import TensorWightman.GramDetermination
public import TensorWightman.CountableMatrices

@[expose] public section

/-!
# Endpoints from joint tensor distributions

`from_distributions` constructs the model. `same_gap` transfers the
component data from exact rational Euclidean samples of an independently
presented, admissible theory. Both retain the stress and dynamical inputs.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.JointVacuum TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (component)

namespace PC141.Tensor

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D B : Kernels r} {ht : r t = 2} {δ : ℝ}

structure Gap (M : Model (Space r)) (δ : ℝ) : Prop where
  mass : M.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0
  energy : M.data.J.projection {p | p 3 ∈ Ioo 0 (δ/2)} = 0
  coercive : ∀ u y, (u,y) ∈ M.data.hamiltonian.graph → ⟪M.data.o.Ω,u⟫_ℂ = 0 →
    δ/2 * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re
  spectrum : ∀ z ∈ physicalSpectrum M, z.im = 0 ∧ δ/2 ≤ z.re

theorem in_model {M : Model (Space r)} (hm : Represents D M) (q : Equations ht D)
    (hc : Charge ht D) (hd : 0 < δ) (hs : Threshold ht D δ) : Gap M δ :=
  ⟨(all_models q hc hd hs hm).1,(all_models q hc hd hs hm).2,
    hamiltonian_gap q hc hd hs hm,(operator_gap hm q hc hd hs).1⟩

theorem from_distributions (h : WightmanAxioms D) (q : Equations ht D)
    (hc : Charge ht D) (hd : 0 < δ) (hs : Threshold ht D δ) :
    ∃ M : Model (Space r), Represents D M ∧
      (∀ {n : ℕ} (i : Fin n → Fields.Index r), M.distribution (component ∘ i) = D i) ∧
      Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) ∧
      Gap M δ ∧ ∀ N : Model (Space r), Represents D N →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U := by
  obtain ⟨M,hm,hjoint,hcont,hu⟩ := ComponentData.reconstruction h
  exact ⟨M,hm,hjoint,hcont,in_model hm q hc hd hs,hu⟩

theorem same_gap (h : WightmanAxioms D) (k : WightmanAxioms B) (he : h.SameSamples k)
    (q : Equations ht D) (hc : Charge ht D) (hd : 0 < δ) (hs : Threshold ht D δ)
    {M : Model (Space r)} (hm : Represents B M) : Gap M δ := by
  have hh := (h.samples_iff k).mp he
  subst B
  exact in_model hm q hc hd hs

theorem local_gap (h : WightmanAxioms D) (k : WightmanAxioms B) (he : SameLocal D B)
    (q : Equations ht D) (hc : Charge ht D) (hd : 0 < δ) (hs : Threshold ht D δ)
    {M : Model (Space r)} (hm : Represents B M) : Gap M δ :=
  same_gap h k ((h.local_iff_euclidean k).mp he) q hc hd hs hm

open EuclideanStates

theorem gram_gap (h : WightmanAxioms D) (k : WightmanAxioms B) (V : Windows (Fields.Index r))
    (he : (h.sampled V).gram = (k.sampled V).gram)
    (q : Equations ht D) (hc : Charge ht D) (hd : 0 < δ) (hs : Threshold ht D δ)
    {M : Model (Space r)} (hm : Represents B M) : Gap M δ :=
  local_gap h k ((h.local_gram k V).mpr he) q hc hd hs hm

/-- The spin-two threshold gives a bound at every positive step and also
on the unshifted local Gram matrix, via rational finite differences. -/
theorem reflected_bound (h : WightmanAxioms D) (q : Equations ht D)
    (hc : Charge ht D) (hd : 0 < δ) (hs : Threshold ht D δ)
    (V : Windows (Fields.Index r)) :
    (∀ s : ℝ, 0 < s → Bound h.evaluate (configuration (V := V)) s (δ/2)) ∧
    GramBound (h.sampled V).gram (δ/2) ∧
    (∀ a, checkEnergy (h.sampled V).gram (δ/2) a) := by
  have he := (in_model h.represents q hc hd hs).energy
  exact ⟨fun _ hp => (h.sampled_gap_iff V hp _).mp he,
    (h.local_gram_iff V _).mp he,(h.countable_gap_iff V h.represents _).mp he⟩

/-- Exact endpoints, expressed without a supplied Hilbert space. -/
theorem gram_edge (h : WightmanAxioms D) (q : Equations ht D)
    (hc : Charge ht D) (he : Excited D) :
    ∃ m Δ : ℝ, (∀ V : Windows (Fields.Index r), ∀ b : ℝ,
      GramBound (h.sampled V).gram b ↔ b ≤ m) ∧
      IsLeast (probeMass ht D) Δ ∧ (∀ b : ℝ, 0 < b → (Threshold ht D b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  obtain ⟨m,Δ,hm,hΔ,htest,hrest⟩ := edges q hc he h.represents
  refine ⟨m,Δ,fun V b => ?_,hΔ,htest,hrest⟩
  rw [← h.local_gram_iff V,h.reconstruct.data.energy_gap_iff]
  change b ∈ bounds h.reconstruct ↔ b ∈ Iic m
  rw [hm]

end PC141.Tensor
