module

public import PC141Finite
public import TensorWightman.MassBand
public import TensorWightman.LocalExcitation

@[expose] public section

/-!
# Comparing physical edges from truncated reflection data

For nontrivial theories the two physical edges lie in the same interval
between half the common spin-two edge and that edge. The comparison
of positive lower bounds also covers the vacuum-only case. Values of
higher correlations and an identification of Hilbert spaces are absent
from the comparison hypotheses.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.JointVacuum TensorWightman.QFT.ComponentData

namespace PC141.Tensor
open EuclideanStates

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D B : Kernels r} {ht : r t = 2}
    {M N : Model (Space r)}

theorem excited_transfer (hd : WightmanAxioms D) (hb : WightmanAxioms B)
    (he : SameThrough D B 4) : Excited D ↔ Excited B :=
  he.excitation (by decide) hd hb

theorem compare_edges (hm : Represents D M) (hn : Represents B N)
    (he : SameThrough D B 4) (q : LowOrders ht D) (hx : Excited D) :
    ∃ m m' Δ : ℝ, bounds M = Iic m ∧ bounds N = Iic m' ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
      physicalSpectrum N = {z | z.im = 0 ∧ m' ≤ z.re} ∧
      IsLeast (probeMass ht D) Δ ∧ IsLeast (probeMass ht B) Δ ∧
      0 ≤ m ∧ 0 ≤ m' ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ m' ≤ Δ ∧ Δ ≤ 2*m' ∧
      m/2 ≤ m' ∧ m'/2 ≤ m ∧ (0 < m ↔ 0 < m') := by
  obtain ⟨qd,cd⟩ := (low_orders_iff hm.axioms).mp q
  obtain ⟨qb,cb⟩ := (low_orders_iff hn.axioms).mp (q.transfer he)
  obtain ⟨m,Δ,hm₁,hm₂,hΔ,_,hm₀,hlo,hhi,hpos⟩ := exact_spectrum hm qd cd hx
  obtain ⟨n,δ,hn₁,hn₂,hδ,_,hn₀,hlo',hhi',hpos'⟩ := exact_spectrum hn qb cb
    ((excited_transfer hm.axioms hn.axioms he).mp hx)
  have heq : IsLeast (probeMass ht B) Δ := (probe_transfer ht he).1 ▸ hΔ
  have : δ = Δ := hδ.unique heq
  subst δ
  exact ⟨m,n,Δ,hm₁,hn₁,hm₂,hn₂,hΔ,heq,hm₀,hn₀,hlo,hhi,hlo',hhi',
    by linarith,by linarith,hpos.trans hpos'.symm⟩

lemma all_bounds (hm : Represents D M) (hx : ¬ Excited D) (b : ℝ) : b ∈ bounds M := by
  intro u y _ hu
  have h0 : u = 0 := by
    by_contra hn
    exact hx ((OperatorTheory.onCore_matches hm).excited_iff.mpr ⟨u,hu,hn⟩)
  simp [h0]

theorem half_bound (hm : Represents D M) (hn : Represents B N)
    (he : SameThrough D B 4) (q : LowOrders ht D) {b : ℝ} (h : b ∈ bounds M) :
    b/2 ∈ bounds N := by
  by_cases hx : Excited D
  · obtain ⟨m,n,_,hm₁,hn₁,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := compare_edges hm hn he q hx
    rw [hm₁,mem_Iic] at h
    rw [hn₁,mem_Iic]
    linarith
  exact all_bounds hn (mt (excited_transfer hm.axioms hn.axioms he).mpr hx) _

/-- Comparison of mass bands in both directions using just two insertions per side. -/
theorem degree_two_compare (hm : Represents D M) (hn : Represents B N)
    (V : Windows (Fields.Index r)) (he : hm.axioms.GramThrough hn.axioms V 2)
    (q : LowOrders ht D) :
    (∀ b, b ∈ bounds M → b/2 ∈ bounds N) ∧
    (∀ b, b ∈ bounds N → b/2 ∈ bounds M) ∧
    ((∃ b : ℝ, 0 < b ∧ M.data.J.projection {p | p ≠ 0 ∧ Last.square p < b^2} = 0) ↔
     (∃ b : ℝ, 0 < b ∧ N.data.J.projection {p | p ≠ 0 ∧ Last.square p < b^2} = 0)) := by
  have hl : SameThrough D B 4 := (hm.axioms.gram_through_iff hn.axioms V).mp he
  have h1 : ∀ b, b ∈ bounds M → b/2 ∈ bounds N := fun _ => half_bound hm hn hl q
  have h2 : ∀ b, b ∈ bounds N → b/2 ∈ bounds M := fun _ => half_bound hn hm hl.symm (q.transfer hl)
  refine ⟨h1,h2,?_⟩
  constructor
  · rintro ⟨b,hb,hg⟩
    refine ⟨b/2,half_pos hb,?_⟩
    exact (N.data.mass_rayleigh_iff (half_pos hb)).mpr (h1 b ((M.data.mass_rayleigh_iff hb).mp hg))
  rintro ⟨b,hb,hg⟩
  refine ⟨b/2,half_pos hb,?_⟩
  exact (M.data.mass_rayleigh_iff (half_pos hb)).mpr (h2 b ((N.data.mass_rayleigh_iff hb).mp hg))

end PC141.Tensor
