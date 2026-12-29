module

public import PC141LowOrders

@[expose] public section

/-!
# Finite-order transfer of the spin-two criterion

The reference data and the target need agree only through order four.
The conclusion applies to every order of the target theory. The
comparison does not assert unitary equivalence of the theories.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open SpinGap.Pilot.Wightman.FieldsOn (ScalarThreshold probeSupport probeCoefficient pairRead)

namespace PC141.Tensor
open Corr (SpaceTest)
open Fields (Index)
open EuclideanStates

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D B : Kernels r} {ht : r t = 2} {δ : ℝ}

lemma ward_length (T C : Index r) (φ ψ : SpaceTest) (i : Fin 3) :
    (wardTerms T C φ ψ i).length ≤ 2 := by
  fin_cases i <;> simp [wardTerms]

lemma ShortCharge.transfer {T C : Index r} (h : ShortCharge D T C)
    (he : SameThrough D B 4) : ShortCharge B T C := by
  obtain ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,U,hU,hl⟩ := h
  refine ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,U,hU,fun ψ hψ hr hu => ?_⟩
  refine Eq.trans (SameThrough.square_eq he.symm (fun i j => ?_) _) (hl ψ hψ hr hu)
  exact Nat.add_le_add (ward_length _ _ _ _ i) (ward_length _ _ _ _ j)

theorem LowOrders.transfer (q : LowOrders ht D) (he : SameThrough D B 4) :
    LowOrders ht B where
  symmetry i j f hf := by
    refine Eq.trans (SameThrough.square_eq he.symm (fun a b => ?_) _) (q.symmetry i j f hf)
    fin_cases a <;> fin_cases b <;> simp [symmetryTerms]
  conservation j f hf := by
    refine Eq.trans (SameThrough.square_eq he.symm (fun _ _ => ?_) _) (q.conservation j f hf)
    exact (by decide : 1 + 1 ≤ 4)
  charge C := (q.charge C).transfer he

lemma coefficient_eq (ht : r t = 2) (he : SameThrough D B 4) :
    probeCoefficient (read D) shiftTest (index ht) =
      probeCoefficient (read B) shiftTest (index ht) := by
  funext x
  have hp (i j : Index r) (a b : Fin 4) :
      pairRead (read D) shiftTest x i j a b = pairRead (read B) shiftTest x i j a b :=
    he.read_eq _ (by decide : 2 ≤ 4)
  simp only [probeCoefficient,hp]

theorem probe_transfer (ht : r t = 2) (he : SameThrough D B 4) :
    probeMass ht D = probeMass ht B ∧ ∀ δ, Threshold ht D δ ↔ Threshold ht B δ := by
  unfold probeMass probeSupport Threshold ScalarThreshold
  rw [coefficient_eq ht he]
  exact ⟨rfl,fun _ => Iff.rfl⟩

/-- The input consists of local residuals up to order four and a stress two-point threshold. -/
theorem low_gap {M : Model (Space r)} (hb : Represents B M) (he : SameThrough D B 4)
    (q : LowOrders ht D) (hd : 0 < δ) (hs : Threshold ht D δ) : Gap M δ := by
  obtain ⟨eqs,hc⟩ := (low_orders_iff hb.axioms).mp (q.transfer he)
  exact in_model hb eqs hc hd (((probe_transfer ht he).2 _).mp hs)

/-- The target may be supplied entirely in the ordinary operator formulation. -/
theorem fields_gap {X : OperatorTheory.System r} (h : LowOrders ht X.kernels)
    (hd : 0 < δ) (hs : Threshold ht X.kernels δ) : Gap X.model δ :=
  low_gap X.matches_kernels.represents (fun _ _ => rfl) h hd hs

theorem fourth_order_gap (h : WightmanAxioms D) (k : WightmanAxioms B)
    (he : h.SamplesThrough k 4) (q : LowOrders ht D) (hd : 0 < δ)
    (hs : Threshold ht D δ) {M : Model (Space r)} (hb : Represents B M) : Gap M δ :=
  low_gap hb (h.samples_through k he) q hd hs

theorem fourth_order_local (h : WightmanAxioms D) (k : WightmanAxioms B)
    (he : LocalThrough D B 4) (q : LowOrders ht D) (hd : 0 < δ)
    (hs : Threshold ht D δ) {M : Model (Space r)} (hb : Represents B M) : Gap M δ :=
  low_gap hb ((h.local_through k).mp he) q hd hs

/-- Only Gram entries with at most two insertions on each side are compared. -/
theorem degree_two_gap (h : WightmanAxioms D) (k : WightmanAxioms B)
    (V : Windows (Index r)) (he : h.GramThrough k V 2) (q : LowOrders ht D) (hd : 0 < δ)
    (hs : Threshold ht D δ) {M : Model (Space r)} (hb : Represents B M) : Gap M δ :=
  low_gap hb ((h.gram_through_iff k V).mp he) q hd hs

theorem degree_two_fields (h : WightmanAxioms D) (X : OperatorTheory.System r)
    (V : Windows (Index r)) (he : h.GramThrough X.axioms V 2) (q : LowOrders ht D)
    (hd : 0 < δ) (hs : Threshold ht D δ) :
    X.S.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 ∧
      ∀ u y, (u,y) ∈ X.S.data.hamiltonian.graph → ⟪X.S.Ω,u⟫_ℂ = 0 →
        δ/2 * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re := by
  have hg := degree_two_gap h X.axioms V he q hd hs X.matches_kernels.represents
  exact ⟨hg.mass,hg.coercive⟩

end PC141.Tensor
