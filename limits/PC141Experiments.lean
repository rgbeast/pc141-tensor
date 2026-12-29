module

public import PC141Endpoint
public import TensorWightman.FiniteClosure
public import TensorWightman.AnalyticTarget
public import TensorWightman.AnalyticAxioms

@[expose] public section

/-!
# Finite rational data and the PC-141 endpoint

An experiment requests finitely many rational readings through order
four at a specified tolerance. Each experiment may have a different
certified witness. A common diagonal envelope through degree two is
needed at each fixed interior threshold. No bounds are used above
order four. The target has the Wightman axioms.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData

namespace PC141.Tensor
open Fields (Index)
open EuclideanStates
variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2}
    {δ b : ℝ} {V : Windows (Index r)} {M : Model (Space r)}

def FiniteCuts (ht : r t = 2) (D : Kernels r) (V : Windows (Index r)) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ b : ℝ, 0 < b → b < δ → ∃ C : ComponentList r → ℝ,
    FiniteAdherence D V (Balanced 4) 2 C (fun E => Certified ht E b)

theorem certified_of_experiments (k : WightmanAxioms D) {C : ComponentList r → ℝ}
    (h : FiniteAdherence D V (Balanced 4) 2 C (fun E => Certified ht E b)) :
    Certified ht D b := by
  classical
  obtain ⟨A,ha,w⟩ := h.net (k.kinematics.truncated 4).spectral (balanced_covers 4)
  exact Certified.closed_through w k (Eventually.of_forall fun a => (ha a).1)

theorem FiniteCuts.certify (h : FiniteCuts ht D V δ) (k : WightmanAxioms D) :
    Certified ht D δ := by
  have g (b : ℝ) (hb : 0 < b) (he : b < δ) : Certified ht D b := by
    obtain ⟨_,e⟩ := h.2 b hb he
    exact certified_of_experiments k e
  have a := g _ (half_pos h.1) (half_lt_self h.1)
  exact ⟨h.1,k,a.tests,SpinGap.Pilot.Limits.endpoint h.1
    (fun b hb he => (g b hb he).spin)⟩

theorem finite_cuts_iff (k : WightmanAxioms D) (V : Windows (Index r)) :
    FiniteCuts ht D V δ ↔ Certified ht D δ := by
  refine ⟨fun h => h.certify k,fun h => ⟨h.positive,?_⟩⟩
  intro b hb he
  refine ⟨fun l => (read D (adjointList l ++ l)).re,fun _ ε hε =>
    ⟨D,h.lower hb he.le,⟨k.kinematics.truncated 4,fun _ _ => le_rfl⟩,?_⟩⟩
  exact fun _ _ => by simpa using! hε

theorem FiniteCuts.gap (h : FiniteCuts ht D V δ) (m : Represents D M) : Gap M δ :=
  (h.certify m.axioms).gap m

/-- A failed gap has a finite separating experiment at some interior
threshold, relative to each proposed degree-two envelope. -/
theorem finite_obstruction (ht : r t = 2) (hδ : 0 < δ) (m : Represents D M)
    (hf : ¬ Gap M δ) (V : Windows (Index r)) :
    ∃ b : ℝ, 0 < b ∧ b < δ ∧ ∀ C : ComponentList r → ℝ,
      ∃ s : Finset (Reading V (Balanced 4)), ∃ ε : ℝ, 0 < ε ∧
        ∀ E : Kernels r, Certified ht E b → Capped E 2 C →
          ∃ p ∈ s, ε ≤ dist (reading E p) (reading D p) := by
  have he : ¬ FiniteCuts ht D V δ := fun h => hf (h.gap m)
  simp only [FiniteCuts,hδ,true_and,FiniteAdherence] at he
  push Not at he
  exact he

namespace InteriorCutsAt
variable {I : Type} {L : Filter I} [L.NeBot] {A : I → Kernels r}
    {S : I → AnalyticData.Family r} {F : AnalyticData.Family r}

theorem certify_analytic (h : InteriorCutsAt ht A L δ)
    (ha : ∀ a, AnalyticData.RepresentsThrough (S a) (A a) 4)
    (hr : AnalyticData.ShortRays S 4) (k : WightmanAxioms D)
    (hf : AnalyticData.RepresentsThrough F D 4)
    (he : AnalyticData.SampleLimit S L F V (Balanced 4)) :
    Certified ht D δ :=
  h.certify k (he.weak ha hr hf)

/-- The limiting theory itself is supplied by analytic functions.
The sparse certificates still concern the approximating theories.
Only the first four orders are compared with the target. -/
theorem analytic_gap (h : InteriorCutsAt ht A L δ)
    (ha : ∀ a, AnalyticData.RepresentsThrough (S a) (A a) 4)
    (hr : AnalyticData.ShortRays S 4) (hf : AnalyticData.Axioms F V)
    (he : AnalyticData.SampleLimit S L F V (Balanced 4)) :
    ∃ X : OperatorTheory.System r, AnalyticData.Represents F X.kernels ∧
      X.domain = X.borchers ∧ Gap X.model δ ∧
      ∀ Y : OperatorTheory.System r, AnalyticData.Represents F Y.kernels → Gap Y.model δ := by
  have g (Y : OperatorTheory.System r) (hy : AnalyticData.Represents F Y.kernels) :
      Gap Y.model δ :=
    (h.certify_analytic ha hr Y.axioms (fun _ => hy) he).gap Y.matches_kernels.represents
  obtain ⟨X,hx,hd,_⟩ := hf.reconstruction
  exact ⟨X,hx,hd,g X hx,g⟩

end InteriorCutsAt
end PC141.Tensor
