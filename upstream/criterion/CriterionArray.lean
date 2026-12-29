module

public import CriterionIndex

@[expose] public section

/-! A function on a finite array of numbers, with no state or spectral
measure as an argument. Its value agrees exactly with the scalar criterion. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}
open Reconstruction Wightman Wightman.FieldsOn
open Flux (Ix)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {V : Cyclic W.kernel E} {T : Ix → Ix → L}
    {B C : L} {i j : Ix} {D : ℝ}
open ChargeBoundary
variable {a : ℝ} {q : Window} {J : Finset L} {Tag : Type} {rank : Tag → ℕ}

def squareValue {I : Type} [Fintype I] (c : I → ℂ) (m : I → I → ℂ) : ℝ :=
  ‖∑ k, conj (c k) * ∑ l, c l * m k l‖

def evaluate (x : Index J → ℂ) : ℝ :=
  (∑ i, ∑ j, squareValue ![(1:ℂ),-1] (fun k l => x (.inl (i,j,k,l)))) +
  (∑ j, squareValue (fun i => (Polarization.sign i : ℂ))
    (fun k l => x (.inr (.inl (j,k,l))))) +
  (∑ B : ↥J, squareValue signs
    (fun k l => x (.inr (.inr (.inl (B,k,l)))))) +
  ((x (.inr (.inr (.inr (0,0)))) - x (.inr (.inr (.inr (0,1))))) -
   (x (.inr (.inr (.inr (1,0)))) - x (.inr (.inr (.inr (1,1)))))).re

variable (P : Probes D) (W : Functionals L) (T : Ix → Ix → L) (J : Finset L)

theorem evaluate_eq :
    evaluate (W.W ∘ questions P W.A T J) = P.value W T J := by
  rw [Probes.value,Reeh.residual,Finset.sum_subtype J (p := fun x => x ∈ J) (fun _ => Iff.rfl)]
  simp only [evaluate,comp_apply,questions,squareValue,symValue,divValue,chargeValue,
    squareTest,Reeh.matrix,List.append_nil,block]
  rfl

variable {W J}

theorem finite_criterion (h : Conditions W R) (A : Current W R) :
    evaluate (W.W ∘ questions P W.A A.T J) = 0 ↔
      Normalized W R A.T J ∧ ScalarThreshold W.W shiftTest A.T D := by
  rw [evaluate_eq,P.criterion h A]

theorem same_value {W' : Functionals L} (ha : W.A = W'.A)
    (hw : ∀ p : Words L, p.length ∈ Icc 2 4 → W.W p = W'.W p) :
    P.value W T J = P.value W' T J := by
  rw [← evaluate_eq,← evaluate_eq,ha]
  exact congrArg evaluate (funext fun z => hw _ (size P _ _ _ z))

end SpinGap.Pilot.Criterion
