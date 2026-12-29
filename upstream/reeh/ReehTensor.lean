module

public import ReehEquation

@[expose] public section

/-! Symmetry and conservation from scalar two-point tests.
The component and boost conventions are those of TensorData. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
def symmetry (W : Functionals L) (T : Ix → Ix → L) (f : SpaceTest) (i j : Ix) :=
  squareTest W (equation ![T i j,T j i] (fun _ => ContinuousLinearMap.id ℂ SpaceTest) f)
    ![(1:ℂ),-1] = 0

def divergence (W : Functionals L) (T : Ix → Ix → L) (f : SpaceTest) (j : Ix) :=
  squareTest W (equation (fun i => T i j) partialLast f)
    (fun i => (Polarization.sign i : ℂ)) = 0

variable (s : WordSystem M V) (hf : WaveTest U f)
include s hf

theorem symmetry_iff (i j : Ix) : symmetry W T f i j ↔
    ∀ g : SpaceTest, HasCompactSupport ⇑g → ∀ l r : Words L,
      W.W (l ++ (T i j,g)::r) = W.W (l ++ (T j i,g)::r) := by
  rw [symmetry,field_equation ![T i j,T j i] (fun _ => ContinuousLinearMap.id ℂ SpaceTest)
    s hf (fun _ _ _ => rfl) (fun _ _ h => h)]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.id_apply,
    one_mul,neg_one_mul,← sub_eq_add_neg,sub_eq_zero]

theorem divergence_iff (j : Ix) : divergence W T f j ↔
    ∀ g : SpaceTest, HasCompactSupport ⇑g → ∀ l r : Words L,
    (∑ i, (Polarization.sign i : ℂ) * W.W (l ++ (T i j,partialLast i g)::r)) = 0 :=
  field_equation (fun i => T i j) partialLast s hf shift_partial (fun i _ h => compact_partial i h)

omit s hf
open Null (entry)
structure StressChecks (W : Functionals L) (R : Labels L) (f : SpaceTest) where
  T : Ix → Ix → L
  real : ∀ i j, W.A (T i j) = T i j
  boostLaw : ∀ b i j, R.onLabel (Frame.boostAt b) (T i j) =
    ∑ k, ∑ l, (↑(entry (Pilot.boost b (Null.U i)) k *
      entry (Pilot.boost b (Null.U j)) l) : ℂ) • T k l
  symmetric : ∀ i j, symmetry W T f i j
  conserved : ∀ j, divergence W T f j

def StressChecks.tensor (S : StressChecks W R f) (s : WordSystem M V) (hf : WaveTest U f) :
    TensorData W R where
  T := S.T
  real := S.real
  boostLaw := S.boostLaw
  symmetry := fun i j => (symmetry_iff s hf i j).mp (S.symmetric i j)
  divergence := fun j => (divergence_iff s hf j).mp (S.conserved j)

def of_tensor (A : TensorData W R) (s : WordSystem M V) (hf : WaveTest U f) :
    StressChecks W R f where
  T := A.T
  real := A.real
  boostLaw := A.boostLaw
  symmetric := fun i j => (symmetry_iff s hf i j).mpr (A.symmetry i j)
  conserved := fun j => (divergence_iff s hf j).mpr (A.divergence j)

end SpinGap.Pilot.Reeh
