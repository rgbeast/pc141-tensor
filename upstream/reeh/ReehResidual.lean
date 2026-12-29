module

public import ReehTensor
public import ReehFour

@[expose] public section

/-! A single nonnegative scalar formed from finitely many vacuum
values. The set of labels is finite here. There are no auxiliary
operator-valued inputs in the definition. -/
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
open ChargeBoundary Wightman.FieldsOn
variable {a : ℝ} {q : Window} {φ ψ τ : SpaceTest} {x : H4} {D : ℝ}
variable {J : Finset L} {Tag : Type} {rank : Tag → ℕ}
def symValue (W : Functionals L) (T : Ix → Ix → L) (f : SpaceTest) (i j : Ix) :=
  ‖squareTest W (equation ![T i j,T j i] (fun _ => ContinuousLinearMap.id ℂ SpaceTest) f)
    ![(1:ℂ),-1]‖

def divValue (W : Functionals L) (T : Ix → Ix → L) (f : SpaceTest) (j : Ix) :=
  ‖squareTest W (equation (fun i => T i j) partialLast f)
    (fun i => (Polarization.sign i : ℂ))‖

def chargeValue (W : Functionals L) (T : Ix → Ix → L) (φ f : SpaceTest) (B : L) :=
  ‖squareTest W (terms (T 0 0) B φ f) signs‖

def residual (W : Functionals L) (T : Ix → Ix → L) (J : Finset L) (φ f : SpaceTest) : ℝ :=
  (∑ i, ∑ j, symValue W T f i j) + (∑ j, divValue W T f j) + ∑ B ∈ J, chargeValue W T φ f B

theorem residual_nonneg (W : Functionals L) (T : Ix → Ix → L) (J : Finset L) (φ f : SpaceTest) :
    0 ≤ residual W T J φ f := by
  unfold residual symValue divValue chargeValue
  positivity

theorem residual_zero :
    residual W T J φ f = 0 ↔
      (∀ i j, symmetry W T f i j) ∧ (∀ j, divergence W T f j) ∧
      ∀ B ∈ J, ChargeCheck W (T 0 0) B φ f := by
  have hs (i j) : 0 ≤ symValue W T f i j := norm_nonneg _
  have hd (j) : 0 ≤ divValue W T f j := norm_nonneg _
  have hc (B) : 0 ≤ chargeValue W T φ f B := norm_nonneg _
  have h₁ (i) : 0 ≤ ∑ j, symValue W T f i j := Finset.sum_nonneg (fun j _ => hs i j)
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h₁ i)
  have h₃ := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hd j)
  have h₄ := Finset.sum_nonneg (s := J) (fun B _ => hc B)
  rw [residual,add_eq_zero_iff_of_nonneg (add_nonneg h₂ h₃) h₄,
    add_eq_zero_iff_of_nonneg h₂ h₃,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₁ i),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hd j),
    Finset.sum_eq_zero_iff_of_nonneg (fun B _ => hc B),and_assoc]
  simp only [fun i => Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun j _ => hs i j),
    Finset.mem_univ,forall_true_left]
  simp only [symValue,divValue,chargeValue,norm_eq_zero,symmetry,divergence,ChargeCheck]

open Null (entry)

structure Current (W : Functionals L) (R : Labels L) where
  T : Ix → Ix → L
  real : ∀ i j, W.A (T i j) = T i j
  boostLaw : ∀ b i j, R.onLabel (Frame.boostAt b) (T i j) =
    ∑ k, ∑ l, (↑(entry (Pilot.boost b (Null.U i)) k *
      entry (Pilot.boost b (Null.U j)) l) : ℂ) • T k l

def Normalized (W : Functionals L) (R : Labels L) (T : Ix → Ix → L) (J : Finset L) :=
  ∃ A : TensorData W R, A.T = T ∧ ∀ B ∈ J, ScalarCharge W.W (T 0 0) B

end SpinGap.Pilot.Reeh
