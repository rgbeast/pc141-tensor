module

public import LimitsInput

@[expose] public section

/-! The kinematic data require only the label space, the common
adjoint and the homogeneous action, and are fixed along the sequence. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
open Criterion Cluster
variable {S : Set H4} {f g : SpaceTest} {p q : Words L}
open Reeh Wightman.FieldsOn
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {D : ℝ} {G : Set L} {U : Set H4} {N : ℕ}
open Diagonal Reconstruction.Functionals
open Flux (Ix)
variable {Tag : Type} {rank : Tag → ℕ} {J : Finset L} {T : Ix → Ix → L}
    {P : Probes D}

open Fields (basis realBoost)

structure Kinematics (A : L →ₛₗ[starRingEnd ℂ] L) (R : Labels L) {Tag : Type}
    (r : Tag → ℕ) where
  C : Fields.Index r → L
  hermitian : ∀ i, A (C i) = C i
  boosts : ∀ (a : Axis) t i, R.onLabel (Frame.boostAt (-a.param t)) (C i) =
    contract C (realBoost a t (basis i))
  span : Submodule.span ℂ (range C) = ⊤
  T : Ix → Ix → L
  real : ∀ i j, A (T i j) = T i j
  law : ∀ b i j, R.onLabel (Frame.boostAt b) (T i j) =
    ∑ k, ∑ l, (↑(Null.entry (Pilot.boost b (Null.U i)) k *
      Null.entry (Pilot.boost b (Null.U j)) l) : ℂ) • T k l

namespace Kinematics
variable (K : Kinematics A R rank) (ha : W.A = A)

def components (ha : W.A = A) : Reconstruction.Components W R rank :=
  ⟨K.C,by rw [ha]; exact K.hermitian,K.boosts,K.span⟩

def current (ha : W.A = A) : Current W R :=
  ⟨K.T,by rw [ha]; exact K.real,K.law⟩

end Kinematics

def score (W : Functionals L) (T : Ix → Ix → L) (J : Finset L) (P : Probes D) :=
  evaluate (W.W ∘ questions P W.A T J)

namespace Approaches
variable (h : Approaches X A w)

theorem scores (T : Ix → Ix → L) (J : Finset L) (P : Probes D) :
    Tendsto (fun n => score (X n) T J P) atTop (𝓝 (score h.limit T J P)) := by
  apply ((continuous_evaluate J).tendsto _).comp
    (f := fun n => (X n).W ∘ questions P (X n).A T J)
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [comp_apply,h.adjoint]
  exact h.words _

theorem scores_iff :
    Tendsto (fun n => score (X n) T J P) atTop (𝓝 0) ↔ score h.limit T J P = 0 :=
  ⟨fun hz => tendsto_nhds_unique (h.scores T J P) hz,
    fun hz => hz ▸ h.scores T J P⟩

end Approaches

end SpinGap.Pilot.Limits
