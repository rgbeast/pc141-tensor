module

public import NormalizationSum

@[expose] public section

/-! On the vacuum, the time derivative of each field is the total
energy of its one-particle or two-particle wave function, times i. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
variable {C : ℝ} {F : Space3 → ℂ} {B : Pair → ℂ} {L : Pair → H4}

open Dynamics (momentum momentum_cons)

lemma vacuum_short (l : Fock.Momenta) (h : 0 < l.length) : vacuum l = 0 := by
  cases l
  · simp at h
  rfl

lemma field_short (m : ℝ) (f : SpaceTest) (hl : 1 < l.length) :
    field m f vacuum l = 0 := by
  rw [vacuum_field]
  exact create_short _ vacuum_short _ hl

lemma tensor_short (m : ℝ) (i j : Ix) (f : SpaceTest) (hl : 2 < l.length) :
    tensor m i j f vacuum l = 0 := by
  rw [vacuum_tensor]
  apply mul_eq_zero_of_right
  apply emit_zero
  intro k r hr
  exact create_short _ vacuum_short _ (by omega)

lemma scalar_vacuum_time (m : ℝ) (f : SpaceTest) (l : Fock.Momenta) :
    field m (-partialLast 0 f) vacuum l = I * energySum m (field m f vacuum) l := by
  rw [energy_apply _ (good_vacuum.field _ _).symm]
  rcases l with _|⟨k,_|⟨p,r⟩⟩
  · simp [vacuum_field,create]
  · rw [field_one,field_one,scalar_time]
    simp [Dynamics.momentum]
  rw [field_short _ _ (by simp),field_short _ _ (by simp),mul_zero,mul_zero]

lemma tensor_vacuum_time (m : ℝ) (i j : Ix) (f : SpaceTest) (l : Fock.Momenta) :
    tensor m i j (-partialLast 0 f) vacuum l = I * energySum m (tensor m i j f vacuum) l := by
  rw [energy_apply _ (good_vacuum.tensor _ _ _ _).symm]
  rcases l with _|⟨k,_|⟨p,_|⟨z,r⟩⟩⟩
  · simp [vacuum_tensor,createPair]
  · simp [vacuum_tensor,createPair,emit_cons,create]
  · rw [tensor_two,tensor_two,tensor_time]
    simp [Dynamics.momentum]
  rw [tensor_short _ _ _ _ (by simp),tensor_short _ _ _ _ (by simp),mul_zero,mul_zero]

theorem channel_time (m : ℝ) (c : Channel) (f : SpaceTest) :
    channel m c (-partialLast 0 f) vacuum =
      fun l => I * energySum m (channel m c f vacuum) l := by
  rcases c with _|⟨i,j⟩
  · exact funext (scalar_vacuum_time _ _)
  exact funext (tensor_vacuum_time _ _ _ _)

end SpinGap.Pilot.Normalization
