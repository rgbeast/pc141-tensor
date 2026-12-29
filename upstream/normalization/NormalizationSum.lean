module

public import NormalizationMomentum

@[expose] public section

/-! The energy insertion multiplies sector wave functions by total
energy. Its domain is the original space of good states. -/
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

lemma sum_lines (m : ℝ) (l : Fock.Momenta) :
    emit (fun k _ => (energy m k : ℂ)) l = ↑(momentum m l 3) := by
  induction l with
  | nil => simp [Dynamics.momentum]
  | cons k l ih =>
    rw [emit_cons,ih,momentum_cons,PiLp.add_apply,point_time,Complex.ofReal_add]

theorem energy_apply (m : ℝ) (hv : Symmetric v) (l : Fock.Momenta) :
    energySum m v l = ↑(momentum m l 3) * v l := by
  have hs : Symmetric (fun l => conj (v l)) := fun _ _ h => congrArg conj (hv h)
  have he := congrFun (emit_factor hs (fun k _ => (energy m k : ℂ))) l
  simp only [starRingEnd_self_apply,sum_lines,mul_comm (v _)] at he
  exact he.symm

theorem energy_good (m : ℝ) (hv : Good v) : Good (energySum m v) := by
  obtain ⟨N,hN⟩ := hv.short
  refine ⟨(energy_fast m hv.quick).emit,?_,N,?_⟩
  · intro l r h
    simp only [energy_apply m hv.symm,Dynamics.momentum,hv.symm h,(h.map (point m)).sum_eq]
  exact fun l h => by rw [energy_apply m hv.symm,hN l h,mul_zero]

lemma scalar_time (m : ℝ) (f : SpaceTest) (k : Space3) :
    scalar m (-partialLast 0 f) k = I * (↑(energy m k) * scalar m f k) := by
  rw [scalar,map_neg,response_partial,lower_point,scalar]
  change -(-I * _ * ↑(energy m k)) = _
  ring

lemma tensor_time (m : ℝ) (i j : Ix) (f : SpaceTest) (k p : Space3) :
    Fock.outgoing m i j (-partialLast 0 f) (k,p) =
      I * (↑(energy m k + energy m p) * Fock.outgoing m i j f (k,p)) := by
  rw [Fock.outgoing,map_neg,response_partial,lower_two,Fock.outgoing]
  change -(-I * _ * ↑(energy m k + energy m p)) * _ = _
  ring

end SpinGap.Pilot.Normalization
