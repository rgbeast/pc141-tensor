module

public import NormalizationVacuum

@[expose] public section

/-! The time commutator has zero vacuum defect in the expanding-window
limit. Its second term is moved to the bra before taking the weak limit. -/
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

open Reeh (defect defect_apply)

def error (m : ℝ) (q : Window) (c : Channel) (f : SpaceTest) (u : Fock.State) :=
  I * (bracket m u (tensor m 0 0 q.test (channel m c f vacuum)) -
    bracket m (channel m c (Corr.adj f) u) (tensor m 0 0 q.test vacuum)) -
    bracket m u (channel m c (-partialLast 0 f) vacuum)

lemma error_limit (hm : 0 < m) (hq : q.b 0 = 1) (c : Channel) (f : SpaceTest) (hu : Good u) :
    Tendsto (fun n => error m (expand q n) c f u) atTop (𝓝 0) := by
  have h₁ := charge_limit hm hq hu (good_vacuum.channel m c f)
  have h₂ := empty_limit hm hq (hu.channel m c (Corr.adj f))
  have h := ((tendsto_const_nhds (x := I)).mul (h₁.sub h₂)).sub
    (tendsto_const_nhds (x := bracket m u (channel m c (-partialLast 0 f) vacuum)))
  simpa only [error,channel_time m c f,bracket_scale,sub_zero,sub_self] using! h

lemma error_apply (m : ℝ) (q : Window) (c : Channel) (f : SpaceTest) (p : Words Label) :
    ⟪(Dynamics.V m).ket p,defect (Dynamics.V m) (T 0 0) (basis c) q.test f⟫_ℂ =
      error m q c f (Fock.vector m p) := by
  rw [defect_apply,inner_sub_right,inner_smul_right,inner_sub_right]
  simp only [(Dynamics.V m).gram,gram_value,Fock.vector,T,act_basis]
  change I * (bracket m (Fock.vector m p) (tensor m 0 0 q.test (channel m c f vacuum)) -
    bracket m (Fock.vector m p) (channel m c f (tensor m 0 0 q.test vacuum))) -
    bracket m (Fock.vector m p) (channel m c (-partialLast 0 f) vacuum) = _
  rw [channel_adjoint m c f (vector_good m p) (good_vacuum.tensor _ _ _ _)]
  rfl

end SpinGap.Pilot.Normalization
