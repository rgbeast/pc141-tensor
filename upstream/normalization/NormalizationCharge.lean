module

public import NormalizationError

@[expose] public section

/-! Conservation and locality identify the finite-window defect with
every expanded one. Its weak limit and totality imply exact normalization. -/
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

open Reeh (defect)
variable {c : Channel}

lemma replace (hm : 0 < m) (ha : 0 < a) (hq : Window.Fits a q)
    (hf : Inside (NearZero a) f) (c : Channel) (n : ℕ) :
    defect (Dynamics.V m) (T 0 0) (basis c) q.test f =
      defect (Dynamics.V m) (T 0 0) (basis c) (expand q n).test f := by
  have hs : tsupport f ⊆ NearZero ((8*a-2*a)/3) := by
    intro z hz
    obtain ⟨ht,hx⟩ := hf.2 hz
    exact ⟨by linarith,by linarith⟩
  exact Reeh.replace (Dynamics.V m) (Locality.conditions hm) (Locality.stress hm) (basis c)
    (hq.allows ha) ((fits hq n).allows ha) hf.1 hs

theorem check (hm : 0 < m) (ha : 0 < a) (hq : Window.Fits a q)
    (hf : Inside (NearZero a) f) (c : Channel) :
    Reeh.ChargeCheck (Fock.data m) (T 0 0) (basis c) q.test f := by
  rw [Reeh.check_iff (Dynamics.V m)]
  apply (Dynamics.V m).total.test
  intro p
  have h := error_limit hm (center ha hq) c f (vector_good m p)
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards with n
  rw [replace hm ha hq hf c n,error_apply]

theorem charges (hm : 0 < m) {D : ℝ} (P : Criterion.Probes D) : Covariance.charges m P :=
  check hm P.pos P.fits P.bump.inside

end SpinGap.Pilot.Normalization
