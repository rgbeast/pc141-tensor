module

public import CovarianceLines

@[expose] public section

/-! Covariance of each of the three quadratic terms, including the
mixed creation and annihilation term with its separate integrability bound. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}
open Null (U entry U_entry entry_smul entry_add)

variable (i j : Ix) (f : SpaceTest)
    (h : Matches m g u v) (hv : Good v) (hm : 0 < m)
include h

lemma pair_out (l : Fock.Momenta) :
    (∑ d, coeff g i j d * createPair (outgoing m d.1 d.2 (test g f)) v (send m g l)) =
      createPair (outgoing m i j f) u l := by
  let F (d : Slots) (k : Space3) := create (Fock.row (outgoing m d.1 d.2 (test g f)) k) v
  refine emit_frame (coeff g i j) F (fun k => create (Fock.row (outgoing m i j f) k) u) ?_ l
  intro k r
  let B (d : Slots) (p : Space3) (s : Fock.Momenta) :=
    outgoing m d.1 d.2 (test g f) (rotate m g k,p) * v s
  refine emit_frame (coeff g i j) B (fun p s => outgoing m i j f (k,p) * u s) ?_ r
  intro p s
  simp only [B,h s,← mul_assoc,← Finset.sum_mul,transform_outgoing]

include hm hv

lemma pair_in (l : Fock.Momenta) :
    (∑ d, coeff g i j d * destroyPair m (incoming m d.1 d.2 (test g f)) v (send m g l)) =
      destroyPair m (incoming m i j f) u l := by
  let F (d : Slots) (k : Space3) :=
    destroy m (Fock.row (incoming m d.1 d.2 (test g f)) k) (fun r => v (k::r))
  refine absorb_frame (coeff g i j) F hm
    (fun k => destroy m (Fock.row (incoming m i j f) k) (fun r => u (k::r))) ?_ ?_ l
  · intro k r
    let B (d : Slots) (p : Space3) (s : Fock.Momenta) :=
      incoming m d.1 d.2 (test g f) (rotate m g k,p) * v (rotate m g k :: p :: s)
    refine absorb_frame (coeff g i j) B hm (fun p s => incoming m i j f (k,p) * u (k::p::s))
      ?_ ?_ r
    · intro p s
      simp only [B,← send_cons,h (k::p::s),← mul_assoc,← Finset.sum_mul,transform_incoming]
    · intro d s
      exact ((destroy_fast (row_rapid (incoming_rapid m d.1 d.2 (test g f)) (rotate m g k)).growth
        (hv.head (rotate m g k)).quick).fixed s).integrable _
  intro d r
  exact ((pair_in_fast m (incoming_rapid m d.1 d.2 (test g f)).growth hv.quick).fixed r).integrable _

lemma pair_mixed (l : Fock.Momenta) :
    (∑ d, coeff g i j d * exchange m (scatter m d.1 d.2 (test g f)) v (send m g l)) =
      exchange m (scatter m i j f) u l := by
  let F (d : Slots) (k : Space3) := destroy m (Fock.row (scatter m d.1 d.2 (test g f)) k) v
  refine emit_frame (coeff g i j) F (fun k => destroy m (Fock.row (scatter m i j f) k) u) ?_ l
  intro k r
  let B (d : Slots) (p : Space3) (s : Fock.Momenta) :=
    scatter m d.1 d.2 (test g f) (rotate m g k,p) * v (p :: s)
  refine absorb_frame (coeff g i j) B hm (fun p s => scatter m i j f (k,p) * u (p::s)) ?_ ?_ r
  · intro p s
    simp only [B,← send_cons,h (p::s),← mul_assoc,← Finset.sum_mul,transform_scatter]
  intro d s
  exact (scatter_mixed m d.1 d.2 (test g f)).integrable m hv.quick s (rotate m g k)

end SpinGap.Pilot.Covariance
