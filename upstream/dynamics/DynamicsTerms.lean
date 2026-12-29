module

public import DynamicsPhase

@[expose] public section

/-! Covariance of all five terms on wave functions. Momentum signs
come from the number of outgoing and incoming lines at a vertex. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

variable (m : ℝ) (x : H4) (i j : Ix) (f : SpaceTest) (u : Fock.State)

lemma creation :
    create (scalar m (shiftTest x f)) (move m x u) = move m x (create (scalar m f) u) := by
  apply emit_move
  intro k l
  rw [scalar_shift,move,phase_cons]
  ring

lemma annihilation : destroy m (negative m (shiftTest x f)) (move m x u) =
    move m x (destroy m (negative m f) u) := by
  funext l
  simp only [destroy,move,Fock.absorb,negative,Reeh.response_shift,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [phase_cons]
  calc
    _ = wave x (-(point m k)) * wave x (point m k) *
        (phase m x l * (Reeh.response (-(point m k)) f * u (k::l))) := by ring
    _ = _ := by rw [negative_cancel,one_mul]

lemma create_both : createPair (outgoing m i j (shiftTest x f)) (move m x u) =
    move m x (createPair (outgoing m i j f) u) := by
  apply emit_move
  intro k l
  rw [phase_cons,mul_assoc]
  change _ = wave x (point m k) * move m x (create (Fock.row (outgoing m i j f) k) u) l
  let A : Fock.Kernel := fun p r => Fock.row (outgoing m i j f) k p * u r
  have he : move m x (emit A) = emit (fun p r => phase m x (p::r) * A p r) :=
    (emit_move m x (fun _ _ => rfl)).symm
  change _ = wave x (point m k) * move m x (emit A) l
  rw [he,← emit_scale]
  apply emit_ext
  intro p r _
  simp only [Fock.row,outgoing,Reeh.response_shift,two,wave_sum,move,phase_cons,A]
  ring

lemma destroy_both : destroyPair m (incoming m i j (shiftTest x f)) (move m x u) =
    move m x (destroyPair m (incoming m i j f) u) := by
  funext l
  simp only [destroyPair,destroy,Fock.absorb,Fock.row,incoming,move,Reeh.response_shift,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  apply integral_congr_ae
  filter_upwards with p
  rw [phase_pair]
  generalize two m (k,p) = q
  generalize Reeh.response (-q) f = a
  generalize FreeScalar.vertex m k p i j = b
  calc
    _ = (wave x (-q) * wave x q) * (phase m x l * (a * b * u (k::p::l))) := by ring
    _ = _ := by rw [negative_cancel,one_mul]

lemma exchange_line : exchange m (scatter m i j (shiftTest x f)) (move m x u) =
    move m x (exchange m (scatter m i j f) u) := by
  apply emit_move
  intro k l
  simp only [destroy,Fock.absorb,Fock.row,scatter,move,Reeh.response_shift,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  have he : wave x (Fock.transfer m (k,p)) * wave x (point m p) = wave x (point m k) := by
    rw [← wave_sum,Fock.transfer,sub_add_cancel]
  rw [phase_cons,phase_cons]
  calc
    _ = (wave x (Fock.transfer m (k,p)) * wave x (point m p)) *
        (phase m x l * (scatter m i j f (k,p) * u (p::l))) := by unfold scatter; ring
    _ = _ := by rw [he,mul_assoc]; rfl

end SpinGap.Pilot.Dynamics
