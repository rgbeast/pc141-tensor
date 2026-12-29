module

public import CovarianceFields

@[expose] public section

/-! Poincaré covariance of the explicit normalized positive word
functional for independently smeared scalar and tensor fields. -/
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

theorem vector_frame (hm : 0 < m) (g : Last.Proper) (l : Words Label) :
    Matches m g (Fock.vector m l) (Fock.vector m (labels.act (frameOf g) l)) := by
  induction l with
  | nil =>
    intro l
    cases l <;> rfl
  | cons a l ih =>
    obtain ⟨c,f⟩ := a
    rw [Labels.act_cons,Fock.vector,Fock.vector]
    exact act_match hm ih (vector_good _ _) f c

lemma homogeneous (hm : 0 < m) (g : Last.Proper) (l : Words Label) :
    (Fock.data m).W (labels.act (frameOf g) l) = (Fock.data m).W l :=
  vector_frame hm g l []

lemma split_frame (d : Frame) (l : Words Label) :
    labels.act d l = shiftWord d.offset (labels.act (frameOf d.lin) l) := by
  have ht (f : SpaceTest) : d.onTest f = shiftTest d.offset (test d.lin f) := by
    apply SchwartzMap.ext
    intro x
    rw [Frame.pullback,shift_value,test,Frame.pullback,frameOf]
    simp
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c,f⟩ := a
    rw [Labels.act_cons,Labels.act_cons,shift_cons,ht,ih]
    rfl

theorem invariant (hm : 0 < m) (d : Frame) (l : Words Label) :
    (Fock.data m).W (labels.act d l) = (Fock.data m).W l := by
  rw [split_frame,Dynamics.invariant,homogeneous hm]

theorem covariance (hm : 0 < m) : (Fock.data m).Covariant labels :=
  ⟨fun d c => transform_adj d.lin c,invariant hm⟩

theorem conditions_iff (hm : 0 < m) :
    Conditions (Fock.data m) labels ↔ (Fock.data m).Local := by
  rw [Dynamics.conditions_iff hm,and_iff_right (covariance hm)]

end SpinGap.Pilot.Covariance
