module

public import CovarianceBlock

@[expose] public section

/-! The proper orthochronous group acts on the positive mass shell.
The spatial coordinates are covariant momentum components. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g h : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}

abbrev linear (g : Last.Proper) := (Last.lorentz g).toCLM
abbrev back (g : Last.Proper) := Frame.invLin g

lemma linear_back (g : Last.Proper) (p : Four) : linear g (linear (back g) p) = p :=
  (Last.lorentz g).right p

lemma back_linear (g : Last.Proper) (p : Four) : linear (back g) (linear g p) = p :=
  (Last.lorentz g).left p

lemma linear_mul (g h : Last.Proper) (p : Four) :
    linear (Frame.mulLin g h) p = linear g (linear h p) := by
  change out (g.val.val * h.val.val) p = _
  rw [out_mul]
  rfl

lemma linear_one (p : Four) : linear Frame.idLin p = p := by
  change out 1 p = _
  rw [out_id]
  rfl

def four (m : ℝ) (k : Space3) : Four := (FreeScalar.energy m k,-k)
def rotate (m : ℝ) (g : Last.Proper) (k : Space3) := -(linear g (four m k)).2

lemma mom_point (m : ℝ) (k : Space3) : mom (point m k) = four m k := rfl

lemma quad_four (m : ℝ) (k : Space3) : mink (four m k) (four m k) = m^2 := by
  rw [← mom_point,← square_mom,square_point]

lemma four_future (m : ℝ) (k : Space3) : future (four m k) :=
  (mom_future (point m k)).mpr (point_future m k)

lemma four_unique {q : Four} (he : 0 ≤ q.1) (hq : mink q q = m^2) :
    four m (-q.2) = q := by
  have hx : m^2 + Spectrum.sq (-q.2) = q.1^2 := by
    rw [← hq,mink,pow_two]
    simp [Spectrum.sq,Pairing.dot]
  simp [four,FreeScalar.energy,hx,Real.sqrt_sq he]

theorem four_rotate (m : ℝ) (g : Last.Proper) (k : Space3) :
    four m (rotate m g k) = linear g (four m k) :=
  four_unique (((Last.lorentz g).cone _).mpr (four_future m k)).1
    (((Last.lorentz g).metric _ _).trans (quad_four m k))

lemma rotate_back (m : ℝ) (g : Last.Proper) (k : Space3) :
    rotate m g (rotate m (back g) k) = k := by
  rw [rotate,four_rotate,linear_back,four,neg_neg]

lemma back_rotate (m : ℝ) (g : Last.Proper) (k : Space3) :
    rotate m (back g) (rotate m g k) = k := by
  rw [rotate,four_rotate,back_linear,four,neg_neg]

theorem rotate_bijective (m : ℝ) (g : Last.Proper) : Bijective (rotate m g) :=
  ⟨(show LeftInverse (rotate m (back g)) (rotate m g) from back_rotate m g).injective,
    (show RightInverse (rotate m (back g)) (rotate m g) from rotate_back m g).surjective⟩

lemma rotate_cont (m : ℝ) (g : Last.Proper) : Continuous (rotate m g) :=
  ((linear g).continuous.comp ((FreeScalar.energy_cont m).prodMk continuous_id.neg)).snd.neg

end SpinGap.Pilot.Covariance
