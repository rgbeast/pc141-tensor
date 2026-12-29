module

public import CovarianceTangent

@[expose] public section

/-! Source and target normal coordinates turn the Lorentz map into
a block triangular matrix. The time entry gives the missing energy factor. -/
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

def extend (D : Tangent) : Map4 :=
  ((ContinuousLinearMap.fst ℝ ℝ Space3).prod 0) +
    D.comp (ContinuousLinearMap.snd ℝ ℝ Space3)

lemma extend_axis (D : Tangent) : extend D (1,0) = (1,0) := by
  simp [extend]

lemma extend_plane (D : Tangent) (v : Space3) : extend D (0,v) = D v := by
  simp [extend]

def normal (q : Four) : Map4 :=
  (Mass.dual q).prod (-(ContinuousLinearMap.snd ℝ ℝ Space3))

lemma normal_at (q p : Four) : normal q p = (mink p q,-p.2) := rfl

abbrev flip : Map3 := -(ContinuousLinearMap.id ℝ Space3)

lemma det_normal (q : Four) : (normal q).det = q.1 * flip.det := by
  rw [block_det _ flip (fun _ => rfl) (Or.inr (by simp [normal_at]))]
  simp [normal_at,mink,Pairing.dot]

lemma det_extend (hm : 0 < m) (k : Space3) : (extend (tangent m k)).det = flip.det := by
  rw [block_det _ flip _ (Or.inr (by rw [extend_axis])),
    extend_axis,one_mul]
  intro v
  rw [extend_plane]
  exact (tangent_spec hm k).2.1 v

def adapted (m : ℝ) (g : Last.Proper) (k : Space3) : Map4 :=
  (normal (four m (rotate m g k))).comp ((linear g).comp (extend (tangent m k)))

lemma adapted_fst (m : ℝ) (g : Last.Proper) (k : Space3) (p : Four) :
    (adapted m g k p).1 = mink (extend (tangent m k) p) (four m k) := by
  change mink (linear g _) (four m (rotate m g k)) = _
  rw [four_rotate]
  exact (lorentz g).metric _ _

lemma det_adapted (hm : 0 < m) (g : Last.Proper) (k : Space3) :
    (adapted m g k).det = FreeScalar.energy m k * (derivative m g k).det := by
  have hd (v : Space3) : (adapted m g k (0,v)).2 = derivative m g k v := by
    simp only [adapted,ContinuousLinearMap.comp_apply,normal_at,extend_plane]
    rfl
  have ht (v : Space3) : (adapted m g k (0,v)).1 = 0 := by
    rw [adapted_fst,extend_plane,(tangent_spec hm k).2.2]
  rw [block_det _ _ hd (Or.inl ht),adapted_fst,extend_axis]
  simp [mink,Pairing.dot,four]

theorem jacobian (hm : 0 < m) (g : Last.Proper) (k : Space3) :
    (derivative m g k).det = FreeScalar.energy m (rotate m g k) / FreeScalar.energy m k := by
  have he := det_adapted hm g k
  have hd : (linear g).det = 1 := (lorentz g).det
  rw [adapted,det_comp,det_comp,det_normal,hd,det_extend hm,one_mul] at he
  apply (eq_div_iff (energy_strict hm k).ne').mpr
  have hf : flip.det * flip.det = 1 := by
    change LinearMap.det flip.toLinearMap * LinearMap.det flip.toLinearMap = 1
    rw [← map_mul]
    have hid : flip.toLinearMap * flip.toLinearMap = 1 := by
      apply LinearMap.ext
      intro v
      exact neg_neg v
    rw [hid,map_one]
  rw [mul_comm _ (FreeScalar.energy m k),← he,mul_assoc,hf,mul_one]
  rfl

end SpinGap.Pilot.Covariance
