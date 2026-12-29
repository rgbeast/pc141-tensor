module

public import CovarianceBlend

@[expose] public section

/-! The ordinary and crossed vertices are restrictions of a single
Lorentz-equivariant bilinear expression with a momentum sign. -/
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
open Null (U entry U_entry entry_smul entry_add)

def symbol (m s : ℝ) (p q : Four) : Four →ₗ[ℝ] Four →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v => ↑(mink u v * (m^2 + s * mink p q) -
    s * (mink p u * mink q v + mink q u * mink p v) : ℝ))
    (by intro u v w; simp only [Mass.m_add,Mass.m_add']; rw [← Complex.ofReal_add]; congr 1; ring)
    (by intro a u v; simp only [Mass.m_scale,Mass.m_scale',Complex.real_smul]
        rw [← Complex.ofReal_mul]; congr 1; ring)
    (by intro u v w; simp only [Mass.m_add']; rw [← Complex.ofReal_add]; congr 1; ring)
    (by intro a u v; simp only [Mass.m_scale',Complex.real_smul]
        rw [← Complex.ofReal_mul]; congr 1; ring)

lemma symbol_apply (m s : ℝ) (p q u v : Four) :
    symbol m s p q u v = ↑(mink u v * (m^2 + s * mink p q) -
      s * (mink p u * mink q v + mink q u * mink p v) : ℝ) := rfl

lemma symbol_frame (m s : ℝ) (g : Last.Proper) (k p : Space3) (u v : Four) :
    symbol m s (four m (rotate m g k)) (four m (rotate m g p)) (linear g u) (linear g v) =
    symbol m s (four m k) (four m p) u v := by
  simp only [four_rotate,symbol_apply,linear,(lorentz g).metric]

lemma mink_axis (i j : Ix) : mink (U i) (U j) = Polarization.metric i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Null.U,Lie.e,Lie.v,Lie.dir,mink,Pairing.dot,Polarization.metric,Polarization.sign,Fin.ext_iff]

lemma mink_product (m : ℝ) (k p : Space3) :
    mink (four m k) (four m p) = FreeScalar.product m k p := by
  simp [four,mink,Pairing.dot,FreeScalar.product]

lemma line_axis (m : ℝ) (k : Space3) (i : Ix) :
    mink (four m k) (U i) = FreeScalar.line m k i := by
  rw [Null.mink_U,← mom_point,lower_point]

lemma symbol_out (m : ℝ) (k p : Space3) (i j : Ix) :
    symbol m 1 (four m k) (four m p) (U i) (U j) = FreeScalar.vertex m k p i j := by
  simp only [symbol_apply,mink_axis,mink_product,line_axis,FreeScalar.vertex]
  congr 1
  ring

lemma symbol_cross (m : ℝ) (k p : Space3) (i j : Ix) :
    symbol m (-1) (four m k) (four m p) (U i) (U j) = crossing m i j (k,p) := by
  simp only [symbol_apply,mink_axis,mink_product,line_axis,crossing]
  congr 1
  ring

end SpinGap.Pilot.Covariance
