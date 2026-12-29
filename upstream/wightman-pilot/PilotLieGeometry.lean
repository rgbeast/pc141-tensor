module

public import PilotCommon
public import TensorWightman.Fields

@[expose] public section

open scoped ContDiff

/-! A divergence-free linear combination of Lorentz generators with
quadratic coefficients. On the light cone it fixes momentum. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Lie
open Profile Pairing

export TensorWightman.QFT.Lie (J e dir v)
def axis (i : J) : Axis := ⟨dir i,by fin_cases i <;> norm_num [dir,dot]⟩
def coord (i : J) (p : Four) := dot (dir i) p.2
def delta (i j : J) : ℝ := if i = j then 1 else 0

lemma basis (i j : J) : dot (dir i) (dir j) = delta i j := by
  fin_cases i <;> fin_cases j <;> norm_num [dir,dot,delta,Fin.ext_iff]

def lin (i : J) : Four →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := coord i
  map_add' := fun _ _ => dot_add' _ _ _
  map_smul' := by intro r x; exact dot_scale' _ _ _ }

def K (i : J) : Four →L[ℝ] Four := LinearMap.toContinuousLinearMap {
  toFun := fun p => (coord i p,p.1 • dir i)
  map_add' := by intro p q; simp only [coord,Prod.fst_add,Prod.snd_add,dot_add',add_smul]; rfl
  map_smul' := by
    intro r p
    apply Prod.ext <;> simp [coord,dot_scale',smul_smul] }

lemma K_apply (i : J) (p : Four) : K i p = (coord i p,p.1 • dir i) := rfl
lemma K_vec (i : J) (p : Four) : K i p = coord i p • e + p.1 • v i := by
  simp [K_apply,e,v]
lemma K_time (i : J) (p : Four) : (K i p).1 = coord i p := rfl
lemma coord_K (i j : J) (p : Four) : coord i (K j p) = p.1 * delta i j := by
  change dot _ (p.1 • dir j) = _
  rw [dot_scale',basis]

def R (j i : J) := (K j).comp (K i) - (K i).comp (K j)

lemma R_apply (j i : J) (p : Four) :
    R j i p = (0,coord i p • dir j - coord j p • dir i) := by
  simp only [R,sub_apply,ContinuousLinearMap.comp_apply]
  rw [K_apply j,K_apply i (K j p),coord_K,coord_K,K_time,K_time]
  have h : delta j i = delta i j := by simp [delta,eq_comm]
  rw [h,Prod.mk_sub_mk,sub_self]

lemma R_vec (j i : J) (p : Four) :
    R j i p = coord i p • v j - coord j p • v i := by
  simp [R_apply,v]

def c (i j : J) (p : Four) := coord i p * coord j p - p.1^2 * delta i j
def d (i : J) (p : Four) := p.1 * coord i p
def N (j : J) (p u : Four) := mink (K j p) u • p - mink p u • K j p

lemma mink_dir (i : J) (p : Four) : mink (K i p) p = 0 := by
  simp [mink,K_apply,dot_scal,coord,mul_comm]
lemma mink_dir' (i : J) (p : Four) : mink p (K i p) = 0 := by
  simp only [mink,dot_swap p.2,mul_comm p.1]
  exact mink_dir i p

lemma N_null {p : Four} (hp : mink p p = 0) (j : J) : N j p p = 0 := by
  rw [N,mink_dir,hp,zero_smul,zero_smul,sub_zero]

set_option maxHeartbeats 1600000 in
lemma expansion (j : J) (p u : Four) :
    N j p u = ∑ i : J, (c i j p • K i u + d i p • R j i u) := by
  simp only [Fin.sum_univ_three,N,R_apply,K_apply,c,d]
  fin_cases j <;> ext <;>
    norm_num [mink,coord,dot,dir,delta,Fin.ext_iff] <;> ring

lemma coord_smooth (i : J) : ContDiff ℝ ∞ (coord i) := (lin i).contDiff
lemma c_smooth (i j : J) : ContDiff ℝ ∞ (c i j) :=
  ((coord_smooth i).mul (coord_smooth j)).sub ((contDiff_fst.pow 2).mul contDiff_const)

lemma d_smooth (i : J) : ContDiff ℝ ∞ (d i) := contDiff_fst.mul (coord_smooth i)

abbrev Field := Four →L[ℝ] Four
def X (A : Field) (f : Four → ℝ) (p : Four) : ℝ := fderiv ℝ f p (A p)

lemma X_mul (A : Field) {f g : Four → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Four) : X A (fun u => f u * g u) p = f p * X A g p + g p * X A f p := by
  have he := ((hf.differentiable (by simp) p).hasFDerivAt.fun_mul
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  unfold X
  rw [he]
  rfl

lemma coord_R (i j : J) (p : Four) :
    coord i (R j i p) = coord i p * delta i j - coord j p := by
  unfold R
  change dot _ ((K j (K i p)).2 - (K i (K j p)).2) = _
  rw [sub_eq_add_neg,dot_add',dot_neg'']
  change coord i (K j _) + -coord i (K i _) = _
  rw [coord_K,coord_K,K_time,K_time,show delta i i = 1 by simp [delta],mul_one,sub_eq_add_neg]

lemma X_d (i j : J) (p : Four) :
    X (R j i) (d i) p = p.1 * (coord i p * delta i j - coord j p) := by
  unfold d
  rw [X_mul _ contDiff_fst (coord_smooth i)]
  have h : HasFDerivAt (coord i) (lin i) p := (lin i).hasFDerivAt
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ Space3) p := hasFDerivAt_fst
  unfold X
  rw [h.fderiv,ht.fderiv]
  change p.1 * coord i (R j i p) + coord i p * (R j i p).1 = _
  rw [coord_R,R_apply]
  simp

lemma X_c (i j : J) (p : Four) :
    X (K i) (c i j) p = p.1 * (coord j p - coord i p * delta i j) := by
  have hi : HasFDerivAt (coord i) (lin i) p := (lin i).hasFDerivAt
  have hj : HasFDerivAt (coord j) (lin j) p := (lin j).hasFDerivAt
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ Space3) p := hasFDerivAt_fst
  have he := ((hi.fun_mul hj).fun_sub ((ht.fun_mul ht).mul_const (delta i j))).fderiv
  unfold X c
  simp only [pow_two,he]
  change coord i p * coord j (K i p) + coord j p * coord i (K i p) -
    delta i j * (p.1 * (K i p).1 + p.1 * (K i p).1) = _
  have hd : delta j i = delta i j := by simp [delta,eq_comm]
  rw [K_time,coord_K,coord_K,hd,show delta i i = 1 by simp [delta]]
  ring

theorem divergence (i j : J) (p : Four) :
    X (K i) (c i j) p + X (R j i) (d i) p = 0 := by
  rw [X_c,X_d]
  ring

/-- Real smooth compact tests for the infinitesimal identities. -/
structure Good (f : Four → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f : Four → ℝ}

lemma Good.times (hf : Good f) {g : Four → ℝ} (hg : ContDiff ℝ ∞ g) :
    Good (fun p => f p * g p) := ⟨hf.smooth.mul hg,hf.compact.mul_right⟩

lemma Good.act (hf : Good f) (A : Field) : Good (X A f) := by
  refine ⟨(hf.smooth.fderiv_right (by simp)).clm_apply A.contDiff,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hf.compact.fderiv ℝ)
  apply Subset.trans _ (subset_tsupport _)
  intro p hp he
  exact hp (by rw [X,he]; rfl)

lemma second (hf : Good f) (A B : Field) (p : Four) :
    X A (X B f) p = fderiv ℝ f p (B (A p)) +
      fderiv ℝ (fderiv ℝ f) p (A p) (B p) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  have h' := (h.differentiable (by simp) p).hasFDerivAt.clm_apply B.hasFDerivAt
  change fderiv ℝ (fun x => fderiv ℝ f x (B x)) p (A p) = _
  rw [h'.fderiv]
  rfl

lemma bracket (hf : Good f) (i j : J) (p : Four) :
    X (K i) (X (K j) f) p - X (K j) (X (K i) f) p = X (R j i) f p := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  have he := second_derivative_symmetric (fun x => (hf.smooth.differentiable (by simp) x).hasFDerivAt)
    (h.differentiable (by simp) p).hasFDerivAt (K i p) (K j p)
  rw [second hf,second hf,he,add_sub_add_right_eq_sub]
  change _ = fderiv ℝ f p (K j (K i p) - K i (K j p))
  rw [map_sub]

theorem cancellation (hf : Good f) (j : J) {p : Four} (hp : mink p p = 0) :
    (∑ i : J, (X (K i) (fun q => f q * c i j q) p +
      X (R j i) (fun q => f q * d i q) p)) = 0 := by
  have he := congrArg (fderiv ℝ f p) ((expansion j p p).symm.trans (N_null hp j))
  simp only [map_sum,map_add,_root_.map_smul,map_zero,smul_eq_mul] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [X_mul _ hf.smooth (c_smooth _ _),X_mul _ hf.smooth (d_smooth _)]
  have h := congrArg (fun a : ℝ => f p * a) (divergence i j p)
  dsimp only [X] at h ⊢
  linarith only [h]

end SpinGap.Pilot.Lie
