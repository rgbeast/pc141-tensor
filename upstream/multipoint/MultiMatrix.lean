module

public import MultiMotion

@[expose] public section

/-! Closure of finite spectral matrix sums on the dense family of three-block tests. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Modulation (Test)
open Schwartz (S)
open TensorWightman.QFT.Wightman.System (sharp prepend)
variable {n m l : ℕ}
open Insertion Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {R : Resolution E} {ρ : P →L[ℝ] Four}
    {V W : Bool → SchwartzMap P ℂ →L[ℂ] ℂ} {slot : Bool → E → E}
    {F G : SchwartzMap P ℂ}

lemma matrix_add {α β : ℕ} (u v : Fin α → E) (x y : Fin β → E)
    (h : Bump) (b : Bool) :
    (∑ i, Insertion.matrix R (Fin.append u x i) (slot b (Fin.append v y i)) h) =
      (∑ i, Insertion.matrix R (u i) (slot b (v i)) h) +
      ∑ i, Insertion.matrix R (x i) (slot b (y i)) h := by
  rw [Fin.sum_univ_add]
  simp

lemma products_add (hf : F ∈ Products R ρ V slot) (hg : G ∈ Products R ρ V slot) :
    F+G ∈ Products R ρ V slot := by
  obtain ⟨a,u,v,hu⟩ := hf
  obtain ⟨b,x,y,hx⟩ := hg
  refine ⟨a+b,Fin.append u x,Fin.append v y,fun h c => ?_⟩
  rw [map_add,map_add,hu,hx,matrix_add]

lemma products_sum (hf : F ∈ Products R ρ V slot) (hg : F ∈ Products R ρ W slot) :
    F ∈ Products R ρ (fun b => V b + W b) slot := by
  obtain ⟨a,u,v,hu⟩ := hf
  obtain ⟨b,x,y,hx⟩ := hg
  refine ⟨a+b,Fin.append u x,Fin.append v y,fun h c => ?_⟩
  rw [add_apply,hu,hx,matrix_add]

lemma single_product {A : Action E} (hd : Diagonalizes A R) (hm : ∀ v, Measurable (R.ψ v))
    (ht : ∃ u v : E, ∀ b a, V b (oscillate ρ F a) = ⟪u,A.T (dual a) (slot b v)⟫_ℂ) :
    F ∈ Products R ρ V slot := by
  obtain ⟨u,v,ht⟩ := ht
  refine ⟨1,fun _ => u,fun _ => v,fun h b => ?_⟩
  rw [Fin.sum_univ_one]
  exact filter_matrix hd hm _ _ _ (ht b) _

open Wightman.System (triple leftGap rightGap)

def Fits (R : Resolution E) (ρ : Sides n m →L[ℝ] Four) (V : Bool → Kernel n m)
    (slot : Bool → E → E) : Prop :=
  ∀ (f : Fin n → Test) (h : Test) (g : Fin m → Test), triple f h g ∈ Products R ρ V slot

variable {σ : Sides n m →L[ℝ] Four} {T U : Bool → Kernel n m}

lemma Fits.dense (h : Fits R σ T slot) : Dense (Products R σ T slot) := by
  apply (products_dense n m).mono
  intro F hF
  suffices ∀ z : ℂ, z • F ∈ Products R σ T slot by simpa using! this 1
  refine SpinGap.span_induction (R := ℂ)
    (p := fun w => ∀ z : ℂ, z • w ∈ Products R σ T slot) hF ?_ ?_ ?_ ?_
  · rintro _ ⟨f,k,g,rfl⟩ z
    have he : z • three (Lists.elementary f) k (Lists.elementary g) = triple f (z • k) g := by
      apply SchwartzMap.ext
      intro q
      rw [smul_apply,three_apply,triple,three_apply,smul_apply]
      simp [mul_assoc]
    rw [he]
    exact h _ _ _
  · intro z
    rw [smul_zero]
    exact ⟨0,0,0,fun k b => by simp⟩
  · intro x y hx hy z
    rw [smul_add]
    exact products_add (hx z) (hy z)
  · intro c x hx z
    rw [smul_smul]
    exact hx _

lemma Fits.plus (h : Fits R σ T slot) (k : Fits R σ U slot) :
    Fits R σ (fun i => T i + U i) slot :=
  fun _ _ _ => products_sum (h _ _ _) (k _ _ _)

structure MiddleMap (n m : ℕ) where
  L : Joint n m →L[ℂ] Joint n m
  test : ∀ k : Test, ∃ h : Test, ∀ f g, L (triple f k g) = triple f h g
  commute : ∀ (ρ : Sides n m →L[ℝ] Four) (h : Bump) (F : Joint n m),
    L (h.apply ρ F) = h.apply ρ (L F)

lemma Fits.pre (h : Fits R σ T slot) (B : MiddleMap n m) :
    Fits R σ (fun i => (T i).comp B.L) slot := by
  intro f k g
  obtain ⟨k',hk⟩ := B.test k
  obtain ⟨r,u,v,ht⟩ := h f k' g
  refine ⟨r,u,v,fun w b => ?_⟩
  rw [ContinuousLinearMap.comp_apply,B.commute,hk,ht]

abbrev Blocks (n m : ℕ) := Bool → Bool → Kernel n m

structure Admits (R : Resolution E) (o : Vacuum.State E) (K : Blocks (n+1) (m+1)) : Prop where
  left : ∀ c, Fits R (leftGap 0 _) (fun b => K b c) o.slot
  right : ∀ b, Fits R (rightGap _ 0) (K b) o.slot
  insideL : ∀ b c k, Fits R (leftGap k _) (fun _ => K b c) (fun _ v => v)
  insideR : ∀ b c k, Fits R (rightGap _ k) (fun _ => K b c) (fun _ v => v)

variable {o : Vacuum.State E} {K H : Blocks (n+1) (m+1)}

lemma Admits.plus (h : Admits R o K) (g : Admits R o H) : Admits R o (K + H) where
  left c := (h.left c).plus (g.left c)
  right b := (h.right b).plus (g.right b)
  insideL b c k := (h.insideL b c k).plus (g.insideL b c k)
  insideR b c k := (h.insideR b c k).plus (g.insideR b c k)

def pre (B : MiddleMap n m) (K : Blocks n m) : Blocks n m := fun b c => (K b c).comp B.L

lemma Admits.pre (h : Admits R o K) (B : MiddleMap (n+1) (m+1)) :
    Admits R o (Multi.pre B K) where
  left c := (h.left c).pre B
  right b := (h.right b).pre B
  insideL b c k := (h.insideL b c k).pre B
  insideR b c k := (h.insideR b c k).pre B

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.System
open Profile Tube Multi
open Modulation (Test)
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Schwartz (S)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n m l : ℕ}
variable (A : StressTensor W)
lemma measurable_wave (v : E) : Measurable (A.input.R.ψ v) :=
  d.spectral.P.cyclic.some.measurable_ψ v

theorem flagged_admits (hw : W.Fixed) (i : Fin (n+1) → L) (a : L) (j : Fin (m+1) → L) :
    Admits A.input.R d.o (W.flagged i a j) where
  left c f h g := single_product A.input.diagonal (measurable_wave A)
    (left_adjacent a j h g hw c i f)
  right b f h g := single_product A.input.diagonal (measurable_wave A)
    (right_adjacent i a f h hw b j g)
  insideL b c k f h g := by
    obtain ⟨u,v,hv⟩ := left_motion i a j f h g hw b c k
    exact single_product A.input.diagonal (measurable_wave A) ⟨u,v,fun _ => hv⟩
  insideR b c k f h g := by
    obtain ⟨u,v,hv⟩ := right_motion i a j f h g hw b c k
    exact single_product A.input.diagonal (measurable_wave A) ⟨u,v,fun _ => hv⟩

end SpinGap.Pilot.Wightman.System
