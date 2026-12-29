module

public import ShellEquations

@[expose] public section

/-! A compactly supported differential relation extends to every
Schwartz slot by the countable dense tests. Clustering is unnecessary. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}
open Cluster
variable {I : Type} [Fintype I]

theorem all_slots (h : Basic W R) (a : I → L) (D : I → SpaceTest →L[ℂ] SpaceTest)
    (c : I → ℂ) (hc : ∀ i (g : SpaceTest), HasCompactSupport ⇑g → HasCompactSupport ⇑(D i g))
    (hz : ∀ f, squareTest W (equation a D f) c = 0)
    (g : SpaceTest) (l r : Words L) :
    ∑ i, c i * W.W (l ++ (a i,D i g)::r) = 0 := by
  let F : SpaceTest →L[ℂ] ℂ := ∑ i, c i • (W.slot l r (a i)).comp (D i)
  have he (f : SpaceTest) : F f = ∑ i, c i * W.W (l ++ (a i,D i f)::r) := by
    simp only [F,sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply,W.at_slot,smul_eq_mul]
  rw [← he]
  apply samples_determine 0 F _ g
  intro f hf
  have hp (i : I) : Compact (equation a D f i) := by
    rw [equation,compact_cons]
    exact ⟨hc i f (samples_shape hf).1,by simp [Compact]⟩
  rw [he]
  simpa only [Reeh.matrix,equation,List.append_assoc,List.cons_append,List.nil_append] using!
    ((as_spectrum h.system).square_test h.locality hp).mp (hz f) l r

theorem TensorForm.symmetric_words (t : TensorForm W m T) (hm : 0 < m) (h : Basic W R)
    (i j : Ix) (g : SpaceTest) (l r : Words L) :
    W.W (l ++ (T i j,g)::r) = W.W (l ++ (T j i,g)::r) := by
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.vecHead,
    ContinuousLinearMap.id_apply,one_mul,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] using
    all_slots h ![T i j,T j i] (fun _ => ContinuousLinearMap.id ℂ SpaceTest)
      ![(1:ℂ),-1] (fun _ _ hg => hg) (fun f => t.symmetric hm f i j) g l r

theorem TensorForm.conserved_words (t : TensorForm W m T) (h : Basic W R)
    (j : Ix) (g : SpaceTest) (l r : Words L) :
    ∑ i, (Polarization.sign i : ℂ) * W.W (l ++ (T i j,partialLast i g)::r) = 0 :=
  all_slots h (fun i => T i j) partialLast _ (fun i _ => compact_partial i)
    (fun f => t.conserved f j) g l r

def TensorForm.stress (A : Current W R) (t : TensorForm W m A.T) (hm : 0 < m)
    (h : Basic W R) : TensorData W R where
  T := A.T
  real := A.real
  boostLaw := A.boostLaw
  symmetry := fun i j f _ => t.symmetric_words hm h i j f
  divergence := fun j f _ => t.conserved_words h j f

end SpinGap.Pilot.Shell
