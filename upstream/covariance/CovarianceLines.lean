module

public import CovarianceKernels

@[expose] public section

/-! Change variables at one outgoing or incoming line, allowing
finite superpositions of tensor components before taking the contraction. -/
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

abbrev send (m : ℝ) (g : Last.Proper) (l : Fock.Momenta) := l.map (rotate m g)

def Matches (m : ℝ) (g : Last.Proper) (u v : Fock.State) :=
  ∀ l, v (send m g l) = u l

lemma send_cons (m : ℝ) (g : Last.Proper) (k : Space3) (l : Fock.Momenta) :
    send m g (k :: l) = rotate m g k :: send m g l := rfl

lemma Matches.head (h : Matches m g u v) (k : Space3) :
    Matches m g (fun l => u (k::l)) (fun l => v (rotate m g k::l)) :=
  fun l => h (k::l)

lemma emit_map (m : ℝ) (g : Last.Proper) (A : Fock.Kernel) (l : Fock.Momenta) :
    emit A (send m g l) = emit (fun k r => A (rotate m g k) (send m g r)) l := by
  induction l generalizing A with
  | nil => rfl
  | cons k l ih => rw [send_cons,emit_cons,emit_cons,ih]; rfl

variable {X : Type} [Fintype X] (b : X → ℂ) (F : X → Fock.Kernel)

lemma emit_family (l : Fock.Momenta) :
    (∑ i, b i * emit (F i) l) = emit (fun k r => ∑ i, b i * F i k r) l := by
  induction l generalizing F with
  | nil => simp
  | cons k l ih =>
    simp only [emit_cons,mul_add,Finset.sum_add_distrib]
    rw [ih (fun i j r => F i j (k::r))]

lemma emit_frame (A : Fock.Kernel)
    (he : ∀ k l, (∑ i, b i * F i (rotate m g k) (send m g l)) = A k l) (l : Fock.Momenta) :
    (∑ i, b i * emit (F i) (send m g l)) = emit A l := by
  rw [emit_family,emit_map]
  exact emit_ext _ fun k r _ => he k r

lemma absorb_frame (hm : 0 < m) (A : Fock.Kernel)
    (he : ∀ k l, (∑ i, b i * F i (rotate m g k) (send m g l)) = A k l)
    (hi : ∀ i l, Integrable (fun k => F i k l) (σ m)) (l : Fock.Momenta) :
    (∑ i, b i * Fock.absorb m (F i) (send m g l)) = Fock.absorb m A l := by
  simp only [Fock.absorb,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i _).const_mul (b i)),← integral_rotate hm g]
  exact integral_congr_ae (ae_of_all _ fun k => he k l)

lemma field_match (hm : 0 < m) (h : Matches m g u v) (f : SpaceTest) :
    Matches m g (field m f u) (field m (test g f) v) := by
  intro l
  unfold field create destroy
  congr 1
  · rw [emit_map]
    apply emit_ext
    intro k r _
    rw [h r,scalar,scalar,← dual_point]
    rw [test,response_frame]
  rw [Fock.absorb,Fock.absorb,← integral_rotate hm g]
  apply integral_congr_ae
  filter_upwards with k
  rw [← send_cons,h,negative,negative,← dual_point,← map_neg,test,response_frame]

end SpinGap.Pilot.Covariance
