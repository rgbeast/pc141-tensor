module

public import CausalSeparation

@[expose] public section

/-! Algebra of creation and annihilation on the common domain.
Each insertion of a leading particle is kept explicit. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Causal
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open Covariance (four)
variable {m s t r a b : ℝ} {d : Axis} {k : Space3} {z : ℂ} {x : H4}
open Wightman
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}

def tailAt (k : Space3) (u : Fock.State) : Fock.State := fun l => u (k::l)

lemma create_cons (a : Space3 → ℂ) (u : Fock.State) (k : Space3) (l : Fock.Momenta) :
    create a u (k::l) = a k * u l + create a (tailAt k u) l := rfl

lemma create_add (a : Space3 → ℂ) (u v : Fock.State) (l : Fock.Momenta) :
    create a (fun r => u r + v r) l = create a u l + create a v l := by
  simp only [create,mul_add,emit_add]

lemma create_scale (a : Space3 → ℂ) (u : Fock.State) (c : ℂ) (l : Fock.Momenta) :
    create a (fun r => c * u r) l = c * create a u l := by
  simp only [create,mul_left_comm _ c,emit_scale]

lemma destroy_add (m : ℝ) (ha : Growth α) (hu : Quick u) (hv : Quick v) (l : Fock.Momenta) :
    destroy m α (fun r => u r + v r) l = destroy m α u l + destroy m α v l := by
  simp only [destroy,mul_add]
  exact absorb_add m (destroy_fast ha hu) (destroy_fast ha hv) l

lemma destroy_scale (m : ℝ) (a : Space3 → ℂ) (u : Fock.State) (c : ℂ) (l : Fock.Momenta) :
    destroy m a (fun r => c * u r) l = c * destroy m a u l := by
  simp only [destroy,mul_left_comm _ c,absorb_scale]

lemma tail_create (a : Space3 → ℂ) (u : Fock.State) (k : Space3) :
    tailAt k (create a u) = fun l => a k * u l + create a (tailAt k u) l := rfl

lemma tail_destroy (m : ℝ) (a : Space3 → ℂ) (hu : Symmetric u) (k : Space3) :
    tailAt k (destroy m a u) = destroy m a (tailAt k u) := by
  funext l
  apply integral_congr_ae
  filter_upwards with j
  change a j * u (j::k::l) = a j * u (k::j::l)
  rw [hu (.swap _ _ _)]

theorem commute_create (a b : Space3 → ℂ) (u : Fock.State) (l : Fock.Momenta) :
    create a (create b u) l = create b (create a u) l := by
  induction l generalizing u with
  | nil => rfl
  | cons k l ih =>
    rw [create_cons,create_cons,tail_create,tail_create,create_add,create_add,create_scale,
      create_scale,ih]
    ring

end SpinGap.Pilot.Causal
