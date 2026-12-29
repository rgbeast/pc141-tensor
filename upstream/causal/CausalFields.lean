module

public import CausalRelations

@[expose] public section

/-! The scalar field commutator on the full finite-particle domain.
The four normally ordered terms are retained for local tensor products. -/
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

def normal (m : ℝ) (f g : SpaceTest) (u : Fock.State) (l : Fock.Momenta) :=
  create (scalar m f) (create (scalar m g) u) l +
    destroy m (negative m f) (destroy m (negative m g) u) l +
    create (scalar m f) (destroy m (negative m g) u) l +
    create (scalar m g) (destroy m (negative m f) u) l

theorem ordered (m : ℝ) (f g : SpaceTest) (hu : Good u) (l : Fock.Momenta) :
    field m f (field m g u) l = normal m f g u l + contraction m f g * u l := by
  unfold field
  rw [create_add,destroy_add m (negative_rapid _ _).growth (hu.create (scalar_rapid m g)).quick
    (hu.destroy m (negative_rapid m g).growth).quick,normal_order m (negative_rapid _ _).growth
      (scalar_rapid _ _) hu,normal,contraction]
  ring

theorem normal_swap (m : ℝ) (f g : SpaceTest) (hu : Good u) :
    normal m f g u = normal m g f u := by
  funext l
  unfold normal
  rw [commute_create,commute_destroy m (negative_rapid _ _).growth (negative_rapid _ _).growth hu]
  ring

theorem field_commutator (m : ℝ) (f g : SpaceTest) (hu : Good u) (l : Fock.Momenta) :
    field m f (field m g u) l - field m g (field m f u) l =
      (contraction m f g - contraction m g f) * u l := by
  rw [ordered m f g hu,ordered m g f hu,normal_swap m f g hu]
  ring

theorem field_local (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (hu : Good u) :
    field m f (field m g u) = field m g (field m f u) := by
  funext l
  rw [← sub_eq_zero,field_commutator m f g hu,crossing_symmetry hm hf hg hs,sub_self,zero_mul]

theorem scalar_local (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (l r : Words Label) :
    (Fock.data m).W (l ++ (φ,f) :: (φ,g) :: r) =
    (Fock.data m).W (l ++ (φ,g) :: (φ,f) :: r) := by
  change Fock.value m _ = Fock.value m _
  rw [matrix_entry,matrix_entry,Fock.vector,Fock.vector]
  simp only [φ,act_basis,channel,field_local hm hf hg hs (vector_good m r)]

end SpinGap.Pilot.Causal
