module

public import LocalityPair

@[expose] public section

/-! Evaluation of the four terms in a normally ordered scalar product.
No coincident-point operator is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Locality
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Reeh (response response_apply response_bound response_continuous response_shift)
variable {B C : Pair → ℂ}

def outer (a b : Space3 → ℂ) (z : Pair) := a z.1 * b z.2

lemma outer_growth (ha : Growth α) (hb : Growth β) : Growth (outer α β) :=
  (ha.comp continuous_fst norm_fst_le).mul (hb.comp continuous_snd norm_snd_le)

lemma read_cc (m : ℝ) (ha : Rapid α) (hb : Rapid β) (hu : Good u) (hv : Good v) :
    bracket m u (create α (create β v)) = weigh m (produce m u v) (outer α β) := by
  rw [bracket_create m ha hu (hv.create hb),weigh_eq m (produce_rapid m hu hv) (outer_growth ha.growth hb.growth)]
  apply integral_congr_ae
  filter_upwards with k
  rw [bracket_create m hb (show Good (tailAt k u) from hu.head k) hv,← integral_const_mul]
  simp only [outer,produce,mul_assoc]

lemma read_dd (m : ℝ) (ha : Rapid α) (hb : Rapid β) (hu : Good u) (hv : Good v) :
    bracket m u (destroy m α (destroy m β v)) = weigh m (remove m u v) (outer α β) := by
  rw [bracket_destroy m ha.growth hu (hv.destroy m hb.growth),
    weigh_eq m (remove_rapid m hu hv) (outer_growth ha.growth hb.growth)]
  apply integral_congr_ae
  filter_upwards with k
  rw [tail_destroy m _ hv.symm,bracket_destroy m hb.growth hu (show Good (tailAt k v) from hv.head k),← integral_const_mul]
  simp only [outer,remove,mul_assoc]

lemma read_cd (m : ℝ) (ha : Rapid α) (hb : Rapid β) (hu : Good u) (hv : Good v) :
    bracket m u (create α (destroy m β v)) = weigh m (interchange m u v) (outer α β) := by
  rw [bracket_create m ha hu (hv.destroy m hb.growth),
    weigh_eq m (interchange_rapid m hu hv) (outer_growth ha.growth hb.growth)]
  apply integral_congr_ae
  filter_upwards with k
  rw [bracket_destroy m hb.growth (show Good (tailAt k u) from hu.head k) hv,← integral_const_mul]
  simp only [outer,interchange,mul_assoc]

lemma normal_good (m : ℝ) (f g : SpaceTest) (hv : Good v) : Good (normal m f g v) :=
  ((((hv.create (scalar_rapid m g)).create (scalar_rapid m f)).add
    ((hv.destroy m (negative_rapid m g).growth).destroy m (negative_rapid m f).growth)).add
      ((hv.destroy m (negative_rapid m g).growth).create (scalar_rapid m f))).add
        ((hv.destroy m (negative_rapid m f).growth).create (scalar_rapid m g))

theorem read_normal (m : ℝ) (f g : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (normal m f g v) =
      weigh m (produce m u v) (outer (scalar m f) (scalar m g)) +
      weigh m (remove m u v) (outer (negative m f) (negative m g)) +
      weigh m (interchange m u v) (outer (scalar m f) (negative m g)) +
      weigh m (interchange m u v) (outer (scalar m g) (negative m f)) := by
  have h₁ := (hv.create (scalar_rapid m g)).create (scalar_rapid m f)
  have h₂ := (hv.destroy m (negative_rapid m g).growth).destroy m (negative_rapid m f).growth
  have h₃ := (hv.destroy m (negative_rapid m g).growth).create (scalar_rapid m f)
  have h₄ := (hv.destroy m (negative_rapid m f).growth).create (scalar_rapid m g)
  unfold normal
  rw [bracket_add m hu ((h₁.add h₂).add h₃) h₄,bracket_add m hu (h₁.add h₂) h₃,
    bracket_add m hu h₁ h₂,read_cc m (scalar_rapid _ _) (scalar_rapid _ _) hu hv,
    read_dd m (negative_rapid _ _) (negative_rapid _ _) hu hv,
    read_cd m (scalar_rapid _ _) (negative_rapid _ _) hu hv,
    read_cd m (scalar_rapid _ _) (negative_rapid _ _) hu hv]

end SpinGap.Pilot.Locality
