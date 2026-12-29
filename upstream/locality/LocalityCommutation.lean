module

public import LocalityAgreement

@[expose] public section

/-! Commuting a fixed insertion through two scalar fields and their
vacuum subtraction. Both transfers use the actual domain adjoint. -/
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
variable {c d : Channel}

def Commutes (m : ℝ) (c : Channel) (g : SpaceTest) :=
  ∀ a : SpaceTest, HasCompactSupport ⇑a → Separate a g →
    ∀ u v : Fock.State, Good u → Good v →
      bracket m u (field m a (channel m c g v)) = bracket m u (channel m c g (field m a v))

lemma scalar_commutes (hm : 0 < m) (hg : HasCompactSupport ⇑g) :
    Commutes m none g := by
  intro a ha hs u v _ hv
  rw [channel,field_local hm ha hg hs hv]

lemma normal_bracket (m : ℝ) (a b : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (normal m a b v) = bracket m u (field m a (field m b v)) -
      contraction m a b * bracket m u v := by
  have he := funext (ordered m a b hv)
  rw [he,bracket_add m hu (normal_good m a b hv) (hv.scale _),
    bracket_scale,add_sub_cancel_right]

theorem commute_products (h : Commutes m c g) (hu : Good u) (hv : Good v) :
    ProductsAgree m g u (channel m c g v) (channel m c (Corr.adj g) u) v := by
  intro a b ha hb ea eb
  rw [normal_bracket m a b hu (hv.channel _ _ _),
    normal_bracket m a b (hu.channel _ _ _) hv,channel_adjoint m c g hu hv]
  congr 1
  rw [← channel_adjoint m c g hu ((hv.field _ _).field _ _),
    ← h a ha ea u _ hu (hv.field _ _),
    adjoint_field m a hu ((hv.channel _ _ _).field _ _),
    adjoint_field m a hu ((hv.field _ _).channel _ _ _)]
  exact h b hb eb _ _ (hu.field _ _) hv

theorem commute_stress (h : Commutes m c g) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (i j : Ix) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f (channel m c g v)) =
      bracket m u (channel m c g (tensor m i j f v)) := by
  rw [channel_adjoint m c g hu (hv.tensor _ _ _ _)]
  exact stress_agrees ⟨hu,hv.channel _ _ _,hu.channel _ _ _,hv⟩
    (commute_products h hu hv) hg hs i j

end SpinGap.Pilot.Locality
