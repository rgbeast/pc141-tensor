module

public import LocalityCommutation

@[expose] public section

/-! First apply the local product argument with the second field scalar,
then with the second field a stress component. Extend by label linearity. -/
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

theorem stress_scalar (hm : 0 < m) (hg : HasCompactSupport ⇑g) (hs : Separate f g)
    (i j : Ix) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f (field m g v)) =
      bracket m u (field m g (tensor m i j f v)) :=
  commute_stress (scalar_commutes hm hg) hg hs i j hu hv

theorem all_commute (hm : 0 < m) (hg : HasCompactSupport ⇑g) (c : Channel) :
    Commutes m c g := by
  rcases c with _|⟨i,j⟩
  · exact scalar_commutes hm hg
  intro a ha hs u v hu hv
  exact (stress_scalar hm ha (separate_symm hs) i j hu hv).symm

theorem stress_stress (hm : 0 < m) (hg : HasCompactSupport ⇑g) (hs : Separate f g)
    (i j p q : Ix) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f (tensor m p q g v)) =
      bracket m u (tensor m p q g (tensor m i j f v)) :=
  commute_stress (all_commute hm hg (some (p,q))) hg hs i j hu hv

theorem channel_local (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (c d : Channel) (hu : Good u) (hv : Good v) :
    bracket m u (channel m c f (channel m d g v)) =
      bracket m u (channel m d g (channel m c f v)) := by
  rcases c with _|⟨i,j⟩
  · exact all_commute hm hg d f hf hs _ _ hu hv
  exact commute_stress (all_commute hm hg d) hg hs i j hu hv

lemma expand (m : ℝ) (a : Label) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (act m a f v) = ∑ c, a c * bracket m u (channel m c f v) := by
  unfold act
  rw [bracket_sum m _ hu (fun c => (hv.channel m c f).scale (a c))]
  simp only [bracket_scale]

lemma double (m : ℝ) (a b : Label) (f g : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (act m a f (act m b g v)) =
      ∑ c, ∑ d, a c * (b d * bracket m u (channel m c f (channel m d g v))) := by
  rw [expand m a f hu (hv.act _ _ _)]
  apply Finset.sum_congr rfl
  intro c _
  rw [channel_adjoint m c f hu (hv.act _ _ _),expand m b g (hu.channel _ _ _) hv,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [channel_adjoint m c f hu (hv.channel _ _ _)]

theorem act_local (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (a b : Label) (hu : Good u) (hv : Good v) :
    bracket m u (act m a f (act m b g v)) = bracket m u (act m b g (act m a f v)) := by
  rw [double m a b f g hu hv,double m b a g f hu hv,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  rw [channel_local hm hf hg hs c d hu hv,mul_left_comm]

theorem locality (hm : 0 < m) : (Fock.data m).Local := by
  intro a b f g hf hg hs p q
  change Fock.value m _ = Fock.value m _
  rw [matrix_entry,matrix_entry,Fock.vector,Fock.vector]
  exact act_local hm hf hg hs _ _ (vector_good _ _) (vector_good _ _)

end SpinGap.Pilot.Locality
