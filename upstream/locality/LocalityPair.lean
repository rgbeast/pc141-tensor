module

public import LocalityWeigh

@[expose] public section

/-! The emission, absorption and exchange parts of a tensor insertion
are pairings with three fixed rapid coefficients. -/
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

lemma bracket_out (m : ℝ) (hK : Rapid K) (hu : Good u) (hv : Good v) :
    bracket m u (createPair K v) = weigh m (produce m u v) K := by
  rw [createPair,bracket_emit m hu (pair_fast hK hv.quick),
    weigh_eq m (produce_rapid m hu hv) hK.growth]
  apply integral_congr_ae
  filter_upwards with k
  rw [bracket_create m (row_rapid hK k) (show Good (tailAt k u) from hu.head k) hv]
  rfl

lemma bracket_in (m : ℝ) (hK : Growth K) (hu : Good u) (hv : Good v) :
    bracket m u (destroyPair m K v) = weigh m (remove m u v) K := by
  rw [destroyPair,bracket_absorb m hu (pair_in_fast m hK hv.quick),
    weigh_eq m (remove_rapid m hu hv) hK]
  apply integral_congr_ae
  filter_upwards with k
  rw [bracket_destroy m (row_growth hK k) hu (hv.head k)]
  rfl

lemma bracket_mixed (m : ℝ) (hK : Growth K) (h : Mixed K) (hu : Good u) (hv : Good v) :
    bracket m u (exchange m K v) = weigh m (interchange m u v) K := by
  rw [exchange,bracket_emit m hu (h.fast m hv.quick),weigh_eq m (interchange_rapid m hu hv) hK]
  apply integral_congr_ae
  filter_upwards with k
  rw [bracket_destroy m (row_growth hK k) (show Good (tailAt k u) from hu.head k) hv]
  rfl

theorem bracket_tensor (m : ℝ) (i j : Ix) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f v) =
      (2:ℂ)⁻¹ * weigh m (produce m u v) (outgoing m i j f) +
      (2:ℂ)⁻¹ * weigh m (remove m u v) (incoming m i j f) +
      weigh m (interchange m u v) (scatter m i j f) := by
  have hc := (hv.createPair (outgoing_rapid m i j f)).scale (2:ℂ)⁻¹
  have hd := (hv.destroyPair m (incoming_rapid m i j f).growth).scale (2:ℂ)⁻¹
  unfold tensor
  rw [bracket_add m hu (hc.add hd) (hv.exchange m (scatter_mixed _ _ _ _)),
    bracket_add m hu hc hd,bracket_scale,bracket_scale,
    bracket_out m (outgoing_rapid _ _ _ _) hu hv,
    bracket_in m (incoming_rapid _ _ _ _).growth hu hv,
    bracket_mixed m (scatter_growth _ _ _ _) (scatter_mixed _ _ _ _) hu hv]

end SpinGap.Pilot.Locality
