module

public import FockVertex

@[expose] public section

/-! The free scalar and the normally ordered stress tensor as operators
on a common symmetric domain. The normalization counts unordered pairs. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

open FreeScalar
open Reeh (response)
open Corr (SpaceTest)
open Flux (Ix)
variable {f g : SpaceTest} {i j : Ix}

def negative (m : ℝ) (f : SpaceTest) (k : Space3) := response (-(point m k)) f

def field (m : ℝ) (f : SpaceTest) (u : State) (l : Momenta) :=
  create (scalar m f) u l + destroy m (negative m f) u l

def tensor (m : ℝ) (i j : Ix) (f : SpaceTest) (u : State) (l : Momenta) :=
  (2:ℂ)⁻¹ * createPair (outgoing m i j f) u l +
  (2:ℂ)⁻¹ * destroyPair m (incoming m i j f) u l +
  exchange m (scatter m i j f) u l

lemma negative_star (m : ℝ) (f : SpaceTest) :
    (fun k => conj (negative m f k)) = scalar m (Corr.adj f) := by
  funext k
  rw [scalar,response_adj,negative]

lemma scalar_star (m : ℝ) (f : SpaceTest) :
    (fun k => conj (scalar m f k)) = negative m (Corr.adj f) := by
  funext k
  rw [negative,response_adj,neg_neg,scalar]

lemma negative_rapid (m : ℝ) (f : SpaceTest) : Rapid (negative m f) := by
  have h := (scalar_rapid m (Corr.adj f)).conjugate
  simpa only [scalar,response_adj,starRingEnd_self_apply,negative] using! h

theorem Good.field (hu : Good u) (m : ℝ) (f : SpaceTest) : Good (Fock.field m f u) :=
  (hu.create (scalar_rapid m f)).add (hu.destroy m (negative_rapid m f).growth)

theorem Good.tensor (hu : Good u) (m : ℝ) (i j : Ix) (f : SpaceTest) :
    Good (Fock.tensor m i j f u) :=
  (((hu.createPair (outgoing_rapid m i j f)).scale _).add
    ((hu.destroyPair m (incoming_rapid m i j f).growth).scale _)).add
      (hu.exchange m (scatter_mixed m i j f))

lemma bracket_scale_left (m : ℝ) (u v : State) (c : ℂ) :
    bracket m (fun l => c * u l) v = conj c * bracket m u v := by
  rw [← bracket_hermitian,bracket_scale,map_mul,bracket_hermitian]

lemma bracket_add_left {w : State} (m : ℝ) (hu : Good u) (hv : Good v) (hw : Good w) :
    bracket m (fun l => u l + v l) w = bracket m u w + bracket m v w := by
  rw [← bracket_hermitian,bracket_add m hw hu hv,map_add,bracket_hermitian,bracket_hermitian]

theorem adjoint_field (m : ℝ) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (field m f v) = bracket m (field m (Corr.adj f) u) v := by
  unfold field
  rw [bracket_add m hu (hv.create (scalar_rapid m f)) (hv.destroy m (negative_rapid m f).growth),
    bracket_add_left m (hu.create (scalar_rapid m _)) (hu.destroy m (negative_rapid m _).growth) hv,
    adjoint_create m (scalar_rapid m f) hu hv,adjoint_destroy m (negative_rapid m f) hu hv,
    scalar_star,negative_star,add_comm]

theorem adjoint_tensor (m : ℝ) (i j : Ix) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f v) = bracket m (tensor m i j (Corr.adj f) u) v := by
  have hc := (hv.createPair (outgoing_rapid m i j f)).scale (2:ℂ)⁻¹
  have hd := (hv.destroyPair m (incoming_rapid m i j f).growth).scale (2:ℂ)⁻¹
  have ha := (hu.createPair (outgoing_rapid m i j (Corr.adj f))).scale (2:ℂ)⁻¹
  have hb := (hu.destroyPair m (incoming_rapid m i j (Corr.adj f)).growth).scale (2:ℂ)⁻¹
  have he : Mixed (reflected (scatter m i j f)) := by rw [scatter_star]; exact scatter_mixed _ _ _ _
  unfold tensor
  rw [bracket_add m hu (hc.add hd) (hv.exchange m (scatter_mixed _ _ _ _)),
    bracket_add_left m (ha.add hb) (hu.exchange m (scatter_mixed _ _ _ _)) hv,
    bracket_add m hu hc hd,bracket_add_left m ha hb hv,
    bracket_scale,bracket_scale,bracket_scale_left,bracket_scale_left,
    adjoint_pair m (outgoing_rapid m i j f) hu hv,adjoint_pair_in m (incoming_rapid m i j f) hu hv,
    adjoint_exchange m (scatter_mixed m i j f) he hu hv,
    scatter_star,outgoing_star,incoming_star]
  simp only [map_inv₀,map_ofNat]
  ring

end SpinGap.Pilot.Fock
