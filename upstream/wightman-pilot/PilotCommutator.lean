module

public import PilotRealTest

@[expose] public section

/-! From microcausality for separated spacetime smearings to the
real-time relative-coordinate identity. Both terms use the same
shrinking bump. Dominated convergence only uses the tempered bounds
on the mixed spectral measures. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}
open Tensor (transform Spacelike)

variable {F : PVM.Family s.P} {D G : Test →L[ℂ] E}

/-- Weak point limit tested against the other field. No vector at a
point on the real boundary is presumed to exist. -/
theorem limit_pair (H : Finite F D G) (hd : Intertwines s.A D) (hg : Intertwines s.A G)
    {u v : ℕ → Test} {m : ℕ → Four → ℂ} (k : RawTest 1)
    (hm : ∀ n, Measurable (m n)) (hb : ∀ n p, ‖m n p‖ ≤ 1)
    (ht : ∀ p, Tendsto (fun n => m n p) atTop (𝓝 1))
    (he : ∀ n p, conj (u n p) * v n p = m n p * k (down p)) :
    Tendsto (fun n => ⟪D (u n),G (v n)⟫_ℂ) atTop (𝓝 (W H k)) := by
  let L (n : ℕ) (x : F.X) := m n (F.momentum x) * part F D G k x
  have hv (n : ℕ) : ⟪D (u n),G (v n)⟫_ℂ = ∫ x, L n x ∂F.measure := by
    rw [F.pair]
    apply integral_congr_ae
    filter_upwards [F.value s.coefficients s.positive hd (u n),
      F.value s.coefficients s.positive hg (v n)] with x hx hy
    rw [hx,hy]
    change ⟪u n (F.momentum x) • F.amplitude D x,v n (F.momentum x) • F.amplitude G x⟫_ℂ = _
    rw [inner_smul_left,inner_smul_right,← mul_assoc,he,mul_assoc]
    rfl
  simp only [hv]
  apply tendsto_integral_of_dominated_convergence (F := L) (f := part F D G k)
    (fun x => ‖part F D G k x‖) _ (integrate H k).norm
  · intro n
    filter_upwards with x
    dsimp only [L]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _ _)
  · filter_upwards with x
    simpa only [one_mul] using! (ht (F.momentum x)).mul_const (part F D G k x)
  · intro n
    exact (((hm n).comp F.measurable).mul (part_meas F D G k)).aestronglyMeasurable

namespace Vectors

variable (V : Vectors s I)

def value (i : I) (φ : SpaceTest) := V.D i (forward φ)

/-- For Hermitian bosonic components this follows by applying the
smeared adjoint twice and commuting the two fields on the vacuum. -/
def SpacelikeComm : Prop := ∀ i j f g, Separated f g →
    ⟪V.value i (adj f),V.value j g⟫_ℂ = ⟪V.value j (adj g),V.value i f⟫_ℂ

lemma limit_left (i j : I) (φ : SpaceTest) :
    Tendsto (fun n => ⟪V.value i (adj (δ n)),V.value j φ⟫_ℂ) atTop
      (𝓝 (V.kernel i j (transform false φ))) := by
  apply limit_pair (s := s) (F := s.P.cyclic.some) _
    (V.cov i) (V.cov j) (v := fun _ => forward φ) (u := fun n => forward (adj (δ n)))
    (m := fun n p => conj (forward (δ n) p)) (transform false φ)
  · intro n
    exact (Complex.continuous_conj.comp (forward (δ n)).continuous).measurable
  · intro n p
    rw [RCLike.norm_conj]
    exact δ_bound _ _
  · intro p
    simpa using! (Complex.continuous_conj.tendsto _).comp (δ_limit p)
  · intro n p
    rw [δ_real]
    rfl

lemma limit_right (i j : I) (φ : SpaceTest) :
    Tendsto (fun n => ⟪V.value j (adj φ),V.value i (δ n)⟫_ℂ) atTop
      (𝓝 (V.kernel j i (transform true φ))) := by
  apply limit_pair (s := s) (F := s.P.cyclic.some) _
    (V.cov j) (V.cov i) (v := fun n => forward (δ n)) (u := fun _ => forward (adj φ))
    (m := fun n => forward (δ n)) (transform true φ)
  · intro n
    exact (forward (δ n)).continuous.measurable
  · exact δ_bound
  · exact δ_limit
  · intro n p
    rw [forward_adj,mul_comm]

lemma compact_comm (h : V.SpacelikeComm) (i j : I) (φ : SpaceTest)
    (hc : HasCompactSupport ⇑φ) (hφ : ∀ v ∈ tsupport φ, Spacelike v) :
    V.kernel i j (transform false φ) = V.kernel j i (transform true φ) := by
  refine tendsto_nhds_unique_of_eventuallyEq (V.limit_left i j φ) (V.limit_right i j φ) ?_
  filter_upwards [δ_sep hc hφ] with n hn
  exact h i j _ _ hn

theorem locality (h : V.SpacelikeComm) (i j : I) (φ : SpaceTest)
    (hφ : ∀ v ∈ tsupport φ, Spacelike v) :
    V.kernel i j (transform false φ) = V.kernel j i (transform true φ) := by
  let L := (V.kernel i j).comp (Fourier false) - (V.kernel j i).comp (Fourier true)
  have hh : Carriers.OnCompact {v | Spacelike v}ᶜ L := by
    intro f hf hz
    apply sub_eq_zero.mpr
    apply V.compact_comm h i j f hf
    intro v hv
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz v hn)) hv
  have he := germ_eq hh open_space.isClosed_compl (f := φ) (g := 0) (fun v hv =>
    notMem_tsupport_iff_eventuallyEq.mp (fun hx => hv (hφ v hx)))
  rw [map_zero] at he
  exact sub_eq_zero.mp he

variable {V}
theorem build (V : Vectors s (Index r)) (h : V.Boosts) (l : V.SpacelikeComm) :
    Fields.Inputs V.kernel :=
  V.inputs h (V.locality l)

end Vectors
end SpinGap.Pilot.Corr
