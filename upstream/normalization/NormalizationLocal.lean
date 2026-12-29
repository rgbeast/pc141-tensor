module

public import NormalizationOptimal

@[expose] public section

/-! A compact probe in any prescribed open patch. One scalar field with
this fixed smear witnesses each nonzero allowed momentum as the mass varies. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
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
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Wightman.FieldsOn
open Covariance (labels generators current multiplet)
open Diagonal
variable {D : ℝ} {B : Label} {J : Finset Label}

variable {S U : Set H4} {X : Theory} {b : ℝ} {w : H4}

def Sees (f : SpaceTest) := ∀ p, response p f ≠ 0

theorem local_probe (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ f : SpaceTest, Inside U f ∧ Sees f := by
  obtain ⟨z,hz⟩ := hne
  have hv : (fun y : H4 => y+z) ⁻¹' U ∈ 𝓝 (0:H4) :=
    (hu.preimage (continuous_id.add continuous_const)).mem_nhds (by simpa)
  obtain ⟨g,hg⟩ := Reeh.wave_test hv
  refine ⟨shiftTest z g,⟨Cluster.shift_compact _ hg.inside.1,fun y hy => ?_⟩,fun p => ?_⟩
  · have h : y-z+z ∈ U := hg.inside.2 (Cluster.shift_support _ _ hy)
    rwa [sub_add_cancel] at h
  rw [Reeh.response_shift]
  apply mul_ne_zero
  · exact norm_pos_iff.mp (by rw [wave_norm]; exact one_pos)
  · exact fun h => (hg.positive p).ne' (congrArg Complex.re h)

def scalarTest (m : ℝ) (f : SpaceTest) := (Fock.data m).coefficient [(φ,f)] [(φ,f)]

lemma scalarTest_eq (m : ℝ) (f : SpaceTest) :
    scalarTest m f = charFun ((Shell.weighted (σ m) (scalar m f)).map (point m)) := by
  funext z
  change (Fock.data m).kernel [(φ,f)] [(φ,shiftTest z f)] = _
  rw [scalar_form,weighted_char (scalar_rapid m f).cont (point_cont m)]
  exact congrArg (gram _ (scalar m f)) (funext (scalar_shift _ _ _))

theorem sees_point (hm : 0 < m) (hf : Sees f) (hs : IsOpen S)
    (hw : w ∈ S) (ht : 0 ≤ w 3) (he : Last.square w = m^2) :
    ¬ SpectralZero (scalarTest m f) S := by
  have : (σ m).IsOpenPosMeasure := ⟨fun _ => shell_open hm⟩
  have := (scalar_rapid m f).finite (σ m)
  rw [scalarTest_eq,Dynamics.char_zero_iff hs]
  apply Dynamics.active_weight (scalar_rapid m f).cont (point_cont m) hs
    (x := xyz w) (by rwa [Dynamics.one_split ht he])
  exact hf _

theorem sharp_local (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ f : SpaceTest, Inside U f ∧ ∀ D : ℝ, 0 < D → ∀ p ∈ allowed D, p ≠ 0 →
      ∃ m : ℝ, ∃ hm : 0 < m, (Theory.free hm).Passes D ∧
        ∀ S : Set H4, IsOpen S → p ∈ S → ¬ SpectralZero (scalarTest m f) S := by
  obtain ⟨f,hi,hf⟩ := local_probe hu hne
  refine ⟨f,hi,fun D hD p hp hn => ?_⟩
  obtain ⟨m,hm,hd,hs⟩ := on_shell hD hp
  obtain ⟨ht,he⟩ := hs.resolve_left hn
  exact ⟨m,hm,hd,fun _ h h' => sees_point hm hf h h' ht he⟩

end SpinGap.Pilot.Normalization
