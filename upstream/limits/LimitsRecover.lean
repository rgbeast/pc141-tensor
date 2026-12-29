module

public import LimitsCut

@[expose] public section

/-! One local open region of words suffices for every connected
exclusion after the forward spectrum condition has been verified. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
open Criterion Cluster
variable {S : Set H4} {f g : SpaceTest} {p q : Words L}
open Reeh Wightman.FieldsOn
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {D : ℝ} {G : Set L} {U : Set H4} {N : ℕ}

variable (s : WordSystem M V)
include s

theorem patch_connected (hs : IsOpen S) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    (∀ p ∈ selected G U N, SpectralZero (connected W p) S) ↔
    (∀ p, SpectralZero (connected W p) S) := by
  refine ⟨fun h p => ?_,fun h p _ => h p⟩
  let F := ((laws s.regular).P S).comp V.vacuum.Q
  have he (q : Words L) : SpectralZero (connected W q) S ↔ F (V.ket q) = 0 := by
    rw [connected_pair s]
    exact absent hs s.regular _
  have ht := (as_spectrum s).sampled_total hu hne hg N
  have hz : F = 0 := ht.annihilates (fun q => (he _).mp (h _ q.2))
  rw [he,hz]
  rfl

theorem restore (hs : IsOpen S)
    (hz : ∀ p, SpectralZero (connected W p) S) (p : Words L) :
    SpectralZero (W.coefficient p p) (S \ {0}) := by
  let o := V.vacuum
  let B : Set H4 := S \ {0}
  have hb : IsOpen B := hs.sdiff isClosed_singleton
  have he (u : E) : (laws s.regular).P B u = 0 ↔ (s.regular u).lawMeasure B = 0 :=
    (absent hb s.regular _).symm.trans ((s.regular u).spectral_zero_iff hb)
  have hv : (laws s.regular).P B o.Ω = 0 := by
    apply (he _).mpr
    apply measure_mono_null (show B ⊆ ({0} : Set H4)ᶜ from fun _ h => h.2)
    rw [measure_compl origin (measure_ne_top _ _),(s.regular o.Ω).bochner.atom s.fixes,tsub_self]
  have hq : (laws s.regular).P B (o.Q (V.ket p)) = 0 :=
    (he _).mpr (measure_mono_null (fun _ h => h.1) ((connected_measure s hs p).mp (hz p)))
  change (laws s.regular).P B (V.ket p - o.P (V.ket p)) = 0 at hq
  rw [map_sub,o.project,_root_.map_smul,hv,smul_zero,sub_zero] at hq
  rw [← s.coefficient]
  exact (absent hb s.regular _).mpr hq

theorem connected_iff (hs : IsOpen S) (h₀ : (0:H4) ∈ S) :
    (∀ p, SpectralZero (connected W p) S) ↔
      WordSystem.Simple M V ∧ ∀ p, SpectralZero (W.coefficient p p) (S \ {0}) :=
  ⟨fun h => ⟨connected_simple s hs h₀ (fun p _ => h p),restore s hs h⟩,
   fun h => subtract s hs h.1 h.2⟩

end SpinGap.Pilot.Limits
