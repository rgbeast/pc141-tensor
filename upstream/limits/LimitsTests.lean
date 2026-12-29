module

public import LimitsRecover

@[expose] public section

/-! Two families of scalar readings. The first checks positive energy.
The second, on a single laboratory, checks simplicity and an open exclusion. -/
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

def Quiet (W : Functionals L) (G : Set L) (U : Set H4) (N : ℕ) (g : SpaceTest) :=
  ∀ p ∈ selected G U N, reading g (connected W p) = 0

variable (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) (hm : Mask S g) (h₀ : (0:H4) ∈ S)

include hu hne hg hm h₀ in
theorem quiet_iff (s : WordSystem M V) :
    Quiet W G U N g ↔ WordSystem.Simple M V ∧
      ∀ p, SpectralZero (W.coefficient p p) (S \ {0}) := by
  rw [← connected_iff s hm.open_set h₀,← patch_connected s hm.open_set hu hne hg N]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [connected_pair s]
  exact hm.detects (s.regular _)

variable (hf : Mask futureSetᶜ f)

include hu hne hg hm h₀ hf in
theorem two_tests :
    (W.Covariant R ∧ W.Local ∧ measured W G (samples N) f ∧ Quiet W G U N g) ↔
    (Conditions W R ∧ ∀ p, SpectralZero (W.coefficient p p) (S \ {0})) := by
  constructor
  · rintro ⟨h,hl,hp,hq⟩
    have hs := ((samples_determine N).diagonal hg h hf.open_set).mp
      (fun p h' => (word_zero h hf p).mp (hp p h'))
    let t := (Basic.mk h hl hs).system
    obtain ⟨he,hd⟩ := (quiet_iff hu hne hg N hm h₀ t).mp hq
    exact ⟨⟨h,hl,hs,t.some_iff.mp he⟩,hd⟩
  · rintro ⟨h,hz⟩
    let t := (Basic.mk h.covariant h.locality h.forward).system
    exact ⟨h.covariant,h.locality,fun p _ => (word_zero h.covariant hf p).mpr (h.forward p),
      (quiet_iff hu hne hg N hm h₀ t).mpr ⟨t.some_iff.mpr h.cluster,hz⟩⟩

end SpinGap.Pilot.Limits
