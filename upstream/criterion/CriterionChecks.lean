module

public import CriterionGap

@[expose] public section

/-! Scalar spectral conditions with one fixed test function per open
set. Forward support is tested before restricting to a local patch. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}
open Reconstruction Wightman Wightman.FieldsOn
open Flux (Ix)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {V : Cyclic W.kernel E} {T : Ix → Ix → L}
    {B : L} {i j : Ix} {D : ℝ}
open ChargeBoundary
variable {a : ℝ} {q : Window} {J : Finset L} {Tag : Type} {rank : Tag → ℕ}
open Diagonal Reconstruction.Functionals
variable {G : Set L} {U : Set H4} {N : ℕ} {P : Probes D}

def weight (S : Set H4) (hs : IsOpen S) := (exists_mask hs).choose

lemma weight_mask (hs : IsOpen S) : Mask S (weight S hs) :=
  (exists_mask hs).choose_spec

def measured (W : Functionals L) (G : Set L) (X : Set SpaceTest) (f : SpaceTest) :=
  ∀ p, Cluster.Sample G X p → reading f (W.coefficient p p) = 0

def Inputs (W : Functionals L) (R : Labels L) (G : Set L) (U : Set H4) (N : ℕ) :=
  W.Covariant R ∧ W.Local ∧
  measured W G (samples N) (weight futureSetᶜ future_closed.isOpen_compl) ∧
  Patch W G U N

variable (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ G = ⊤) (N : ℕ)

include hu hne hg in
theorem inputs_iff : Inputs W R G U N ↔ Conditions W R := by
  rw [← base_iff hu hne hg N]
  unfold Inputs Base measured
  constructor
  · rintro ⟨h,hl,he,hp⟩
    exact ⟨h,hl,fun p hq => (word_zero h
      (weight_mask future_closed.isOpen_compl) p).mp (he p hq),hp⟩
  · rintro ⟨h,hl,he,hp⟩
    exact ⟨h,hl,fun p hq => (word_zero h
      (weight_mask future_closed.isOpen_compl) p).mpr (he p hq),hp⟩

include hu hne hg in
theorem local_zero (h : Conditions W R) (hf : Mask S f) :
    measured W G (smears U N) f ↔ ∀ p, SpectralZero (W.coefficient p p) S := by
  rw [← patch_absent (Reeh.system W.space.vectors h) hu hne hg N hf.open_set]
  exact ⟨fun he p hp => (word_zero h.covariant hf p).mp (he p hp),
    fun he p hp => (word_zero h.covariant hf p).mpr (he p hp)⟩

def energyCuts (W : Functionals L) (G : Set L) (U : Set H4) (N : ℕ) :=
  {b | measured W G (smears U N) (weight (energyWindow b) (energyWindow_open b))}

include hu hne hg in
theorem energy_eq (h : Conditions W R) :
    energyCuts W G U N = energyTests (fun p => W.coefficient p p) := by
  ext b
  exact local_zero hu hne hg N h (weight_mask (energyWindow_open b))

end SpinGap.Pilot.Criterion
