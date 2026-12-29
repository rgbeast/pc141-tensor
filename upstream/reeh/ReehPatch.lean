module

public import ReehEquation

@[expose] public section

/-! Once forward support holds, an arbitrary open laboratory suffices
for the vacuum multiplicity test and every additional spectral exclusion. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
open Wightman.FieldsOn

def Patch (W : Functionals L) (G : Set L) (U : Set H4) (N : ℕ) :=
  ∀ p ∈ selected G U N, Cluster.Test W p

variable (s : WordSystem M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ)

include s hu hne hg in
theorem simple_iff : WordSystem.Simple M V ↔ Patch W G U N := by
  constructor
  · intro h p hp
    have hk : Compact p := fun b hb => (selected_local hp b hb).1
    exact (s.test_iff p).mpr (s.diagonal_iff.mp h p hk)
  intro h u hv
  have ht := (as_spectrum s).sampled_total hu hne hg N
  have he : s.P = V.vacuum.P := by
    apply sub_eq_zero.mp
    apply ht.annihilates
    intro p
    rw [sub_apply]
    apply sub_eq_zero.mpr
    apply s.only_if
    rw [← inner_conj_symm _ V.vacuum.Ω,V.vacuum_value]
    exact (s.test_iff p.1).mp (h _ p.2)
  refine ⟨⟪V.vacuum.Ω,u⟫_ℂ,?_⟩
  rw [← V.vacuum.project,← he,s.projects_fixed u hv]

include s hu hne hg in
theorem patch_absent {S : Set H4} (hs : IsOpen S) :
    (∀ p ∈ selected G U N, SpectralZero (W.coefficient p p) S) ↔
    (∀ p, SpectralZero (W.coefficient p p) S) := by
  refine ⟨fun h p => ?_,fun h p _ => h p⟩
  have he (q : Words L) :
      SpectralZero (W.coefficient q q) S ↔ (laws s.regular).P S (V.ket q) = 0 := by
    rw [← s.coefficient]
    exact absent hs s.regular _
  have ht := (as_spectrum s).sampled_total hu hne hg N
  have hz : (laws s.regular).P S = 0 := ht.annihilates (fun q => (he _).mp (h _ q.2))
  rw [he,hz]
  rfl

include s hu hne hg in
theorem patch_energy :
    sampledEnergy W G (smears U N) = energyTests (fun p => W.coefficient p p) := by
  ext b
  exact patch_absent s hu hne hg N (energyWindow_open b)

def Base (W : Functionals L) (R : Labels L) (G : Set L) (U : Set H4) (N : ℕ) :=
  W.Covariant R ∧ W.Local ∧
  (∀ p, Cluster.Sample G (samples N) p → SpectralZero (W.coefficient p p) futureSetᶜ) ∧
  Patch W G U N

include hu hne hg in
theorem base_iff : Base W R G U N ↔ Conditions W R := by
  constructor
  · rintro ⟨h,hl,hs,hp⟩
    have ha := ((samples_determine N).diagonal hg h future_closed.isOpen_compl).mp hs
    let q := (Basic.mk h hl ha).system
    exact ⟨h,hl,ha,q.some_iff.mp ((simple_iff q hu hne hg N).mpr hp)⟩
  · intro h
    let q := (Basic.mk h.covariant h.locality h.forward).system
    exact ⟨h.covariant,h.locality,fun p _ => h.forward p,
      (simple_iff q hu hne hg N).mp (q.some_iff.mpr h.cluster)⟩

end SpinGap.Pilot.Reeh
