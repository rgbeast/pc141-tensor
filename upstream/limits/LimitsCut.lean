module

public import LimitsAtom

@[expose] public section

/-! Open spectral exclusion after vacuum subtraction, with the
zero momentum included. The converse recovers both simplicity and the gap. -/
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

theorem singleton_zero (hu : WordSystem.Simple M V) (v : E)
    (hv : ⟪V.vacuum.Ω,v⟫_ℂ = 0) :
    (s.regular v).lawMeasure {0} = 0 := by
  have he := (s.regular v).bochner.cut_norm origin
  rw [vacuum_cut _ V.vacuum s.fixes hu,V.vacuum.project,hv,zero_smul,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact (ENNReal.toReal_eq_zero_iff _).mp he.symm |>.resolve_right (measure_ne_top _ _)

theorem open_absence (hs : IsOpen S) (hz : ∀ p, SpectralZero (W.coefficient p p) S) (v : E) :
    (s.regular v).lawMeasure S = 0 := by
  have he : (laws s.regular).P S = 0 := by
    apply V.total.annihilates
    intro p
    apply (absent hs s.regular _).mp
    change SpectralZero (pair M (V.ket p) (V.ket p)) S
    rw [s.coefficient]
    exact hz p
  apply ((s.regular v).spectral_zero_iff hs).mp
  rw [absent hs s.regular,he]
  rfl

theorem subtract (hs : IsOpen S) (hu : WordSystem.Simple M V)
    (hz : ∀ p, SpectralZero (W.coefficient p p) (S \ {0})) (p : Words L) :
    SpectralZero (connected W p) S := by
  apply (connected_measure s hs p).mpr
  let v := V.vacuum.Q (V.ket p)
  have h₀ := singleton_zero s hu v (V.vacuum.orthogonal _)
  have hh := open_absence s (hs.sdiff isClosed_singleton) hz v
  apply measure_mono_null (t := (S \ {0}) ∪ {0})
  · intro x hx
    by_cases hn : x ∈ ({0} : Set H4)
    · exact Or.inr hn
    · exact Or.inl ⟨hx,hn⟩
  exact measure_union_null hh h₀

def neighborhood (m : ℝ) := {p | Last.square p < m^2}

omit s in
lemma opens (m : ℝ) : IsOpen (neighborhood m) :=
  isOpen_lt square_continuous continuous_const

omit s in
lemma contains {m : ℝ} (hm : 0 < m) : (0:H4) ∈ neighborhood m := by
  have he : Last.spatial (0:H4) = 0 := by ext i; fin_cases i <;> rfl
  change (0:ℝ)^2 - ‖Last.spatial (0:H4)‖^2 < m^2
  rw [he,norm_zero]
  nlinarith

theorem remove_vacuum {m : ℝ} (hu : WordSystem.Simple M V)
    (hz : ∀ p, SpectralZero (W.coefficient p p) (lowMass m)) (p : Words L) :
    SpectralZero (connected W p) (neighborhood m) := by
  have he : neighborhood m \ {0} = lowMass m := by
    ext x
    change (Last.square x < m^2 ∧ x ≠ 0) ↔ (x ≠ 0 ∧ Last.square x < m^2)
    exact and_comm
  apply subtract s (opens m) hu
  rw [he]
  exact hz

end SpinGap.Pilot.Limits
