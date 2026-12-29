module

public import MultiCenter

@[expose] public section

/-! An ordered positive-time smearing in the original difference variables. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open Pairing
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {a : Axis}

abbrev Window (φ : Smear n) := ↥(tsupport φ.f)

instance compactWindow (φ : Smear n) : CompactSpace (Window φ) :=
  isCompact_iff_compactSpace.mp φ.compact

def domainMeasure (φ : Smear n) : Measure (Window φ) :=
  Measure.comap Subtype.val (volumeN n)

instance finiteWindow (φ : Smear n) : IsFiniteMeasure (domainMeasure φ) where
  measure_univ_lt_top := by
    rw [domainMeasure,(MeasurableEmbedding.subtype_coe (isClosed_tsupport φ.f).measurableSet).comap_apply,
      image_univ,Subtype.range_coe]
    exact φ.compact.measure_lt_top

variable (φ : Smear n)

def density (y : Window φ) : ℂ := φ.f y
def events (y : Window φ) := (differences n).symm y
def gapWord (u : Fin n → Args r) (y : Window φ) := pack u (events φ y)

lemma density_cont : Continuous (density φ) :=
  Complex.continuous_ofReal.comp (φ.smooth.continuous.comp continuous_subtype_val)
lemma events_cont : Continuous (events φ) :=
  (differences n).symm.continuous.comp continuous_subtype_val
lemma word_moves (u : Fin n → Args r) : Moving (gapWord φ u) :=
  moving_pack u (events_cont φ)
lemma word_delta (y : Window φ) : delta n (events φ y) ∈ positive n := by
  rw [events,delta_inv]
  exact φ.inside y.property
lemma word_upper (u : Fin n → Args r) (y : Window φ) : Upper (gapWord φ u y) :=
  strict_upper _ (word_delta φ y)

def Inside (R : ℝ) (F : Config r) := ∀ z ∈ F, ‖z.2.2‖ < R

lemma word_radius (u : Fin n → Args r) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, Inside R (gapWord φ u y) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (events_cont φ).continuousOn
  refine ⟨max 0 C + 1,by positivity,fun y z hz => ?_⟩
  obtain ⟨i,rfl⟩ := mem_pack.mp hz
  have h := (norm_snd_le (events φ y i)).trans
    ((norm_le_pi_norm (events φ y) i).trans (hC y (mem_univ _)))
  exact lt_of_le_of_lt (h.trans (le_max_right 0 C)) (lt_add_one _)

lemma restrict_word {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Points n → B) :
    (∫ y : Window φ, φ.f y • f y ∂domainMeasure φ) =
     ∫ y, φ.f y • f y ∂volumeN n := by
  rw [domainMeasure,integral_subtype_comap (isClosed_tsupport φ.f).measurableSet
    (fun y => φ.f y • f y)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have he : φ.f y = 0 := by_contra fun h => hy (subset_tsupport φ.f h)
  rw [he,zero_smul]

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

variable (φ : Smear n) (u : Fin n → Args r)

lemma state_word (hw : W.Fixed) (y : Window φ) :
    M.os (gapWord φ u y) = W.point (M.label ∘ u) y := by
  rw [gapWord,M.os_pack hw _ (word_delta φ y),events,delta_inv]
  rfl

theorem avg_word (hw : W.Fixed) :
    M.superpose (domainMeasure φ) (gapWord φ u) (density φ) = W.average (M.label ∘ u) φ := by
  rw [superpose,TensorWightman.QFT.Wightman.System.average,Cone.smeared,
    ← restrict_word φ (Cone.atPoint (W.distribution (M.label ∘ u)))]
  apply integral_congr_ae
  filter_upwards with y
  rw [M.state_word φ u hw y,density,Complex.coe_smul]
  rfl

/-- The original ordered smearing projected off the actual vacuum. -/
theorem centered_word (hw : W.Fixed) :
    M.superpose (WithVacuum (domainMeasure φ)) (choices (gapWord φ u))
      (M.coefficients (gapWord φ u) (density φ)) = d.o.Q (W.average (M.label ∘ u) φ) := by
  rw [M.center_avg _ hw (word_moves φ u) (density_cont φ) (word_upper φ u),M.avg_word φ u hw]

end SpinGap.Pilot.Wightman.Multiplet
