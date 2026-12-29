module

public import MultiStageI
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open scoped ContDiff

/-! Transport the word measure to absolute spacetime positions with product Lebesgue measure. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open scoped NNReal
open Measure
variable {n : ℕ}

/-- Absolute positions with the product Lebesgue measure. -/
structure OrderedTest (n : ℕ) where
  f : Points n → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : ∀ x ∈ tsupport f, delta n x ∈ positive n
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1

local instance volumePositions (n : ℕ) : (volume : Measure (Points n)).IsAddHaarMeasure := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  let : (volume : Measure Space3).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
  let : (volume : Measure Four).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure Four))

def place (n : ℕ) := (differences n).symm

local instance placed (n : ℕ) : ((volumeN n).map (place n)).IsAddHaarMeasure :=
  (differences n).symm.isAddHaarMeasure_map _

def jac (n : ℕ) := addHaarScalarFactor ((volumeN n).map (place n)) volume

lemma jac_pos (n : ℕ) : 0 < jac n :=
  addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

lemma position_map (n : ℕ) :
    (volumeN n).map (place n) = jac n • (volume : Measure (Points n)) :=
  isAddLeftInvariant_eq_smul _ _

variable (φ : Smear n)

def absoluteDensity (x : Points n) : ℝ := jac n * φ.f (delta n x)

lemma absolute_support :
    tsupport (absoluteDensity φ) = (differences n) ⁻¹' tsupport φ.f := by
  have he : support (absoluteDensity φ) = (differences n) ⁻¹' support φ.f := by
    ext x
    have hp := (NNReal.coe_pos.mpr (jac_pos n)).ne'
    change (↑(jac n) * φ.f (delta n x) : ℝ) ≠ 0 ↔ φ.f (delta n x) ≠ 0
    simp [hp]
  rw [tsupport,he,tsupport]
  exact ((differences n).toHomeomorph.preimage_closure _).symm

lemma absolute_integral {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : Points n → B) :
    (∫ x, absoluteDensity φ x • F x) =
      ∫ y : Window φ, φ.f y • F (events φ y) ∂domainMeasure φ := by
  let g (x : Points n) := φ.f (delta n x) • F x
  have he : (fun x => absoluteDensity φ x • F x) = fun x => (jac n : ℝ) • g x := by
    ext x
    rw [absoluteDensity,mul_smul]
  have hi : MeasurableEmbedding (place n) := (place n).toHomeomorph.measurableEmbedding
  rw [he,integral_smul,← NNReal.smul_def,← integral_smul_nnreal_measure,
    ← position_map,hi.integral_map g]
  refine Eq.trans ?_ (restrict_word φ (F ∘ (place n))).symm
  simp only [g,place,delta_inv,comp_apply]

def absolute : OrderedTest n where
  f := absoluteDensity φ
  smooth := contDiff_const.mul (φ.smooth.comp (delta n).contDiff)
  compact := by
    change IsCompact (tsupport (absoluteDensity φ))
    rw [absolute_support]
    exact (differences n).toHomeomorph.isCompact_preimage.mpr φ.compact
  inside := by
    rw [absolute_support]
    exact fun _ h => φ.inside h
  nonneg x := mul_nonneg (NNReal.coe_nonneg _) (φ.nonneg _)
  mass := by
    have h := (absolute_integral φ (fun _ => (1:ℝ))).trans
      (restrict_word φ (fun _ => (1:ℝ)))
    simpa only [smul_eq_mul,mul_one,φ.mass] using! h

abbrev Panel (f : OrderedTest n) := ↥(tsupport f.f)
def panelMeasure (f : OrderedTest n) : Measure (Panel f) :=
  Measure.comap Subtype.val volume

instance compactPanel (f : OrderedTest n) : CompactSpace (Panel f) :=
  isCompact_iff_compactSpace.mp f.compact

instance finitePanel (f : OrderedTest n) : IsFiniteMeasure (panelMeasure f) where
  measure_univ_lt_top := by
    rw [panelMeasure,(MeasurableEmbedding.subtype_coe (isClosed_tsupport f.f).measurableSet).comap_apply,
      image_univ,Subtype.range_coe]
    exact f.compact.measure_lt_top

def toPanel : Window φ ≃ₜ Panel (absolute φ) :=
  (place n).toHomeomorph.subtype (fun x => by
    change x ∈ tsupport φ.f ↔ (differences n).symm x ∈ tsupport (absoluteDensity φ)
    rw [absolute_support,mem_preimage,ContinuousLinearEquiv.apply_symm_apply])

lemma toPanel_map :
    (domainMeasure φ).map (toPanel φ) = jac n • panelMeasure (absolute φ) := by
  ext s
  have hi : MeasurableEmbedding (place n) := (place n).toHomeomorph.measurableEmbedding
  have h : (Subtype.val '' ((toPanel φ) ⁻¹' s)) = (place n) ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,rfl⟩
    · rintro ⟨y,hy,he⟩
      refine ⟨(toPanel φ).symm y,?_,?_⟩
      · rwa [mem_preimage,Homeomorph.apply_symm_apply]
      · apply (place n).injective
        change ((toPanel φ) ((toPanel φ).symm y)).val = _
        rw [Homeomorph.apply_symm_apply,he]
  rw [(toPanel φ).measurableEmbedding.map_apply,domainMeasure,
    (MeasurableEmbedding.subtype_coe (isClosed_tsupport φ.f).measurableSet).comap_apply,h,
    ← hi.map_apply,position_map,Measure.smul_apply,Measure.smul_apply,panelMeasure,
    (MeasurableEmbedding.subtype_coe (isClosed_tsupport (absolute φ).f).measurableSet).comap_apply]

lemma scaled_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℝ≥0) :
    (a • μ).prod (b • ν) = (a*b) • μ.prod ν := by
  apply Measure.prod_eq
  intro s t _ _
  simp only [Measure.smul_apply,Measure.prod_prod,ENNReal.smul_def,smul_eq_mul,ENNReal.coe_mul]
  exact mul_mul_mul_comm _ _ _ _

def toFlag := (toPanel φ).prodCongr (Homeomorph.refl Bool)
def toDouble := (toFlag φ).prodCongr (toFlag φ)

lemma toFlag_map :
    (WithVacuum (domainMeasure φ)).map (toFlag φ) =
      jac n • WithVacuum (panelMeasure (absolute φ)) := by
  have h := Measure.map_prod_map (domainMeasure φ) (Measure.count : Measure Bool)
    (toPanel φ).measurable measurable_id
  rw [Measure.map_id,toPanel_map] at h
  have e := scaled_pair (panelMeasure (absolute φ)) (Measure.count : Measure Bool) (jac n) 1
  rw [one_smul,mul_one] at e
  exact h.symm.trans e

lemma toDouble_map :
    (doubles (domainMeasure φ)).map (toDouble φ) =
      (jac n * jac n) • doubles (panelMeasure (absolute φ)) := by
  have h := Measure.map_prod_map (WithVacuum (domainMeasure φ)) (WithVacuum (domainMeasure φ))
    (toFlag φ).measurable (toFlag φ).measurable
  rw [toFlag_map] at h
  exact h.symm.trans (scaled_pair _ _ _ _)

def panelWord {Tag : Type} {r : Tag → ℕ} (f : OrderedTest n) (u : Fin n → Fields.Args r)
    (x : Panel f) := pack u x.val

def panelDensity (f : OrderedTest n) (x : Panel f) : ℂ := f.f x

lemma panel_density (x : Window φ) :
    panelDensity (absolute φ) (toPanel φ x) = (jac n : ℂ) * density φ x := by
  change ((↑(jac n) * φ.f (delta n ((differences n).symm x)) : ℝ) : ℂ) = _
  rw [delta_inv,Complex.ofReal_mul]
  rfl

end SpinGap.Pilot.Multi
