module

public import MultiFactors

@[expose] public section

/-! A compact geometry shared by all the time-channel vacuum blocks. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Wightman.StressTensor (Band bandMeasure)
open Wightman.Multiplet.Contains (twoWeights)
open Intervals (Bundle)
open Lists (Cut)
variable {n l : ℕ} (D : Cut n n l) (φ : Smear (n+1))

abbrev DoubleWord (φ : Smear (n+1)) := Window φ × Window φ
abbrev Times (φ : Smear (n+1)) := Band × DoubleWord φ
abbrev wordMeasure := (domainMeasure φ).prod (domainMeasure φ)
abbrev timeMeasure := bandMeasure.prod (wordMeasure φ)

instance borelTimes : BorelSpace (Times φ) := Prod.borelSpace

lemma band_bound (t : Band) : |t.val| < 1 :=
  lt_of_le_of_lt (abs_le.mpr t.property) (by norm_num)

def timeWeight (p : Times φ) := (Flux.Window.η p.1 : ℂ) * twoWeights φ p.2

lemma timeWeight_cont : Continuous (timeWeight φ) := by
  exact (Complex.continuous_ofReal.comp
    (Flux.Window.η_smooth.continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
    (((density_cont φ).comp continuous_snd.fst).star.mul ((density_cont φ).comp continuous_snd.snd))

def collected (p : Times φ) :=
  orderedGaps D (Fin.tail p.2.1.val) (Fin.tail p.2.2.val)

lemma collected_cont (k : Fin l) : Continuous (fun p => collected D φ p k) := by
  unfold collected orderedGaps
  rcases join_at D k with ⟨i,hi⟩|⟨j,hj⟩
  · simp_rw [hi]
    exact (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_snd.fst)
  · simp_rw [hj]
    exact (continuous_apply j).comp ((TensorWightman.QFT.Wightman.System.lower n).continuous.comp
      (continuous_pi (fun i => (continuous_apply i.succ).comp
        (continuous_subtype_val.comp continuous_snd.snd))))

lemma collected_positive (k : Fin l) (p : Times φ) : 0 < (collected D φ p k).1 := by
  unfold collected orderedGaps
  rcases join_at D k with ⟨i,hi⟩|⟨j,hj⟩
  · rw [hi]; exact φ.inside p.2.1.property i.succ
  · rw [hj]; exact φ.inside p.2.2.property j.succ

def geometry : Intervals.Geometry (Times φ) l where
  b p := adjacent (p.2.1.val 0) (p.2.2.val 0) p.1.val
  left := ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd.fst)).fst
  right := ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd.snd)).fst
  time := continuous_subtype_val.comp continuous_fst
  xL := ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd.fst)).snd
  xR := ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd.snd)).snd
  ordered p := ⟨φ.inside p.2.1.property 0,φ.inside p.2.2.property 0,band_bound p.1⟩
  gap k := ⟨_,(collected_cont D φ k).fst⟩
  positive := collected_positive D φ
  shift k := ⟨_,(collected_cont D φ k).snd⟩
  weight := ⟨_,timeWeight_cont φ⟩

variable {D φ} {s : ℝ} {X : Space3} {g : C(Times φ,SchwartzMap (Bundle l) ℂ)}

lemma match_germ (hs : 2 ≤ s)
    (hg : Intervals.Matches (geometry D φ) (Vacuum.allMomenta l) s X g)
    (e : Times φ) (p : Sides (n+1) (n+1)) (hp : p ∈ chamberMom _ _) :
    ⇑(back D (g e)) =ᶠ[𝓝 p]
      ⇑(timeWeight φ e • atOrigin s e.2.1.val e.2.2.val (e.1.val,X)) := by
  let q : Four := (e.1.val,X)
  obtain ⟨hl,hr⟩ := positive_lists (q := q)
    (φ.inside e.2.1.property) (φ.inside e.2.2.property) hs (band_bound e.1)
  have he := (hg e _ (arrange_cone D hp)).comp_tendsto ((arrange D).continuous.tendsto p)
  filter_upwards [he,pair_germ hl hr hp] with z hz hz'
  change g e (arrange D z) = timeWeight φ e * atOrigin s e.2.1.val e.2.2.val q z
  change g e (arrange D z) = _ at hz
  change atOrigin s e.2.1.val e.2.2.val q z = _ at hz'
  rw [hz,hz']
  exact all_factors D s e.2.1.val e.2.2.val q z (timeWeight φ e)

open Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : Resolution E} {o : Vacuum.State E} {K : Blocks (n+1) (n+1)}

def blockAmplitude (φ : Smear (n+1)) (K : Blocks (n+1) (n+1)) (s : ℝ) (X : Space3)
    (b c : Bool) (e : Times φ) : ℂ :=
  timeWeight φ e * K b c (atOrigin s e.2.1.val e.2.2.val (e.1.val,X))

lemma Admits.read_match (h : Admits R o K) (hs : 2 ≤ s)
    (hg : Intervals.Matches (geometry D φ) (Vacuum.allMomenta l) s X g)
    (b c : Bool) (e : Times φ) :
    (h.translated D).W b c (g e) = blockAmplitude φ K s X b c e := by
  change K b c (back D (g e)) = _
  rw [h.agree b c (match_germ hs hg e),_root_.map_smul,smul_eq_mul]
  rfl

lemma Admits.amplitude_cont (h : Admits R o K) (φ : Smear (n+1)) (hs : 5 ≤ s)
    (X : Space3) (b c : Bool) : Continuous (blockAmplitude φ K s X b c) := by
  let D := Cut.atLength n n
  obtain ⟨g,hg⟩ := Vacuum.uncentered_test (geometry D φ) hs X
  rw [← funext (h.read_match (by linarith : 2 ≤ s) hg b c)]
  exact ((h.translated D).W b c).continuous.comp g.continuous

theorem Admits.fourierData (h : Admits R o K) (φ : Smear (n+1)) (v : ℝ → Space3 → ℂ)
    (hv : ∀ s, 5 ≤ s → ∀ X, v s X = subtractVacuum (fun b c =>
      ∫ e, blockAmplitude φ K s X b c e ∂timeMeasure φ)) : Vacuum.FourierData R o v := by
  let D := Cut.atLength n n
  apply Vacuum.FourierData.mk (timeMeasure φ) (geometry D φ) (h.translated D)
  filter_upwards [eventually_ge_atTop 5] with s hs
  intro X
  refine ⟨fun b c => ∫ e, blockAmplitude φ K s X b c e ∂timeMeasure φ,hv s hs X,?_⟩
  intro g hg b c
  exact integral_congr_ae (ae_of_all _ (fun e => (h.read_match
    (by linarith : 2 ≤ s) hg b c e).symm))

theorem subtract_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (f : Bool → Bool → Y → ℂ) (hf : ∀ b c, Integrable (f b c) μ) :
    (∫ y, subtractVacuum (fun b c => f b c y) ∂μ) =
      subtractVacuum (fun b c => ∫ y, f b c y ∂μ) := by
  unfold subtractVacuum
  rw [← integral_sub (hf false false) (hf true false),
    ← integral_sub (hf false true) (hf true true)]
  exact integral_sub ((hf false false).sub (hf true false)) ((hf false true).sub (hf true true))

lemma subtract_scale (z : ℂ) (w : Bool → Bool → ℂ) :
    z * subtractVacuum w = subtractVacuum (fun b c => z * w b c) := by
  simp only [subtractVacuum,mul_sub]

theorem band_subtract (φ : Smear (n+1)) (f : Bool → Bool → Times φ → ℂ)
    (hf : ∀ b c, Continuous (f b c)) :
    (∫ t, subtractVacuum (fun b c =>
      ∫ p, f b c (t,p) ∂wordMeasure φ) ∂bandMeasure) =
      subtractVacuum (fun b c => ∫ e, f b c e ∂timeMeasure φ) := by
  have hi (b c : Bool) := compact_int (timeMeasure φ) (hf b c)
  simp_rw [integral_prod _ (hi _ _)]
  exact subtract_integral bandMeasure _ (fun b c => (hi b c).integral_prod_left)

end SpinGap.Pilot.Multi
