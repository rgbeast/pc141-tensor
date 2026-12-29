module

public import PilotLieGeometry

@[expose] public section

open scoped ContDiff

/-! Weak equalities of momentum densities with a multiplicity variable.
Only positive expressions are upgraded to almost-everywhere identities. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Lie
open Profile Pairing

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {f g : Four → ℝ} {w z : Y → ℝ}

def ballSet (p : Y → Four) (r : ℝ) := {x | ‖p x‖ ≤ r}
def BoundedMass (μ : Measure Y) (p : Y → Four) (w : Y → ℝ) :=
  ∀ r : ℝ, IntegrableOn w (ballSet p r) μ

def integrand (p : Y → Four) (f : Four → ℝ) (w : Y → ℝ) (x : Y) := f (p x) * w x
def avg (μ : Measure Y) (p : Y → Four) (f : Four → ℝ) (w : Y → ℝ) :=
  ∫ x, integrand p f w x ∂μ

def Testable (μ : Measure Y) (p : Y → Four) (w : Y → ℝ) :=
  ∀ f, Good f → Integrable (integrand p f w) μ

def Vanish (μ : Measure Y) (p : Y → Four) (w : Y → ℝ) :=
  ∀ f, Good f → Integrable (integrand p f w) μ ∧ avg μ p f w = 0

lemma Good.radius (hf : Good f) : ∃ r, ∀ x : Four, r < ‖x‖ → f x = 0 := by
  obtain ⟨r,hr⟩ := hf.compact.isBounded.exists_norm_le
  exact ⟨r, fun x hx => by
    by_contra hne
    exact not_le_of_gt hx (hr x (subset_tsupport _ hne))⟩

lemma measurable_ball (hp : Measurable p) (r : ℝ) : MeasurableSet (ballSet p r) :=
  measurableSet_le hp.norm measurable_const

lemma BoundedMass.test (hw : BoundedMass μ p w) (hp : Measurable p) :
    Testable μ p w := by
  intro f hf
  obtain ⟨r,hr⟩ := hf.radius
  have hs : support (integrand p f w) ⊆ ballSet p r := by
    intro x hx
    exact le_of_not_gt fun h => hx (by rw [integrand,hr _ h,zero_mul])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  obtain ⟨B,hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  exact (hw r).bdd_mul (hf.smooth.continuous.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun x => hB (p x))

lemma avg_add (hw : Integrable (integrand p f w) μ)
    (hz : Integrable (integrand p f z) μ) :
    avg μ p f (fun x => w x + z x) = avg μ p f w + avg μ p f z := by
  unfold avg
  rw [← integral_add hw hz]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_add _ _ _)

lemma Testable.add (hw : Testable μ p w) (hz : Testable μ p z) :
    Testable μ p (fun x => w x + z x) := by
  intro f hf
  exact ((hw f hf).add (hz f hf)).congr (ae_of_all _ fun _ => (mul_add _ _ _).symm)

lemma Testable.mul (hw : Testable μ p w) (hg : ContDiff ℝ ∞ g) :
    Testable μ p (fun x => g (p x) * w x) := by
  intro f hf
  exact (hw _ (hf.times hg)).congr (ae_of_all _ fun _ => mul_assoc _ _ _)

lemma Vanish.congr (hw : Vanish μ p w) (he : w =ᵐ[μ] z) : Vanish μ p z := by
  intro f hf
  have h : integrand p f w =ᵐ[μ] integrand p f z := by
    filter_upwards [he] with x hx
    rw [integrand,integrand,hx]
  exact ⟨(hw f hf).1.congr h,(integral_congr_ae h.symm).trans (hw f hf).2⟩

lemma Vanish.add (hw : Vanish μ p w) (hz : Vanish μ p z) :
    Vanish μ p (fun x => w x + z x) := by
  intro f hf
  obtain ⟨iw,ew⟩ := hw f hf
  obtain ⟨iz,ez⟩ := hz f hf
  refine ⟨(iw.add iz).congr (ae_of_all _ fun _ => (mul_add _ _ _).symm),?_⟩
  rw [avg_add iw iz,ew,ez,zero_add]

lemma Vanish.mul (hw : Vanish μ p w) (hg : ContDiff ℝ ∞ g) :
    Vanish μ p (fun x => g (p x) * w x) := by
  intro f hf
  obtain ⟨iw,ew⟩ := hw _ (hf.times hg)
  refine ⟨iw.congr (ae_of_all _ fun _ => mul_assoc _ _ _),?_⟩
  exact (integral_congr_ae (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)).trans ew

theorem Vanish.nonneg (hw : Vanish μ p w) (hn : 0 ≤ᶠ[ae μ] w) :
    ∀ᵐ x ∂μ, w x = 0 := by
  let b (n : ℕ) : ContDiffBump (0 : Four) := ⟨n+1,n+2,by positivity,by linarith⟩
  have hb : ∀ᵐ x ∂μ, ∀ n, integrand p (b n) w x = 0 := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨hi,he⟩ := hw (b n) ⟨(b n).contDiff,(b n).hasCompactSupport⟩
    apply (integral_eq_zero_iff_of_nonneg_ae _ hi).mp he
    filter_upwards [hn] with x hx
    exact mul_nonneg (b n).nonneg hx
  filter_upwards [hb] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖p x‖
  have hp : p x ∈ Metric.closedBall 0 (b n).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hn.le.trans (le_add_of_nonneg_right zero_le_one)
  simpa only [integrand,(b n).one_of_mem_closedBall hp,one_mul] using! hx n

/-- Replace a constant vector argument of a multilinear form by the
field K_j p. The coefficient functions are never pulled through an
almost-everywhere equality with a momentum-dependent exceptional set. -/
lemma insert {B : Y → Four → ℝ} (j : J)
    (h : ∀ u, Vanish μ p (fun x => B x u))
    (linear : ∀ x (a b : ℝ) u v, B x (a • u + b • v) = a * B x u + b * B x v) :
    Vanish μ p (fun x => B x (K j (p x))) := by
  apply ((Vanish.mul (h e) (coord_smooth j)).add
    (Vanish.mul (h (v j)) (g := Prod.fst) contDiff_fst)).congr
  filter_upwards with x
  rw [K_vec,linear]

/-- A weak Lorentz identity for one infinitesimal generator. -/
def Identity (μ : Measure Y) (p : Y → Four) (A : Field) (w u : Y → ℝ) :=
  Testable μ p u ∧ ∀ f, Good f → avg μ p f u = avg μ p (X A f) w

lemma avg_mul (f g : Four → ℝ) (p : Y → Four) (w : Y → ℝ) (μ : Measure Y) :
    avg μ p f (fun x => g (p x) * w x) = avg μ p (fun q => f q * g q) w := by
  simp only [avg,integrand,mul_assoc]

theorem weak_null (hp : ∀ᵐ x ∂μ, mink (p x) (p x) = 0) (hw : Testable μ p w)
    (j : J) {b r : J → Y → ℝ}
    (hb : ∀ i, Identity μ p (K i) w (b i)) (hr : ∀ i, Identity μ p (R j i) w (r i)) :
    Vanish μ p (fun x => ∑ i : J, (c i j (p x) * b i x + d i (p x) * r i x)) := by
  intro f hf
  let h (i : J) (x : Y) := c i j (p x) * b i x + d i (p x) * r i x
  let u (i : J) (q : Four) := X (K i) (fun z => f z * c i j z) q
  let v (i : J) (q : Four) := X (R j i) (fun z => f z * d i z) q
  have hu (i : J) : Integrable (integrand p (u i) w) μ :=
    hw _ ((hf.times (c_smooth i j)).act _)
  have hv (i : J) : Integrable (integrand p (v i) w) μ :=
    hw _ ((hf.times (d_smooth i)).act _)
  have hi (i : J) : Integrable (integrand p f (h i)) μ :=
    (((hb i).1.mul (c_smooth i j)).add ((hr i).1.mul (d_smooth i))) f hf
  have he (i : J) : avg μ p f (h i) = ∫ x,
      (integrand p (u i) w x + integrand p (v i) w x) ∂μ := by
    rw [integral_add (hu i) (hv i)]
    dsimp only [h]
    rw [avg_add ((hb i).1.mul (c_smooth i j) f hf) ((hr i).1.mul (d_smooth i) f hf),
      avg_mul,avg_mul,(hb i).2 _ (hf.times (c_smooth i j)),
      (hr i).2 _ (hf.times (d_smooth i))]
    rfl
  have hk : integrand p f (fun x => ∑ i : J, h i x) =
      (fun x => ∑ i : J, integrand p f (h i) x) := by
    funext x
    simp only [integrand,Finset.mul_sum]
  constructor
  · change Integrable (integrand p f (fun x => ∑ i : J, h i x)) μ
    rw [hk]
    exact integrable_finsetSum _ fun i _ => hi i
  · change avg μ p f (fun x => ∑ i : J, h i x) = _
    rw [avg,hk,integral_finsetSum _ (fun i _ => hi i)]
    change ∑ i : J, avg μ p f (h i) = _
    simp_rw [he]
    rw [← integral_finsetSum _ (f := fun i x => integrand p (u i) w x + integrand p (v i) w x)
      (fun i _ => (hu i).add (hv i))]
    apply integral_eq_zero_of_ae
    filter_upwards [hp] with x hx
    simp only [integrand,← add_mul,← Finset.sum_mul,u,v,cancellation hf j hx,zero_mul,Pi.zero_apply]

end SpinGap.Pilot.Lie
