module

public import PilotSpectral
public import MomentumWords
public import TensorWightman.Cyclic

@[expose] public section

/-! Link the spectral theorem to the published resolution, including the
deletion of the vacuum atom and the total-family input. -/
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot
open Profile Diagonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Action E) (R : Resolution E)

def joint (u : E) : Measure Four := (R.weighted u).map R.momentum

lemma meas_momentum : Measurable R.momentum :=
  (R.momentum_meas 0).prodMk ((R.momentum_meas 1).neg.prodMk
    ((R.momentum_meas 2).neg.prodMk (R.momentum_meas 3).neg))

lemma weighted_finite (u : E) : IsFiniteMeasure (R.weighted u) := by
  constructor
  rw [Resolution.weighted,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (R.square u)
    (ae_of_all _ fun _ => sq_nonneg _)) ▸ ENNReal.ofReal_lt_top

instance finite_joint (u : E) : IsFiniteMeasure (joint R u) := by
  let := weighted_finite R u
  exact Measure.isFiniteMeasure_map _ _

lemma energy_iff : ∀ᵐ x ∂R.μ, 0 < R.energy x ↔ R.momentum x ≠ 0 := by
  filter_upwards [R.physical] with x h
  constructor
  · intro hx hz
    exact hx.ne' (congrArg Prod.fst hz)
  · intro hp
    have h0 : 0 ≤ R.energy x := h.future
    apply h0.lt_of_ne
    intro he
    obtain ⟨h1,h2,h3⟩ := Resolution.origin_of_zero h he.symm
    exact hp (by simp [Resolution.momentum,← he,h1,h2,h3])

lemma joint_punctured (u : E) {V : Set Four} (hV : MeasurableSet V) :
    R.positiveLaw u V = joint R u (V \ {0}) := by
  rw [joint,Measure.map_apply (meas_momentum R) (hV.diff (measurableSet_singleton _))]
  apply measure_congr
  apply (withDensity_absolutelyContinuous R.μ (R.density u)).ae_le
  filter_upwards [energy_iff R] with x hx
  apply propext
  change (0 < R.energy x ∧ R.momentum x ∈ V) ↔
    (R.momentum x ∈ V ∧ R.momentum x ∉ ({0} : Set Four))
  simp only [hx,mem_singleton_iff,and_comm,Ne]

/-- Even the scalar translation formula in the multiplication model is
enough. We require no law for the transformation of its spectral labels. -/
theorem on_borel (h : A.Represents (joint R)) (b : Space3) (u : E)
    {V : Set Four} (hV : MeasurableSet V) :
    R.positiveLaw u (boost b ⁻¹' V) = R.positiveLaw (A.V b u) V := by
  have hm := (continuous_boost b).measurable
  rw [joint_punctured R u (hm hV),joint_punctured R _ hV,← A.pushforward h,
    Measure.map_apply hm (hV.diff (measurableSet_singleton _))]
  congr 1
  ext p
  simp only [Set.mem_sdiff,mem_preimage,mem_singleton_iff,zero_iff]

theorem lawCovariance (h : A.Represents (joint R)) : R.LawCovariance := by
  intro r hr b
  refine ⟨boost (r⁻¹ • b),continuous_boost _,row hr b,fun u => ⟨A.V (r⁻¹ • b) u,?_⟩⟩
  intro V hV
  exact on_borel A R h _ _ hV.measurableSet
export TensorWightman.QFT (constant_iff_atom)

lemma atom_iff (u : E) :
    joint R u ({0} : Set Four)ᶜ = 0 ↔ R.Invariant u := by
  have hm := meas_momentum R
  have hs := hm (measurableSet_singleton (0:Four)).compl
  have hd : AEMeasurable (R.density u) R.μ := (R.square u).aemeasurable.ennreal_ofReal
  rw [joint,Measure.map_apply hm (measurableSet_singleton _).compl,
    Resolution.weighted,withDensity_apply _ hs,setLIntegral_eq_zero_iff' hs hd.restrict,
    R.invariant_iff]
  apply eventually_congr
  filter_upwards [energy_iff R,R.physical] with x hx hp
  have hz : R.energy x ≠ 0 ↔ 0 < R.energy x :=
    ⟨fun h => lt_of_le_of_ne hp.future (Ne.symm h), fun h => h.ne'⟩
  have h0 : ‖R.ψ u x‖ ^ 2 ≤ 0 ↔ R.ψ u x = 0 := by
    have iff_zero {a : ℝ} (ha : 0 ≤ a) : a ≤ 0 ↔ a = 0 :=
      ⟨fun h => le_antisymm h ha,fun h => h.le⟩
    rw [iff_zero (sq_nonneg _),sq_eq_zero_iff,norm_eq_zero]
  simp only [hz,hx,mem_preimage,mem_compl_iff,mem_singleton_iff,Resolution.density,
    ENNReal.ofReal_eq_zero,h0,Ne]

lemma invariant_iff (h : A.Represents (joint R)) (u : E) :
    R.Invariant u ↔ ∀ q, A.T q u = u := by
  rw [← atom_iff,← constant_iff_atom]
  unfold TensorWightman.QFT.Action.Represents at h
  simp only [h,A.at_zero]
  apply forall_congr'
  intro q
  refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
  have hz : ‖u - A.T q u‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),eq,inner_self_eq_norm_sq_to_K,TensorWightman.QFT.Action.T,A.unitary]
    rw [← RCLike.ofReal_pow,RCLike.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- W0 uniqueness and invariance suffice for SimpleVacuum. -/
theorem simple (h : A.Represents (joint R)) (o : Vacuum.State E)
    (hΩ : ∀ q, A.T q o.Ω = o.Ω)
    (hu : ∀ u, (∀ q, A.T q u = u) → ∃ c : ℂ, c • o.Ω = u) : R.SimpleVacuum o := by
  refine ⟨(invariant_iff A R h _).mpr hΩ,?_⟩
  intro u hI
  obtain ⟨c,rfl⟩ := hu u ((invariant_iff A R h _).mp hI)
  rw [o.project,inner_smul_right,o.normalized,mul_one]
/-- The real-time multiplier condition for a joint spectral realization.
It has no boost in it. -/
def Diagonalizes : Prop := ∀ q u, ∀ᵐ x ∂R.μ,
  R.ψ (A.T q u) x = character q (R.momentum x) * R.ψ u x

lemma represents_of_diagonal (h : Diagonalizes A R) : A.Represents (joint R) := by
  intro u q
  rw [coeff,joint,integral_map (meas_momentum R).aemeasurable
    (continuous_character q).aestronglyMeasurable,R.pair]
  have he := integral_withDensity_eq_integral_smul₀ (R.square u).aemeasurable.real_toNNReal
    (fun x => character q (R.momentum x))
  apply he.trans
  apply integral_congr_ae
  filter_upwards [h q u] with x hx
  rw [hx,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),← Complex.coe_smul,smul_eq_mul]
  change (↑(‖R.ψ u x‖^2) : ℂ) * _ = _ * (↑‖R.ψ u x‖ : ℂ)^2
  rw [Complex.ofReal_pow,mul_comm]

variable [CompleteSpace E]

/-- Given the usual joint multiplication realization, it is automatically
a realization of the *given* PVM, not a second spectral law. -/
theorem identifies (P : PVM E) (hp : A.Represents P.μ) (h : Diagonalizes A R) (u : E) :
    joint R u = P.μ u := coeff_ext fun q =>
      (represents_of_diagonal A R h u q).trans (hp u q).symm

/-- Constructor for the published library. The input about Euclidean
insertions remains a visible parameter. -/
def data (h : A.Represents (joint R)) (o : Vacuum.State E)
    (hΩ : ∀ q, A.T q o.Ω = o.Ω)
    (hu : ∀ u, (∀ q, A.T q u = u) → ∃ c : ℂ, c • o.Ω = u)
    (κ : ℂ) (hk : κ ≠ 0) (F : Cone.Family E) (U : ∀ i, Tube.Patch (F.length i))
    (w : ∀ i, ∀ φ : Tube.Smear (F.length i), tsupport φ.f ⊆ (U i).U →
      Nonempty (SampledWord R o κ (Cone.smeared (F.fields i) φ))) : MomentumData R :=
  MomentumData.of_patches o (simple A R h o hΩ hu) (lawCovariance A R h) κ hk F U w

end SpinGap.Pilot
