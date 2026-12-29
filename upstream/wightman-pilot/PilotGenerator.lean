module

public import PilotBridge
public import Resolvent

@[expose] public section

/-! The unbounded Hamiltonian has exactly the graph of the original
unitary time generator. This checks both domain inclusions. -/

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.Generator
open Profile Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Action E} {R : Resolution E}

def phase (e t : ℝ) : ℂ := Complex.exp (↑(t * e) * Complex.I)

lemma phase_at_zero (e : ℝ) : phase e 0 = 1 := by simp [phase]
lemma time_character (t : ℝ) (p : Four) : character (t,0) p = phase p.1 t := by
  simp [character,mink,Pairing.dot,phase]

def remainder (t e : ℝ) := slope (phase e) (0:ℝ) t - Complex.I * e
lemma remainder_small (e : ℝ) : Tendsto (fun t => remainder t e) (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (phase e) (Complex.I * e) 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).mul_const e).ofReal_comp).mul_const Complex.I).cexp
    unfold phase
    simpa [mul_comm] using! h
  simpa [remainder] using!
    ((hasDerivAt_iff_tendsto_slope.mp hd).sub_const (Complex.I * e))

lemma remainder_bound {t : ℝ} (ht : t ≠ 0) (e : ℝ) :
    ‖remainder t e‖ ≤ 5 * ‖e‖ := by
  have he := Residual.exp_diff (↑(t * e) * Complex.I) 0
  rw [Complex.exp_zero,Complex.norm_exp_ofReal_mul_I,norm_one,sub_zero,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,norm_mul] at he
  apply (norm_sub_le (slope (phase e) (0:ℝ) t) (Complex.I * e)).trans
  rw [slope_def_module,sub_zero,phase_at_zero,norm_smul,norm_inv,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real]
  have hm := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (norm_nonneg t))
  change ‖t‖⁻¹ * ‖Complex.exp _ - 1‖ + _ ≤ _
  have hh : ‖t‖⁻¹ * (2 * (1+1) * (‖t‖ * ‖e‖)) = 4 * ‖e‖ := by
    field_simp [norm_ne_zero_iff.mpr ht]
    ring
  linarith only [hm,hh]

lemma time_law (h : Diagonalizes A R) (t : ℝ) (u : E) :
    ∀ᵐ x ∂R.μ, R.ψ (A.T (t,0) u) x = phase (R.energy x) t * R.ψ u x := by
  filter_upwards [h (t,0) u] with x hx
  rw [hx,time_character]
  rfl

lemma commute (h : Diagonalizes A R) (t : ℝ) (u : E) :
    R.B (A.T (t,0) u) = A.T (t,0) (R.B u) := by
  apply R.unique
  filter_upwards [R.shift (A.T (t,0) u),R.shift u,time_law h t u,time_law h t (R.B u)]
    with x he he' hv hv'
  rw [he,hv,hv',he',Complex.real_smul,Complex.real_smul,mul_left_comm]

def orbit (A : Action E) (u : E) (t : ℝ) := A.T (t,0) u

lemma slope_formula (h : Diagonalizes A R) {u v : E} (hu : (u,v) ∈ R.H.graph)
    (t : ℝ) :
    ∀ᵐ x ∂R.μ, R.ψ (slope (orbit A u) 0 t - Complex.I • v) x =
      remainder t (R.energy x) * R.ψ u x := by
  rw [slope_def_module,orbit,orbit,show ((0:ℝ),(0:Space3)) = (0:Four) from rfl,
    A.at_zero,sub_zero]
  filter_upwards [R.sub (t⁻¹ • (A.T (t,0) u - u)) (Complex.I • v),
    R.scale t⁻¹ (A.T (t,0) u - u),R.sub (A.T (t,0) u) u,R.complex_scale Complex.I v,
    time_law h t u,(R.acts u v).mp hu] with x h₀ h₁ h₂ h₃ h₄ h₅
  rw [h₀,h₁,h₂,h₃,h₄,h₅,remainder,slope_def_module,phase_at_zero,sub_zero]
  simp only [Complex.real_smul,smul_eq_mul]
  ring

theorem forward (h : Diagonalizes A R) {u v : E} (hu : (u,v) ∈ R.H.graph) :
    HasDerivAt (orbit A u) (Complex.I • v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let G := fun t x => ‖remainder t (R.energy x) * R.ψ u x‖ ^ 2
  let w := fun t => slope (orbit A u) 0 t - Complex.I • v
  have he (t : ℝ) : (fun x => ‖R.ψ (w t) x‖^2) =ᵐ[R.μ] G t := by
    filter_upwards [slope_formula h hu t] with x hx
    simp only [w,G,hx]
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (G t) R.μ :=
    Eventually.of_forall fun t => (R.square _).aestronglyMeasurable.congr (he t)
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ x ∂R.μ, ‖G t x‖ ≤ (5:ℝ)^2 * ‖R.ψ v x‖^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [(R.acts u v).mp hu] with x hx
    rw [hx,norm_smul,mul_pow,← mul_assoc]
    dsimp only [G]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow,← mul_pow (5:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (remainder_bound ht _) _) (sq_nonneg _)
  have hl : ∀ᵐ x ∂R.μ, Tendsto (fun t => G t x) (𝓝[≠] (0:ℝ)) (𝓝 ((fun _ => (0:ℝ)) x)) :=
    ae_of_all _ fun x => by
      simpa [G] using! (((remainder_small (R.energy x)).mul_const (R.ψ u x)).norm.pow 2)
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hb
    ((R.square v).const_mul (5^2:ℝ)) hl
  rw [integral_zero] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards with t
  rw [← integral_congr_ae (he t),R.norm,Real.sqrt_sq (norm_nonneg _)]

/-- The derivative has the +i sign fixed by the translation character.
This equivalence identifies the domain as well as the action. -/
theorem graph (h : Diagonalizes A R) (u v : E) :
    (u,v) ∈ R.H.graph ↔ HasDerivAt (orbit A u) (Complex.I • v) 0 := by
  refine ⟨forward h,fun hd => ?_⟩
  have h₁ := forward h (R.B_mem u)
  have h₂ : HasDerivAt (orbit A (R.B u)) (Complex.I • R.B v) 0 := by
    have he := (R.B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t => R.B (A.T (t,0) u)) (R.B (Complex.I • v)) 0 at he
    simpa only [_root_.map_smul,commute h] using! he
  have he : u - R.B u = R.B v := smul_right_injective _ Complex.I_ne_zero (h₁.unique h₂)
  rw [R.graph_iff,map_add,← he,add_sub_cancel]

def Generates (A : Action E) (H : E →ₗ.[ℂ] E) : Prop :=
  ∀ u v : E, (u,v) ∈ H.graph ↔ HasDerivAt (orbit A u) (Complex.I • v) 0

theorem unique {H K : E →ₗ.[ℂ] E} (h : Generates A H) (k : Generates A K) : H = K := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨u,v⟩
  exact (h u v).trans (k u v).symm

theorem identify {H : E →ₗ.[ℂ] E} (h : Diagonalizes A R) (hh : Generates A H) :
    R.H = H := unique (graph h) hh

end SpinGap.Pilot.Generator
