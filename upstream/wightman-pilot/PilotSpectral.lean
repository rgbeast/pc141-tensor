module

public import PilotBoost
public import TensorWightman.Fourier

@[expose] public section

/-! The joint spectral law from the affine representation, with no
covariance assumption for projections, scalar laws, or supports. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace SpinGap.Pilot
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Action (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  TensorWightman.QFT.Action E

namespace Action
export TensorWightman.QFT.Action (mk)

variable (A : Action E)

/-- The intertwiner is forced by the ordinary affine group law. -/
theorem intertwine (g : A.G) (q : Four) (v : E) :
    A.U g (A.T q v) = A.T ((A.linear g).toCLM q) (A.U g v) := by
  have e : g * A.trans q = A.trans ((A.linear g).toCLM q) * g := by
    apply A.faithful
    · rw [A.lin_prod,A.lin_prod,A.lin_trans,A.lin_trans]
      rfl
    · rw [A.shift_prod,A.shift_prod,A.shift_trans,A.shift_trans,A.lin_trans]
      exact add_comm _ _
  have h := congrArg A.U e
  rw [A.product,A.product] at h
  exact congrArg (fun f => f v) h

def V (b : Space3) := A.U (A.pureBoost b)

lemma boost_inverse (b : Space3) (v : E) : A.V (-b) (A.V b v) = v := by
  have h : A.pureBoost (-b) * A.pureBoost b = A.trans 0 := by
    apply A.faithful
    · rw [A.lin_prod,A.lin_trans,A.linear_boost,A.linear_boost]
      exact ContinuousLinearMap.ext (inverse b)
    · rw [A.shift_prod,A.shift_boost,A.shift_boost,A.shift_trans]
      simp
  have he := congrArg A.U h
  rw [A.product] at he
  exact (congrArg (fun f => f v) he).trans (A.at_zero v)

lemma boost_comm (b : Space3) (q : Four) (v : E) :
    A.T q (A.V b v) = A.V b (A.T (boost (-b) q) v) := by
  have h := A.intertwine (A.pureBoost b) (boost (-b) q) v
  rw [A.linear_boost,B_apply,show boost b (boost (-b) q) = q from (frame b).right q] at h
  exact h.symm

/-- Stronger than covariance on open sets. The same state works for all
Borel regions, lightlike shells and the invariant atom included. -/
theorem pushforward {μ : E → Measure Four} [∀ u, IsFiniteMeasure (μ u)]
    (hμ : A.Represents μ) (b : Space3) (u : E) :
    (μ u).map (boost b) = μ (A.V b u) := by
  apply coeff_ext
  intro q
  calc
    _ = coeff (μ u) (boost (-b) q) := by
      rw [coeff, integral_map (continuous_boost b).measurable.aemeasurable
        (continuous_character q).aestronglyMeasurable]
      simp only [character,dual_boost,coeff]
    _ = _ := by rw [hμ,hμ,A.boost_comm,V,A.inner]

end Action
abbrev PVM (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :=
  TensorWightman.QFT.PVM E

namespace PVM
export TensorWightman.QFT.PVM (mk)
end PVM

variable [CompleteSpace E]

namespace PVM
variable (P : PVM E) {A : Action E}

theorem law (h : A.Represents P.μ) (b : Space3) (u : E)
    {S : Set Four} (hs : MeasurableSet S) :
    P.μ u (boost b ⁻¹' S) = P.μ (A.V b u) S := by
  rw [← A.pushforward h,Measure.map_apply (continuous_boost b).measurable hs]

/-- The operator statement follows as well, by complex polarization. -/
theorem covariance (h : A.Represents P.μ) (b : Space3)
    {S : Set Four} (hs : MeasurableSet S) :
    P.P (boost b ⁻¹' S) = (A.V (-b)).comp ((P.P S).comp (A.V b)) := by
  have e (u : E) : ⟪u,P.P (boost b ⁻¹' S) u⟫_ℂ = ⟪u,A.V (-b) (P.P S (A.V b u))⟫_ℂ := by
    rw [← P.diag _ ((continuous_boost b).measurable hs) u,P.law h b u hs,P.diag _ hs]
    rw [← A.inner (A.pureBoost (-b)) (A.V b u)]
    change ⟪A.V (-b) (A.V b u),A.V (-b) (P.P S (A.V b u))⟫_ℂ = _
    rw [A.boost_inverse]
  let R := (A.V (-b)).comp ((P.P S).comp (A.V b))
  have t : (P.P (boost b ⁻¹' S)).toLinearMap = R.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro u
    simpa only [inner_conj_symm] using! congrArg (starRingEnd ℂ) (e u)
  exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun t v)

/-- No assumption of an isolated zero is needed when discarding the
vacuum atom. The set S may contain zero. -/
theorem punctured (h : A.Represents P.μ) (b : Space3) (u : E)
    {S : Set Four} (hs : MeasurableSet S) :
    P.μ u ((boost b ⁻¹' S) \ {0}) = P.μ (A.V b u) (S \ {0}) := by
  rw [← P.law h b u (hs.diff (measurableSet_singleton _))]
  congr 1
  ext p
  simp only [Set.mem_sdiff,mem_preimage,mem_singleton_iff,zero_iff]

end PVM
end SpinGap.Pilot
