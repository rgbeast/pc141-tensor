module

public import PilotFourier

@[expose] public section

/-! Rotation-free boosts in the coordinates of SpinGap. -/
open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace SpinGap.Pilot
open Profile Pairing

export TensorWightman.QFT
  (γ boost dot_swap dot_scal dot_add' dot_scale' dot_neg' dot_neg'' γ_neg γ_pos γ_sq γ_den
   dual_boost inverse boost_zero zero_boost zero_iff isometry B B_apply param_cont
   det_inverse det_symm det_boost future cone_tip preserves_future boost_future_iff)

lemma row {r : ℝ} (hr : 0 < r) (b : Space3) (p : Four) :
    (boost (r⁻¹ • b) p).1 =
    (Real.sqrt (r^2 + Spectrum.sq b) * p.1 - dot b p.2) / r := by
  have h : γ (r⁻¹ • b) = Real.sqrt (r^2 + Spectrum.sq b) / r := by
    have he : 1 + dot (r⁻¹ • b) (r⁻¹ • b) = (r^2 + Spectrum.sq b)/r^2 := by
      rw [dot_scal,dot_scale',Spectrum.sq]
      field_simp
    rw [γ,he,Real.sqrt_div (add_nonneg (sq_nonneg _) (Spectrum.sq_nonneg b)),Real.sqrt_sq hr.le]
  simp only [boost,h,dot_scal]
  ring

lemma continuous_boost (b : Space3) : Continuous (boost b) := (B b).continuous

export TensorWightman.QFT (Lorentz frame)
namespace Lorentz
export TensorWightman.QFT.Lorentz (mk toCLM invCLM left right det metric cone)
end Lorentz

end SpinGap.Pilot
