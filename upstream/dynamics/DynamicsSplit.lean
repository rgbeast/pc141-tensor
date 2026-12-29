module

public import DynamicsFloor

@[expose] public section

/-! Geometry of the joint spectrum. Every future point above the
pair threshold splits into two positive momenta with equal energy. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

open Pairing
def xyz (p : H4) : Space3 := (p 0,p 1,p 2)
lemma spatial_sq (p : H4) : ‖spatial p‖^2 = Spectrum.sq (xyz p) := magnitude p

lemma one_split {p : H4} (ht : 0 ≤ p 3) (hs : Last.square p = m^2) :
    point m (xyz p) = p := by
  rw [Last.square,spatial_sq] at hs
  have he : FreeScalar.energy m (xyz p) = p 3 := by
    rw [FreeScalar.energy,show m^2 + Spectrum.sq (xyz p) = (p 3)^2 by linarith,Real.sqrt_sq ht]
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact he

lemma perpendicular (k : Space3) : ∃ w : Space3, dot k w = 0 ∧ 0 < Spectrum.sq w := by
  by_cases h : k.1 = 0
  · exact ⟨(1,0,0),by simp [dot,h],by simp [Spectrum.sq,dot]⟩
  exact ⟨(k.2.1,-k.1,0),by simp [dot]; ring,by
    simp only [Spectrum.sq,dot]
    nlinarith [sq_pos_of_ne_zero h,_root_.sq_nonneg k.2.1]⟩

lemma transverse (k : Space3) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w : Space3, dot k w = 0 ∧ Spectrum.sq w = r := by
  obtain ⟨w,hd,hw⟩ := perpendicular k
  let b := Real.sqrt (r / Spectrum.sq w)
  have he : b^2 = r / Spectrum.sq w := Real.sq_sqrt (div_nonneg hr hw.le)
  refine ⟨b • w,?_,?_⟩
  · calc
      _ = b * dot k w := by simp [dot]; ring
      _ = _ := by rw [hd,mul_zero]
  · calc
      _ = b^2 * Spectrum.sq w := by simp [Spectrum.sq,dot]; ring
      _ = _ := by rw [he,div_mul_cancel₀ _ hw.ne']

lemma halves (k w : Space3) (hd : dot k w = 0) :
    Spectrum.sq ((2:ℝ)⁻¹ • k + w) = Spectrum.sq k / 4 + Spectrum.sq w ∧
    Spectrum.sq ((2:ℝ)⁻¹ • k - w) = Spectrum.sq k / 4 + Spectrum.sq w := by
  simp [Spectrum.sq,dot] at hd ⊢
  constructor <;> linarith

theorem two_split {p : H4} (ht : 0 ≤ p 3) (hs : (2*m)^2 ≤ Last.square p) :
    ∃ x : FreeScalar.Pair, two m x = p := by
  rw [Last.square,spatial_sq] at hs
  obtain ⟨w,hd,hw⟩ := transverse (xyz p)
    (show 0 ≤ (p 3/2)^2 - m^2 - Spectrum.sq (xyz p)/4 by linarith)
  obtain ⟨ha,hb⟩ := halves _ _ hd
  let a := (2:ℝ)⁻¹ • xyz p + w
  let b := (2:ℝ)⁻¹ • xyz p - w
  have he (k : Space3) (hk : Spectrum.sq k = Spectrum.sq (xyz p)/4 + Spectrum.sq w) :
      FreeScalar.energy m k = p 3 / 2 := by
    rw [FreeScalar.energy,show m^2 + Spectrum.sq k = (p 3/2)^2 by linarith,
      Real.sqrt_sq (by positivity)]
  have hmom : a + b = xyz p := by
    rw [show a + b = (2:ℝ)⁻¹ • xyz p + (2:ℝ)⁻¹ • xyz p from by dsimp [a,b]; abel,
      ← add_smul,show (2:ℝ)⁻¹+2⁻¹ = 1 by norm_num,one_smul]
  refine ⟨(a,b),?_⟩
  ext i
  fin_cases i
  · exact congrArg Prod.fst hmom
  · exact congrArg (fun k : Space3 => k.2.1) hmom
  · exact congrArg (fun k : Space3 => k.2.2) hmom
  · change FreeScalar.energy m a + FreeScalar.energy m b = p 3
    rw [he _ ha,he _ hb,add_halves]

end SpinGap.Pilot.Dynamics
