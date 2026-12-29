module

public import ShellSlots

@[expose] public section

/-! The Klein–Gordon equation, first on the scalar shell and then in
all matrix elements of the joint field algebra, including tensor spectators. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}
open Cluster
variable {I : Type} [Fintype I]

def kgTest : Option Ix → SpaceTest →L[ℂ] SpaceTest
  | none => ContinuousLinearMap.id ℂ SpaceTest
  | some i => (partialLast i).comp (partialLast i)

def kgWeight (m : ℝ) : Option Ix → ℂ
  | none => (m : ℂ)^2
  | some i => Polarization.sign i

lemma line_mass (m : ℝ) (k : Space3) : mass2 (line m k) = m^2 := by
  rw [← lower_point,Null.inv_eq,← square_mom,square_point]

lemma kg_scalar (m : ℝ) (g : SpaceTest) (k : Space3) :
    ∑ i, kgWeight m i * scalar m (kgTest i g) k = 0 := by
  have he : ∑ i, (Polarization.sign i : ℂ) * (↑(line m k i) : ℂ)^2 = (m : ℂ)^2 := by
    have h := line_mass m k
    unfold mass2 at h
    exact_mod_cast h
  rw [Fintype.sum_option]
  simp only [kgWeight,kgTest,scalar,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,response_partial,lower_point]
  rw [← he,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  linear_combination (↑(Polarization.sign i) * response (point m k) g *
    (↑(line m k i) : ℂ)^2) * Complex.I_sq

theorem ScalarForm.kg_norm (s : ScalarForm W m B) (f : SpaceTest) :
    squareTest W (equation (fun _ => B) kgTest f) (kgWeight m) = 0 := by
  apply null_combination (μ := shell m) (fun i => scalar_rapid m (kgTest i f))
  · exact fun _ _ => s _ _
  exact kg_scalar m f

theorem ScalarForm.klein_gordon (s : ScalarForm W m B) (h : Basic W R)
    (f : SpaceTest) (l r : Words L) :
    (m : ℂ)^2 * W.W (l ++ (B,f)::r) +
    (∑ i, (Polarization.sign i : ℂ) *
      W.W (l ++ (B,partialLast i (partialLast i f))::r)) = 0 := by
  have hc (i : Option Ix) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
      HasCompactSupport ⇑(kgTest i g) := by
    cases i with
    | none => exact hg
    | some i => exact compact_partial i (compact_partial i hg)
  have he := all_slots h (fun _ => B) kgTest (kgWeight m) hc s.kg_norm f l r
  rw [Fintype.sum_option] at he
  exact he

end SpinGap.Pilot.Shell
