module

public import WardResult
public import MultiExamples

@[expose] public section

open scoped ContDiff

/-! External checks of the signs, support quantifiers, tied times,
the compact identity in absolute positions, and both gap endpoints. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace
open SpinGap SpinGap.Profile SpinGap.Tube SpinGap.Pilot
open SpinGap.Pilot.Wightman SpinGap.Pilot.ChargeBoundary SpinGap.Pilot.Multi
open FieldsOn Diagonal
open Corr (SpaceTest)
open Fields (Args Index)
open Multiplet (polarizations tensor)

namespace WardContract

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {C : F.Components r} {M : Multiplet F.system rank} {B : L} {φ ψ : SpaceTest}
    {D : ℝ} {H : E →ₗ.[ℂ] E} {G : Set L}

example : wickFactor 0 = -1 := wick_zero

example (j : Fin 3) : wickFactor j.succ = Complex.I := wick_space j

example (α : ℝ → ℝ) (b : Space3 → ℝ) (hα : ContDiff ℝ ∞ α)
    (hc : HasCompactSupport α) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (x : H4) :
    stressTest α b hα hc hb hk x = (α (x 3) : ℂ) * b (x 0,x 1,x 2) :=
  stress_test_value hα hc hb hk x

example (h : ∀ l r : List (L × SpaceTest),
    Complex.I * (F.vacuumWord (l ++ (A.T 0 0,φ) :: (B,ψ) :: r) -
      F.vacuumWord (l ++ (B,ψ) :: (A.T 0 0,φ) :: r)) =
    F.vacuumWord (l ++ (B,-partialLast 0 ψ) :: r)) (v : F.domain) :
    Complex.I • (F.field (A.T 0 0) φ (F.field B ψ v) - F.field B ψ (F.field (A.T 0 0) φ v)) =
      F.field B (-partialLast 0 ψ) v :=
  implements_of_vacuum h v

example : A.OneTest B ↔ A.Commutator B := A.one_test_iff B

example : ScalarCharge F.vacuumWord (A.T 0 0) B ↔ A.Commutator B := scalar_charge_iff

example (ρ : ℝ) (hρ : 0 < ρ) (b : Space3 → ℝ) (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) (hp : ∀ y, ‖Pairing.vec y‖ ≤ ρ → b y = 1)
    (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hu : tsupport α ⊆ Ioo (-ρ) ρ) (hm : (∫ t, α t) = 1) :
    LocalVacuumLaw F.vacuumWord (A.T 0 0) B (stressTest α b hα hc hb hk) ↔ A.Commutator B :=
  prescribed_vacuum_iff hρ hb hk hp hα hc hu hm

example (C : F.Components r) (J : M.Contains A.tensor)
    (u : Fin 3 → Args rank) (h : ∀ i, A.Charged (M.label (u i)))
    (χ : Four → ℝ) (hc : FlatCut (pack u Examples.mixed) χ) :
    pointFlux J (pack u Examples.mixed) χ =
      fderiv ℝ (M.schwinger u) Examples.mixed (tangent Examples.mixed χ) :=
  separated_ward C J Examples.mixed_distinct h hc

example (C : F.Components r) (J : M.Contains A.tensor)
    (P : Config rank) (hp : Simple P) (h : ∀ e ∈ P, A.Charged (M.label e.1))
    (χ : Four → ℝ) (hc : FlatCut P χ) :
    HasDerivAt (fun t : ℝ => M.evaluate (displace χ t P)) (pointFlux J P χ) 0 :=
  configuration_ward C J hp h hc

example (s : ℝ) (hs : 0 < s) (v : E) :
    HasDerivAt (fun t => A.tensor.input.R.U 0 t v) (A.tensor.input.R.heatDerivative s v) s :=
  A.tensor.input.R.heat_strong hs v

example (h : ∀ i, A.Commutator (C.C i)) (l : Fin 2 → Index r) (v : Multiplet.RealTest 2)
    (s : ℝ) (hs : 2 < s) (χ : Four → ℝ) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : Multiplet.separates v.f s χ) :
    HasDerivAt (fun t => (C.family.adjoin A.tensor).smearedAt (polarizations l) v.f t 0)
      (∑ c, ∫ x, v.summand (polarizations l) (C.family.contains A.tensor) χ s c x) s :=
  signed_derivative C (fun i => (h i).charged) l v hs hc hk he

/-- Both the support form of (5a) and the signed equation (1) expanded. -/
example (h : ∀ j, ∀ ρ : ℝ, 0 < ρ → ∀ b : Space3 → ℝ, ∀ hb : ContDiff ℝ ∞ b,
    ∀ hk : HasCompactSupport b, (∀ y, ‖Pairing.vec y‖ ≤ ρ → b y = 1) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ → ℝ, ∀ hα : ContDiff ℝ ∞ α, ∀ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-δ) δ → (∫ t, α t) = 1 →
    ∃ U ∈ 𝓝 (0 : H4), ∀ f : SpaceTest, HasCompactSupport ⇑f → (∀ z, (f z).im = 0) →
    tsupport f ⊆ U → (∀ t ∈ tsupport α, ∀ y : Space3, ρ ≤ ‖Pairing.vec y‖ →
      ∀ z ∈ tsupport f, Last.square (Last.pos (t,y)-z) < 0) → ∀ v : F.domain,
    Complex.I • (F.field (A.T 0 0) (stressTest α b hα hc hb hk) (F.field (C.C j) f v) -
      F.field (C.C j) f (F.field (A.T 0 0) (stressTest α b hα hc hb hk) v)) =
      F.field (C.C j) (-partialLast 0 f) v)
    (i : Fin (n+1) → Index r) (f : Points (n+1) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (ho : ∀ x ∈ tsupport f, (∀ j, 0 < (x j).1) ∧ StrictMono (fun j => (x j).1))
    (s : ℝ) (hs : 2 < s) (χ : Four → ℝ) (hc : ContDiff ℝ ∞ χ) (hl : HasCompactSupport χ)
    (he : Multiplet.separates f s χ) :
    -deriv (fun t => (C.family.adjoin A.tensor).smearedAt (polarizations i) f t 0) s =
      -1 * ∑ c : Flux.Ix, ∫ q : Four, (Flux.partialD c χ q : ℂ) *
        (C.family.adjoin A.tensor).smearedAt (polarizations i) f s (single (tensor r (stressArg 0 c)) q) :=
  proposition_one_b (C := C) (A := A) h i f hf hk ho s hs χ hc hl he

example (h : ∀ i, A.Commutator (C.C i))
    (hD : 0 < D) (hσ : A.tensor.spin.map KL.mass (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖Wightman.System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  theorem_one_charge h hD hσ

example (C : F.Components r) (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ B ∈ G, ScalarCharge F.vacuumWord (A.T 0 0) B)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 :=
  (theorem_one_vacuum C hg h hD hσ).1

example (C : F.Components r) (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ B ∈ G, ScalarCharge F.vacuumWord (A.T 0 0) B)
    (hh : Generates d H) {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      IsLeast (massSupport A.massLaw) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  inequality_two_vacuum C hg h hh hu hn

end WardContract

#print axioms SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b
#print axioms SpinGap.Pilot.Wightman.FieldsOn.theorem_one_charge
#print axioms SpinGap.Pilot.Wightman.FieldsOn.inequality_two_charge
#print axioms SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b_vacuum
#print axioms SpinGap.Pilot.Wightman.FieldsOn.theorem_one_vacuum
#print axioms SpinGap.Pilot.Wightman.FieldsOn.inequality_two_vacuum
#print axioms SpinGap.Pilot.Wightman.FieldsOn.scalar_charge_iff
#print axioms SpinGap.Pilot.Wightman.FieldsOn.prescribed_vacuum_iff
#print axioms SpinGap.Pilot.Wightman.FieldsOn.vacuum_iff
#print axioms SpinGap.Pilot.Wightman.FieldsOn.implements_of_vacuum
#print axioms SpinGap.Pilot.Wightman.FieldsOn.CompactStress.one_test_iff
#print axioms SpinGap.Pilot.Wightman.FieldsOn.CompactStress.time_independent
#print axioms SpinGap.Pilot.Wightman.FieldsOn.CompactStress.space_independent
#print axioms SpinGap.Pilot.Wightman.FieldsOn.signed_derivative
#print axioms SpinGap.Pilot.Wightman.FieldsOn.profile_ward
#print axioms SpinGap.Pilot.Wightman.FieldsOn.pair_derivative
#print axioms SpinGap.Pilot.Wightman.FieldsOn.configuration_ward
#print axioms SpinGap.Pilot.Wightman.FieldsOn.separated_ward
#print axioms SpinGap.Pilot.Wightman.FieldsOn.ordered_ward
#print axioms SpinGap.Pilot.Wightman.FieldsOn.event_flux
#print axioms SpinGap.Pilot.Wightman.FieldsOn.charge_ordered
#print axioms SpinGap.Pilot.ChargeBoundary.average_flux
#print axioms SpinGap.Pilot.ChargeBoundary.vertical_integral
#print axioms SpinGap.Pilot.ChargeBoundary.vertical_slice
#print axioms SpinGap.Pilot.ChargeBoundary.response_axis
#print axioms SpinGap.Pilot.ChargeBoundary.rim_common
#print axioms SpinGap.Pilot.ChargeBoundary.component_axis
#print axioms SpinGap.Pilot.ChargeBoundary.imaginary_form
#print axioms SpinGap.Diagonal.Resolution.heat_strong
