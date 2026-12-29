module

public import MultiAbsolute

@[expose] public section

open scoped ContDiff

/-! The physical normalization in absolute positions with two independent Lebesgue integrations. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open scoped NNReal
variable (φ : Smear n) (u : Fin n → Args r)

lemma panel_coeff (z : Window φ × Bool) :
    M.coefficients (panelWord (absolute φ) u) (panelDensity (absolute φ)) (toFlag φ z) =
    (jac n : ℂ) * M.coefficients (gapWord φ u) (density φ) z := by
  change panelDensity (absolute φ) (toPanel φ z.1) * _ = _ * (density φ z.1 * _)
  rw [panel_density,mul_assoc]
  rfl

def positioned (f : OrderedTest n) (u : Fin n → Args r) (s : ℝ) (H : Config r) :=
  M.profile (panelMeasure f) s (panelWord f u) (panelDensity f) H

lemma panel_profile (s : ℝ) (H : Config r) :
    M.positioned (absolute φ) u s H = M.profile (domainMeasure φ) s (gapWord φ u) (density φ) H := by
  let G := panelWord (absolute φ) u
  let P := gapWord φ u
  let g (p : Copies (Panel (absolute φ))) := Contains.weights M G (panelDensity (absolute φ)) p *
    M.evaluate (pairs G s p + H)
  let f (p : Copies (Window φ)) := Contains.weights M P (density φ) p * M.evaluate (pairs P s p + H)
  let a : ℝ := (jac n * jac n : ℝ≥0)
  have he (p : Copies (Window φ)) : g (toDouble φ p) = a • f p := by
    change conj (M.coefficients G _ (toFlag φ p.1)) * M.coefficients G _ (toFlag φ p.2) *
      M.evaluate (pairs P s p + H) = _
    dsimp only [G]
    rw [M.panel_coeff,M.panel_coeff,map_mul,← Complex.coe_smul]
    simp only [a,f,Contains.weights,NNReal.coe_mul,Complex.ofReal_mul,Complex.conj_ofReal,smul_eq_mul,P]
    ring
  have emb : MeasurableEmbedding (toDouble φ) := by
    let e := (toPanel φ).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool)
    exact (e.prodCongr e).measurableEmbedding
  have hi := emb.integral_map (μ := doubles (domainMeasure φ)) g
  rw [toDouble_map,integral_smul_nnreal_measure,NNReal.smul_def] at hi
  simp_rw [he] at hi
  rw [integral_smul] at hi
  exact (smul_right_injective ℂ (show a ≠ 0 from
    (NNReal.coe_pos.mpr (mul_pos (jac_pos n) (jac_pos n))).ne')) hi

def panelCut {s : ℝ} (w : Contains.WordCut φ u s) :
    Flux.WardCut (locus (pairs (panelWord (absolute φ) u) s)) where
  χ := w.χ
  smooth := w.smooth
  compact := w.compact
  values := by
    rintro q ⟨p,z,hz,hq⟩
    obtain ⟨p,rfl⟩ := (toDouble φ).surjective p
    exact w.values q ⟨p,z,hz,hq⟩

open Fields (Index)
open Flux (Ix)

def PositionWard (A : StressTensor W) (κ : ℂ) : Prop :=
  ∀ {m : ℕ} (i : Fin (m+1) → Index r) (f : OrderedTest (m+1)) (s : ℝ), 2 < s →
    ∀ w : Flux.WardCut (locus (pairs (panelWord f (polarizations i)) s)),
      -deriv (fun t => (M.adjoin A).positioned f (polarizations i) t 0) s =
        κ * ∑ c : Ix, Flux.eval (w.grad c)
          (fun q => (M.adjoin A).positioned f (polarizations i) s
            (single (tensor r (stressArg 0 c)) q))

variable {M} {A : StressTensor W} {κ : ℂ}

theorem PositionWard.ward (h : M.PositionWard A κ) : M.Ward A κ := by
  intro m i f s hs w
  have e := h i (absolute f) s hs (panelCut f (polarizations i) w)
  simp_rw [panel_profile] at e
  exact e

end SpinGap.Pilot.Wightman.Multiplet

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Fields (Index)
open Flux (Ix)

/-- Two copies of the same real test, each integrated over the support
with the restriction of product Lebesgue measure. -/
def smearedAt (u : Fin n → Args r) (f : Points n → ℝ) (s : ℝ) (H : Config r) :=
  M.profile (Measure.comap (Subtype.val : ↥(tsupport f) → Points n) volume) s
    (fun x => pack u x.val) (fun x => f x.val) H

def separates (f : Points n → ℝ) (s : ℝ) (χ : Four → ℝ) : Prop :=
  ∀ x ∈ tsupport f, ∀ i : Fin n,
    (χ =ᶠ[𝓝 (x i + (s/2,0))] fun _ => 1) ∧
    (χ =ᶠ[𝓝 (Corr.rt (x i + (s/2,0)))] fun _ => 0)

lemma panel_separates (u : Fin n → Args r) (f : OrderedTest n) {s : ℝ} (hs : 2 < s)
    (w : Flux.WardCut (locus (pairs (panelWord f u) s))) : separates f.f s w.χ := by
  intro x hx i
  let y : Panel f := ⟨x,hx⟩
  let p : Copies (Panel f) := ((y,false),(y,false))
  have h : (u i,x i) ∈ panelWord f u y := mem_pack.mpr ⟨i,rfl⟩
  let e := (u i,x i + (s/2,0))
  have hd : e ∈ delay s (panelWord f u y) := mem_change.mpr ⟨_,h,rfl⟩
  have h₁ : e.2 ∈ locus (pairs (panelWord f u) s) :=
    ⟨p,e,Multiset.mem_add.mpr (Or.inr hd),rfl⟩
  have h₂ : Corr.rt e.2 ∈ locus (pairs (panelWord f u) s) :=
    ⟨p,_,Multiset.mem_add.mpr (Or.inl (mem_change.mpr ⟨_,hd,rfl⟩)),rfl⟩
  have hp : 0 < e.2.1 :=
    add_pos (full_pos (f.inside x hx) i) (by linarith : (0:ℝ) < s/2)
  have hn : ¬0 < (Corr.rt e.2).1 := not_lt.mpr (neg_nonpos.mpr hp.le)
  constructor
  · simpa only [ite_eq_left hp] using! w.values _ h₁
  · simpa only [ite_eq_right hn] using! w.values _ h₂

/-- Equation (1) for real compact tests in absolute coordinates. -/
def EquationOne (A : StressTensor W) (κ : ℂ) : Prop :=
  ∀ {m : ℕ} (i : Fin (m+1) → Index r) (f : Points (m+1) → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x ∈ tsupport f, (∀ j, 0 < (x j).1) ∧ StrictMono (fun j => (x j).1)) →
    ∀ s : ℝ, 2 < s → ∀ χ : Four → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      separates f s χ →
      -deriv (fun t => (M.adjoin A).smearedAt (polarizations i) f t 0) s =
        κ * ∑ c : Ix, ∫ q : Four, (Flux.partialD c χ q : ℂ) *
          (M.adjoin A).smearedAt (polarizations i) f s (single (tensor r (stressArg 0 c)) q)

variable {M} {A : StressTensor W} {κ : ℂ}

theorem EquationOne.position (h : M.EquationOne A κ) : M.PositionWard A κ := by
  intro m i f s hs w
  exact h i f.f f.smooth f.compact (fun x hx =>
    ⟨full_pos (f.inside x hx),jump_ordered (f.inside x hx)⟩)
    s hs w.χ w.smooth w.compact (panel_separates _ _ hs w)

theorem EquationOne.ward (h : M.EquationOne A κ) : M.Ward A κ := PositionWard.ward (EquationOne.position h)

end SpinGap.Pilot.Wightman.Multiplet

namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}

open Diagonal
variable {F : FieldsOn d L} {Tag : Type} {r : Tag → ℕ} {A : F.CompactStress}
    {C : F.Components r} {κ : ℂ} {D : ℝ} {H : E →ₗ.[ℂ] E}

/-- The main implication of Theorem 1, using equation (1) with arbitrary
real tests in absolute positions. The translation generator is produced
from the same data and its defining graph is unique. -/
theorem theorem_one (hk : κ ≠ 0) (h : C.family.EquationOne A.tensor κ)
    (hD : 0 < D) (hσ : A.tensor.spin.map KL.mass (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) := by
  have hw : C.family.Ward A.tensor κ := Multiplet.EquationOne.ward h
  have hz := (A.null_iff measurableSet_Ioo).mpr hσ
  obtain ⟨H,hh,_⟩ := A.tensor.generator
  have g := mass_gap hk hw hh hD hz
  exact ⟨joint_gap hk hw hD hz,g.2.2.2.1,hw.hamiltonian C.span hk hD hσ,g.2.2.2.2.2.1⟩

theorem inequality_two (hk : κ ≠ 0) (h : C.family.EquationOne A.tensor κ)
    (hh : Generates d H) {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      IsLeast (massSupport (A.tensor.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) := by
  obtain ⟨m,Δ,hm,_,hΔ,h₁,h₂,h₃,_⟩ := two_sided hk (Multiplet.EquationOne.ward h) hh hu hn
  rw [A.support] at hΔ
  exact ⟨m,Δ,hm,hΔ,h₁,h₂,h₃⟩

end SpinGap.Pilot.Wightman.FieldsOn
