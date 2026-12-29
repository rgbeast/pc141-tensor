module

public import MultiUnderIntegral

@[expose] public section

/-! Classical C¹ regularity and exact Ward equations off every event of a compact family. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
variable {Y : Type} [TopologicalSpace Y] {Tag : Type} {r : Tag → ℕ} {P : Y → Config r}
    {q : Four} {y : Y}

lemma Moving.off (h : Moving P) (hq : q ∈ Off (P y)) :
    ∀ᶠ p in 𝓝 (q,y), p.1 ∈ Off (P p.2) := by
  obtain ⟨n,u,z,hz,he⟩ := h y
  rw [he.eq_of_nhds] at hq
  have hn (i : Fin n) : ∀ᶠ p in 𝓝 (q,y), z p.2 i ≠ p.1 := by
    have hc : ContinuousAt (fun p : Four × Y => z p.2 i - p.1) (q,y) :=
      ((continuous_apply i).continuousAt.comp (hz.comp continuousAt_snd)).fun_sub continuousAt_fst
    exact (hc.eventually_ne (sub_ne_zero.mpr (hq _ (mem_pack.mpr ⟨i,rfl⟩)))).mono
      (fun _ ha => sub_ne_zero.mp ha)
  have he' : ∀ᶠ p in 𝓝 (q,y), P p.2 = pack u (z p.2) := he.comp_tendsto continuousAt_snd
  filter_upwards [he',eventually_all.mpr hn] with p h' hp
  rw [h']
  intro e he''
  obtain ⟨i,rfl⟩ := mem_pack.mp he''
  exact hp i

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)

variable {Y : Type} [TopologicalSpace Y] {P : Y → Config r} {c : Y → ℂ} {q : Four}

lemma good_component (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) {y : Y} (hq : q ∈ Off (P y)) (i j : Ix) :
    Good (fun z t => c t * J.component (P t) i j z) (q,y) := by
  obtain ⟨n,u,x,hx,he⟩ := h y
  have hs := hp y
  rw [he.eq_of_nhds] at hs hq
  apply good_packed hc hx _ (J.packed_analytic hw u i j _ _ hs hq)
  filter_upwards [he] with t ht z
  rw [ht]
  rfl

lemma good_near (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hq : ∀ y, q ∈ Off (P y)) (i j : Ix) (y : Y) :
    ∀ᶠ p in 𝓝 (q,y), Good (fun z t => c t * J.component (P t) i j z) p :=
  (h.off (hq y)).mono (fun _ ha => J.good_component hw h hc hp ha i j)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem wide_smooth (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hq : ∀ y, q ∈ Off (P y)) (i j : Ix) :
    ContDiffAt ℝ 1 (J.wide μ P c i j) q :=
  (integrate_smoothly μ (J.good_near hw h hc hp hq i j)).1

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure μ] in
theorem wide_symmetric (hw : W.Fixed) (hp : ∀ y, Simple (P y)) (hq : ∀ y, q ∈ Off (P y))
    (i j : Ix) : J.wide μ P c i j q = J.wide μ P c j i q := by
  exact integral_congr_ae (ae_of_all _ (fun y =>
    congrArg (c y * ·) (J.symmetric hw (hp y) (hq y) i j)))

theorem wide_conserved (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hq : ∀ y, q ∈ Off (P y)) (j : Ix) :
    (∑ i, Flux.dg i (J.wide μ P c j i) q) = 0 := by
  let f (i : Ix) (z : Four) (y : Y) := c y * J.component (P y) j i z
  have ha (i : Ix) : Flux.dg i (J.wide μ P c j i) q =
      ∫ y, Flux.dg i (fun z => f i z y) q ∂μ :=
    integrate_dg μ (J.good_near hw h hc hp hq j i) i
  simp_rw [ha]
  rw [← integral_finsetSum _ (fun i _ => integrable_dg μ (J.good_near hw h hc hp hq j i) i)]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro y
  have hb (i : Ix) : Flux.dg i (fun z => f i z y) q =
      c y * Flux.dg i (J.component (P y) j i) q := by
    have hd := (J.component_analytic hw (hp y) j i q (hq y)).differentiableAt
    simp only [f,Flux.dg]
    rw [(hd.hasFDerivAt.const_mul (c y)).fderiv]
    rfl
  change (∑ i, Flux.dg i (fun z => f i z y) q) = 0
  simp_rw [hb]
  rw [← Finset.mul_sum,J.conserved hw (hp y) (hq y),mul_zero]

def classical (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (F : Set Four) (hF : ∀ q ∉ F, ∀ y, q ∈ Off (P y)) :
    Flux.ClassicalStress F where
  T := J.wide μ P c
  smooth i j q hq := J.wide_smooth μ hw h hc hp (hF q hq) i j
  symm i j q hq := J.wide_symmetric μ hw hp (hF q hq) i j
  conservation j q hq := J.wide_conserved μ hw h hc hp (hF q hq) j

end SpinGap.Pilot.Wightman.Multiplet.Contains

namespace SpinGap.Pilot.Multi

lemma classical_curl {F : Set Profile.Four} (S : Flux.ClassicalStress F) (i j k : Flux.Ix) :
    S.curl i j k = stressCurl S.T i j k := by
  funext x
  simp only [Flux.ClassicalStress.curl,Flux.ClassicalStress.traceTerm,stressCurl,
    adjust,stressJet,diagonalPart,smul_eq_mul]
  ring

end SpinGap.Pilot.Multi
