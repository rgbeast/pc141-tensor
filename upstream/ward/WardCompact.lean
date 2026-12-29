module

public import WardTensor

@[expose] public section

open scoped ContDiff

/-! Compact flux for a finite configuration. The value of the cutoff
may be chosen independently on a neighborhood of each event. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Multi
open Flux (Ix)
variable {Tag : Type} {r : Tag → ℕ} {P : Config r} {χ ψ : Four → ℝ}

def sites (P : Config r) := {x : Four | ∃ z ∈ P, z.2 = x}

lemma away {x : Four} (h : x ∉ sites P) : x ∈ Off P :=
  fun z hz he => h ⟨z,hz,he⟩

/-- Smooth compact cutoff, locally constant near every label. -/
structure FlatCut (P : Config r) (χ : Four → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  flat : ∀ z ∈ P, χ =ᶠ[𝓝 z.2] fun _ => χ z.2

lemma FlatCut.of_values (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (h : ∀ z ∈ P, ∃ c : ℝ, χ =ᶠ[𝓝 z.2] fun _ => c) : FlatCut P χ := by
  refine ⟨hs,hk,?_⟩
  intro z hz
  obtain ⟨c,hc⟩ := h z hz
  rw [hc.eq_of_nhds]
  exact hc

def FlatCut.grad (h : FlatCut P χ) (c : Ix) : Flux.Test (sites P) :=
  ⟨Flux.partialD c χ,Flux.d_smooth c h.smooth,Flux.d_compact c h.compact,by
    rintro _ ⟨z,hz,rfl⟩
    exact Flux.d_constant c (h.flat z hz)⟩

lemma FlatCut.scale (h : FlatCut P χ) (a : ℝ) : FlatCut P (fun x => a * χ x) := by
  refine ⟨contDiff_const.mul h.smooth,h.compact.mul_left,?_⟩
  intro z hz
  filter_upwards [h.flat z hz] with y hy
  rw [hy]

lemma FlatCut.add (h : FlatCut P χ) (g : FlatCut P ψ) :
    FlatCut P (fun x => χ x + ψ x) := by
  refine ⟨h.smooth.add g.smooth,h.compact.add g.compact,?_⟩
  intro z hz
  filter_upwards [h.flat z hz,g.flat z hz] with y hy hy'
  rw [hy,hy']

lemma FlatCut.zero (P : Config r) : FlatCut P (fun _ => 0) :=
  ⟨contDiff_const,HasCompactSupport.zero,fun _ _ => EventuallyEq.rfl⟩

open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {M : Multiplet F r} {A : StressTensor F}

def pointStress (J : M.Contains A) (hw : F.Fixed) (hp : Simple P) :
    Flux.ClassicalStress (sites P) where
  T := J.component P
  smooth i j q hq := (J.component_analytic hw hp i j q (away hq)).contDiffAt
  symm i j _ hq := J.symmetric hw hp (away hq) i j
  conservation j _ hq := J.conserved hw hp (away hq) j

def term (J : M.Contains A) (P : Config r) (χ : Four → ℝ) (c : Ix) (x : Four) :=
  (Flux.partialD c χ x : ℂ) * J.component P 0 c x

def pointFlux (J : M.Contains A) (P : Config r) (χ : Four → ℝ) :=
  ∑ c : Ix, ∫ x, term J P χ c x

lemma term_int (J : M.Contains A) (hw : F.Fixed) (hp : Simple P)
    (h : FlatCut P χ) (c : Ix) : Integrable (term J P χ c) :=
  ((pointStress J hw hp).smooth 0 c).cont.int (h.grad c)

lemma weak_flux (J : M.Contains A) (hw : F.Fixed) (hp : Simple P)
    (h : FlatCut P χ) :
    (pointStress J hw hp).weak.flux 0 h.grad = pointFlux J P χ := by
  simp only [Flux.Stress.flux,Flux.ClassicalStress.apply]
  rfl

theorem equal_flux (J : M.Contains A) (hw : F.Fixed) (hp : Simple P)
    (h : FlatCut P χ) (g : FlatCut P ψ) (he : ∀ z ∈ P, χ z.2 = ψ z.2) :
    pointFlux J P χ = pointFlux J P ψ := by
  let f : Flux.Test (sites P) := ⟨fun x => χ x - ψ x,h.smooth.sub g.smooth,by
    simp only [sub_eq_add_neg]
    exact h.compact.add g.compact.neg,by
      rintro _ ⟨z,hz,rfl⟩
      filter_upwards [h.flat z hz,g.flat z hz] with y hy hy'
      rw [hy,hy',he z hz,sub_self]⟩
  have hd (c : Ix) : (Flux.calculus (sites P)).D c f = h.grad c - g.grad c := by
    apply Subtype.ext
    funext y
    change fderiv ℝ (fun x => χ x - ψ x) y (Flux.axis c) =
      fderiv ℝ χ y (Flux.axis c) - fderiv ℝ ψ y (Flux.axis c)
    rw [fderiv_fun_sub (h.smooth.differentiable (by simp) y) (g.smooth.differentiable (by simp) y)]
    rfl
  have hc := (pointStress J hw hp).weak.conserved 0 f
  simp only [hd,map_sub,Finset.sum_sub_distrib] at hc
  rw [← weak_flux J hw hp h,← weak_flux J hw hp g]
  exact sub_eq_zero.mp hc

lemma scale_flux (J : M.Contains A) (P : Config r) (h : FlatCut P χ) (a : ℝ) :
    pointFlux J P (fun x => a * χ x) = a • pointFlux J P χ := by
  rw [pointFlux,pointFlux,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have hz : Flux.partialD c (fun _ => a) x = 0 := by simp [Flux.partialD]
  rw [term,Flux.d_mul c contDiff_const h.smooth,hz,mul_zero,add_zero,
    Complex.ofReal_mul,mul_assoc,Complex.real_smul]
  rfl

lemma add_flux (J : M.Contains A) (hw : F.Fixed) (hp : Simple P)
    (h : FlatCut P χ) (g : FlatCut P ψ) :
    pointFlux J P (fun x => χ x + ψ x) = pointFlux J P χ + pointFlux J P ψ := by
  simp only [pointFlux,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← integral_add (term_int J hw hp h c) (term_int J hw hp g c)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [term,Flux.partialD,fderiv_fun_add (h.smooth.differentiable (by simp) x)
    (g.smooth.differentiable (by simp) x),add_apply,Complex.ofReal_add,add_mul]

lemma zero_flux (J : M.Contains A) (P : Config r) :
    pointFlux J P (fun _ => 0) = 0 := by
  simp [pointFlux,term,Flux.partialD]

theorem sum_flux {ι : Type} (J : M.Contains A) (hw : F.Fixed) (hp : Simple P)
    {f : ι → Four → ℝ} (h : ∀ i, FlatCut P (f i)) (s : Finset ι) :
    FlatCut P (fun x => ∑ i ∈ s, f i x) ∧
    pointFlux J P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, pointFlux J P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,zero_flux,and_true]; exact FlatCut.zero _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).add ih.1,(add_flux J hw hp (h i) ih.1).trans (congrArg _ ih.2)⟩

/-- A collection of local cutoffs with Kronecker values gives the
flux of any smooth compact separator with the same prescribed values. -/
theorem assemble_flux (J : M.Contains A) (hw : F.Fixed)
    {u : Fin n → Args r} {q : Points n} (hi : Injective q)
    (g : FlatCut (pack u q) χ) {f : Fin n → Four → ℝ}
    (h : ∀ i, FlatCut (pack u q) (f i))
    (hv : ∀ i j, f i (q j) = if i = j then 1 else 0) :
    pointFlux J (pack u q) χ =
      ∑ i, χ (q i) • pointFlux J (pack u q) (f i) := by
  have hp := (simple_pack (u := u)).mpr hi
  obtain ⟨h₁,h₂⟩ := sum_flux J hw hp (fun i => (h i).scale (χ (q i))) Finset.univ
  refine (equal_flux J hw hp g h₁ ?_).trans
    (h₂.trans (Finset.sum_congr rfl (fun i _ => scale_flux J _ (h i) _)))
  intro z hz
  obtain ⟨j,rfl⟩ := mem_pack.mp hz
  simp [hv]

end SpinGap.Pilot.ChargeBoundary
