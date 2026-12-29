module

public import WardAverage
public import WardPair
public import WardHeat
public import MultiCorrelation

@[expose] public section

open scoped ContDiff

/-! Commuting the common translation derivative with compact smearing.
Use the bounded operator at positive separation for both the individual
matrix elements and the superposition. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary Multi
open Fields (Args)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {M : Multiplet F.system rank} {i : Fin n} {u : Fin n → Args rank} {q : Points n}
    {a : Four} {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

open scoped ComplexConjugate
open Multiplet.Contains (weights)
variable {s : ℝ}

theorem pair_flux (C : F.Components r) (J : M.Contains A.tensor)
    {P Q : Config rank} (hp : Upper P) (hq : Upper Q) (hs : 0 < s)
    (h : ∀ e ∈ Multi.pair s P Q, A.Charged (M.label e.1))
    {χ : Four → ℝ} (hχ : ContDiff ℝ ∞ χ) (hkχ : HasCompactSupport χ)
    (hc : ∀ e ∈ Multi.pair s P Q, χ =ᶠ[𝓝 e.2] fun _ => if 0 < e.2.1 then 1 else 0) :
    pointFlux J (Multi.pair s P Q) χ =
      ⟪M.os P,A.tensor.input.R.heatDerivative s (M.os Q)⟫_ℂ := by
  have hw := (C.family.generators C.span).fixed
  apply (pair_derivative C J hp hq hs h hχ hkχ hc).unique
  apply (A.tensor.input.R.heat_matrix hs (M.os P) (M.os Q)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact M.delay_read A.tensor hw hp hq ht.le

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {P : Y → Config rank} {w : Y → ℂ}

lemma profile_rate (A : F.CompactStress) (M : Multiplet F.system rank) (hw : F.system.Fixed)
    (hm : Moving P) (hc : Continuous w) (hp : ∀ y, Upper (P y)) (hs : 0 < s) :
    HasDerivAt (fun t => M.profile μ t P w 0)
      (∫ p : Copies Y, weights M P w p *
        ⟪M.os (choices P p.1),A.tensor.input.R.heatDerivative s (M.os (choices P p.2))⟫_ℂ
        ∂doubles μ) s := by
  let v := d.o.Q (M.superpose μ P w)
  let T := A.tensor.input.R.heatDerivative s
  have hd : HasDerivAt (fun t => M.profile μ t P w 0) ⟪v,T v⟫_ℂ s := by
    apply (A.tensor.input.R.heat_matrix hs v v).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with t ht
    exact M.profile_empty A.tensor μ hw hm hc hp ht.le
  let g := choices P
  let a := M.coefficients P w
  have hg (x : Y × Bool) : Upper (g x) := Upper.slot (hp x.1) x.2
  have hf : Continuous (fun x => a x • M.os (g x)) :=
    (M.coefficients_cont hw hm hc (fun y => (hp y).1)).smul (M.moving_os hw hm.choices hg)
  have he : ⟪v,T v⟫_ℂ = ∫ p : Copies Y, weights M P w p *
      ⟪M.os (choices P p.1),T (M.os (choices P p.2))⟫_ℂ ∂doubles μ := by
    dsimp only [v]
    rw [← M.center_avg μ hw hm hc hp,Multiplet.superpose,Multiplet.inner_heat_average _ hf]
    apply integral_congr_ae
    filter_upwards with p
    simp only [a,g,weights,_root_.map_smul,inner_smul_left,inner_smul_right]
    ring
  rw [he] at hd
  exact hd

variable [T2Space Y]

theorem profile_ward (C : F.Components r) (J : M.Contains A.tensor)
    (hm : Moving P) (hc : Continuous w) (hp : ∀ y, Upper (P y)) (hs : 0 < s)
    (h : ∀ p, ∀ e ∈ pairs P s p, A.Charged (M.label e.1))
    (v : Flux.WardCut (locus (pairs P s))) :
    HasDerivAt (fun t => M.profile μ t P w 0)
      (∑ c, Flux.eval (v.grad c) (J.stress μ P w s 0 c)) s := by
  have hw := (C.family.generators C.span).fixed
  have hv (p) (e) (he : e ∈ pairs P s p) :
      v.χ =ᶠ[𝓝 e.2] fun _ => if 0 < e.2.1 then 1 else 0 :=
    v.values _ ⟨p,e,he,rfl⟩
  have hf (p) := FlatCut.of_values v.smooth v.compact (P := pairs P s p)
    (fun e he => ⟨_,hv p e he⟩)
  have hu (x : Y × Bool) : Upper (choices P x) := Upper.slot (hp x.1) x.2
  have he (p : Copies Y) :
      pointFlux J (pairs P s p) v.χ =
        ⟪M.os (choices P p.1),A.tensor.input.R.heatDerivative s (M.os (choices P p.2))⟫_ℂ :=
    pair_flux C J (hu p.1) (hu p.2) hs (h p) v.smooth v.compact (hv p)
  have ha := average_flux (doubles μ) J hw (hm.pairs s) (simple_pairs hp hs.le) hf
    v.compact (Multiplet.Contains.weights_cont M hw hm hc hp)
  have hd := profile_rate μ A M hw hm hc hp hs
  simp_rw [← he] at hd
  rw [ha] at hd
  exact hd

end SpinGap.Pilot.Wightman.FieldsOn
