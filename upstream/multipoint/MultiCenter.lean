module

public import MultiIntegrals

@[expose] public section

/-! Vacuum subtraction with its own discrete flag on each copy of the word. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open Pairing
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {a : Axis}

/-- The empty configuration replaces the original word when the
corresponding independent vacuum flag is set. -/
def slot (b : Bool) (F : Config r) := if b then 0 else F

def factor (b : Bool) (z : ℂ) := if b then -z else 1

variable {X : Type} [TopologicalSpace X] {P : X → Config r}

def choices (P : X → Config r) (p : X × Bool) := slot p.2 (P p.1)

lemma Corner.slot (h : Corner a F) (b : Bool) : Corner a (Multi.slot b F) := by
  cases b
  · exact h
  · exact empty_corner _

lemma Upper.slot (h : Upper F) (b : Bool) : Upper (Multi.slot b F) := by
  cases b
  · exact h
  · exact TensorWightman.QFT.Wightman.Multiplet.upper_empty

lemma Moving.choices (h : Moving P) : Moving (Multi.choices P) := by
  intro p
  have h₁ : Moving (fun q : X × Bool => slot p.2 (P q.1)) := by
    cases p with | mk x b =>
      cases b
      · exact h.comp continuous_fst
      · exact moving_const _
  obtain ⟨n,u,z,hz,he⟩ := h₁ p
  refine ⟨n,u,z,hz,?_⟩
  have hf : ∀ᶠ q in 𝓝 p, q.2 = p.2 :=
    continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_discrete ({p.2} : Set Bool)).mem_nhds (mem_singleton p.2))
  filter_upwards [he,hf] with q hq hq'
  rw [Multi.choices,hq',hq]

lemma bool_integral {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : Bool → B) :
    (∫ b, f b ∂Measure.count) = f true + f false := by
  rw [integral_fintype (f := f) (compact_int Measure.count continuous_of_discreteTopology),Fintype.sum_bool]
  simp

abbrev WithVacuum {Y : Type} [MeasurableSpace Y] (μ : Measure Y) :=
  μ.prod (Measure.count : Measure Bool)

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

variable {Y : Type} [TopologicalSpace Y] {P : Y → Config r} {c : Y → ℂ}

def coefficients (P : Y → Config r) (c : Y → ℂ) (p : Y × Bool) :=
  c p.1 * factor p.2 (M.evaluate (P p.1))

lemma coefficients_cont (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Simple (P x)) : Continuous (M.coefficients P c) := by
  apply continuous_prod_of_discrete_right.mpr
  intro b
  cases b
  · exact hc.mul continuous_const
  · exact hc.mul (M.moving_eval hw h hp).neg

lemma center (hw : W.Fixed) {F : Config r} (h : Upper F) :
    (∫ b : Bool, factor b (M.evaluate F) • M.os (slot b F) ∂Measure.count) =
    d.o.Q (M.os F) := by
  rw [bool_integral]
  change -M.evaluate F • M.os 0 + (1:ℂ) • M.os F = M.os F - d.o.P (M.os F)
  rw [M.os_empty hw,one_smul,neg_smul,d.o.project,← M.vacuum_eval hw h,sub_eq_add_neg,add_comm]
  rfl

variable [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

def superpose (P : Y → Config r) (c : Y → ℂ) := ∫ y, c y • M.os (P y) ∂μ

theorem center_avg (hw : W.Fixed) (h : Moving P) (hc : Continuous c) (hp : ∀ y, Upper (P y)) :
    M.superpose (WithVacuum μ) (choices P) (M.coefficients P c) =
    d.o.Q (M.superpose μ P c) := by
  have hc' := M.coefficients_cont hw h hc (fun x => (hp x).1)
  have h' := M.moving_os hw h.choices (fun p => Upper.slot (hp p.1) p.2)
  have hi := compact_int μ (hc.fun_smul (M.moving_os hw h hp))
  unfold superpose
  rw [integral_prod _ (compact_int (WithVacuum μ) (hc'.fun_smul h')),← d.o.Q.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [coefficients,choices,mul_smul,integral_smul,M.center hw (hp y),_root_.map_smul]

variable {a : Axis} {s : ℝ}

lemma corners {ι : Type} {P : ι → Config r} (hp : ∀ x, Corner a (P x)) :
    ∀ p, Corner a (choices P p) :=
  fun p => (hp p.1).slot p.2

def centeredLeft (a : Axis) (s : ℝ) (P : Y → Config r) (c : Y → ℂ) :=
  M.avgLeft (WithVacuum μ) a s (choices P) (M.coefficients P c)

def centeredFixed (a : Axis) (P : Y → Config r) (c : Y → ℂ) :=
  M.avgJoint (WithVacuum μ) a (choices P) (M.coefficients P c)

theorem centered_double (A : StressTensor W) (hw : W.Fixed)
    (h : Moving P) (hc : Continuous c) (hp : ∀ x, Corner a (P x)) (hs : 0 ≤ s) :
    ⟪M.centeredLeft μ a s P c,M.centeredLeft μ a s P c⟫_ℂ =
    ⟪M.centeredFixed μ a P c,A.input.R.U 0 s (M.centeredFixed μ a P c)⟫_ℂ :=
  M.avg_double (WithVacuum μ) A hw h.choices
    (M.coefficients_cont hw h hc (fun x => (hp x).upper.1)) (corners hp) hs

/-- The unintegrated middle insertion can itself be any configuration.
The product measure includes the two independent projection flags. -/
def profile (s : ℝ) (P : Y → Config r) (c : Y → ℂ) (H : Config r) : ℂ :=
  ∫ p, conj (M.coefficients P c p.1) * M.coefficients P c p.2 *
    M.evaluate (Multi.pair s (choices P p.1) (choices P p.2) + H)
    ∂(WithVacuum μ).prod (WithVacuum μ)

theorem centered_insert (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Corner a (P x)) (hs : 0 ≤ s) {H : Config r} (hi : Ahead a H) :
    ⟪M.centeredLeft μ a s P c,M.axisState a H⟫_ℂ = M.profile μ s P c H :=
  M.avg_insert (WithVacuum μ) hw h.choices
    (M.coefficients_cont hw h hc (fun x => (hp x).upper.1)) (corners hp) hs hi

end SpinGap.Pilot.Wightman.Multiplet
