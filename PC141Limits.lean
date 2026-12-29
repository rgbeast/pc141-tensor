module

public import PC141Compare
public import TensorWightman.FiniteBounds

@[expose] public section

open scoped ContDiff

/-!
# The spin-two implication under limits

The input bound concerns the probe of each approximating theory.
The combination of the spin-two implication and weak compactness
produces a Wightman limit with a gap. The local charge witnesses may
depend on the approximant. A separate result states what is needed
to retain charge normalization in the limit.
-/

noncomputable section
open Function Set MeasureTheory Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open SpinGap.Pilot.Wightman.FieldsOn (probeCoefficient pulse)
open SpinGap.Pilot.ChargeBoundary (Plateau stressTest)

namespace PC141.Tensor
open Fields (Index)
open Corr (SpaceTest)
open EuclideanStates

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2}
    {δ : ℝ} {A : ℕ → Kernels r}

/-- The same rank-two species and numerical probe threshold at every index. -/
structure Approximants (ht : r t = 2) (A : ℕ → Kernels r) (δ : ℝ) : Prop where
  positive : 0 < δ
  axioms : ∀ k, WightmanAxioms (A k)
  tests : ∀ k, LowOrders ht (A k)
  spin : ∀ k, Threshold ht (A k) δ

namespace Approximants
variable (h : Approximants ht A δ)
include h

theorem uniform (k : ℕ) : MassBound (A k) (δ/2) :=
  ⟨(h.axioms k).reconstruct,(h.axioms k).represents,
    (low_gap (h.axioms k).represents (fun _ _ => rfl) (h.tests k) h.positive (h.spin k)).mass⟩

theorem weak (w : WeakLimit A atTop D) :
    WightmanAxioms D ∧ ∀ M : Model (Space r), Represents D M →
      M.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 ∧ δ/2 ∈ bounds M := by
  have hp := half_pos h.positive
  have he := w.mass_bound hp (Eventually.of_forall h.uniform)
  exact ⟨he.axioms,fun M m => ⟨he.in_model hp m,
    (M.data.mass_rayleigh_iff hp).mp (he.in_model hp m)⟩⟩

theorem compactness [Countable Tag] (hd : DiagonalBounds A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ WightmanAxioms D ∧ MassBound D (δ/2) :=
  gapped_subsequence (half_pos h.positive) h.uniform hd

theorem nontrivial [Countable Tag] (hd : DiagonalBounds A) (l : ComponentList r)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᶠ k in atTop, c ≤ ‖variance (A k) l‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ WightmanAxioms D ∧ MassBound D (δ/2) ∧
      ∀ U : Set H4, IsOpen U → U.Nonempty → LocalExcitation D U :=
  gapped_nontrivial (half_pos h.positive) h.uniform hd l hc hl

theorem of_local (hd : DiagonalBounds A) (hl : LocalLimits A) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D (δ/2) :=
  gapped_local (half_pos h.positive) h.uniform hd hl

theorem of_euclidean (hd : DiagonalBounds A) (V : Windows (Index r))
    (hs : ∀ s : Sample V, ∃ z,
      Tendsto (fun k => ((h.axioms k).sampled V).gram (emptySample V) s) atTop (𝓝 z)) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D (δ/2) :=
  gapped_windows (half_pos h.positive) h.uniform hd V hs

end Approximants

/-- A fixed admissible plateau, time smearing and neighborhood per component.
Only convergence of the squared Ward residual is required. -/
def LimitingCharge (A : ℕ → Kernels r) (T C : Index r) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : Space3 → ℝ, ∃ hb : ContDiff ℝ ∞ b, ∃ hk : HasCompactSupport b,
    Plateau b ρ ∧ ∃ α : ℝ → ℝ, ∃ hα : ContDiff ℝ ∞ α, ∃ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-ρ) ρ ∧ (∫ t, α t) = 1 ∧
      ∃ U ∈ 𝓝 (0 : H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
        (∀ z, (ψ z).im = 0) → tsupport ψ ⊆ U →
          Tendsto (fun k => squareNorm (A k)
            (wardTerms T C (stressTest α b hα hc hb hk) ψ) wardSigns) atTop (𝓝 0)

theorem limiting_charge (w : WeakLimit A atTop D) {T C : Index r} (h : LimitingCharge A T C) :
    ShortCharge D T C := by
  obtain ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,U,hU,hl⟩ := h
  exact ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,U,hU,fun ψ ha hr he =>
    tendsto_nhds_unique (w.squares _ _) (hl ψ ha hr he)⟩

theorem Approximants.equations (h : Approximants ht A δ) (w : WeakLimit A atTop D) :
    Equations ht D := by
  have hw := (h.weak w).1
  constructor
  · intro i j f hf
    apply (symmetry_test hw ht i j f hf).mp
    exact tendsto_nhds_unique (w.squares _ _) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => ((h.tests k).symmetry i j f hf).symm))
  · intro j f hf
    apply (divergence_test hw ht j f hf).mp
    exact tendsto_nhds_unique (w.squares _ _) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => ((h.tests k).conservation j f hf).symm))

open Last.Bochner (Test transform scale scale_continuous)
open SpinGap.Pilot.Wightman.FieldsOn (spinWindow)

def translateTestPair (D : Kernels r) (l m : ComponentList r) (f : Test) (x : H4) :=
  Last.Bochner.transform f x * ComponentData.coefficient D l m (scale x)

lemma pair_integrable (h : WightmanAxioms D) (l m : ComponentList r) (f : Test) :
    Integrable (translateTestPair D l m f) := by
  let M := h.reconstruct
  let u := M.ket (liftList l)
  let v := M.ket (liftList m)
  have eq : ComponentData.coefficient D l m = Cluster.pair M.data.M u v :=
    (ComponentData.coefficient_lift h l m).symm.trans
      ((h.represents.realizes h).word_coefficient _ _)
  unfold translateTestPair
  rw [eq]
  refine ((Last.Bochner.transform f).integrable.norm.mul_const (‖u‖ * ‖v‖)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((Last.Bochner.transform f).continuous.mul ((Cluster.pair_cont u
      (M.data.regular v)).comp scale_continuous)).aestronglyMeasurable
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Cluster.pair_le _ _ _ _) (norm_nonneg _)

def spinRead (ht : r t = 2) (D : Kernels r) (f : Test) :=
  let l := [(index ht 1 2,pulse 0)]
  let m := [(index ht 0 2,pulse 1)]
  (packetEval D (cutoff l l f) - packetEval D (cutoff l m f)) -
    (packetEval D (cutoff m l f) - packetEval D (cutoff m m f))

lemma spin_read (h : WightmanAxioms D) (ht : r t = 2) (f : Test) :
    spinRead ht D f =
      ∫ x, Last.Bochner.transform f x * probeCoefficient (read D) shiftTest (index ht) (scale x) := by
  let l := [(index ht 1 2,pulse 0)]
  let m := [(index ht 0 2,pulse 1)]
  have hh (a b : ComponentList r) : packetEval D (cutoff a b f) =
      ∫ x, translateTestPair D a b f x := cutoff_eval _ _ _ _
  change (packetEval D (cutoff l l f) - packetEval D (cutoff l m f)) -
    (packetEval D (cutoff m l f) - packetEval D (cutoff m m f)) = _
  have hi (a : ComponentList r) :
      Integrable (fun x => translateTestPair D a l f x - translateTestPair D a m f x) :=
    (pair_integrable h a l f).sub (pair_integrable h a m f)
  rw [hh,hh,hh,hh,← integral_sub (pair_integrable h l l f) (pair_integrable h l m f),
    ← integral_sub (pair_integrable h m l f) (pair_integrable h m m f),
    ← integral_sub (hi l) (hi m)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [translateTestPair,probeCoefficient,mul_sub]
  rfl

/-- The spin threshold is closed already at order two. -/
theorem threshold_closed_through {I : Type} {A : I → Kernels r} {L : Filter I} [L.NeBot]
    (w : WeakLimitThrough A L D 2) (h : WightmanAxioms D)
    (ha : ∀ᶠ k in L, WightmanAxioms (A k) ∧ Threshold ht (A k) δ) :
    Threshold ht D δ := by
  intro f hf hs
  change (∫ x, Last.Bochner.transform f x * probeCoefficient (read D) shiftTest (index ht) (scale x)) = 0
  rw [← spin_read h]
  have hl : Tendsto (fun k => spinRead ht (A k) f) L (𝓝 (spinRead ht D f)) :=
    ((w.packets _ le_rfl).sub (w.packets _ le_rfl)).sub ((w.packets _ le_rfl).sub (w.packets _ le_rfl))
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards [ha] with k hk
  rw [spin_read hk.1]
  exact (hk.2 f hf hs).symm

theorem threshold_closed {I : Type} {A : I → Kernels r} {L : Filter I} [L.NeBot]
    (w : WeakLimit A L D) (h : WightmanAxioms D)
    (ha : ∀ᶠ k in L, WightmanAxioms (A k) ∧ Threshold ht (A k) δ) :
    Threshold ht D δ :=
  threshold_closed_through (w.through 2) h ha

theorem Approximants.stress (h : Approximants ht A δ) (w : WeakLimit A atTop D) :
    Equations ht D ∧ Threshold ht D δ :=
  ⟨h.equations w,threshold_closed w (h.weak w).1 (Eventually.of_forall fun k =>
    ⟨h.axioms k,h.spin k⟩)⟩

theorem Approximants.normalized (h : Approximants ht A δ) (w : WeakLimit A atTop D)
    (hc : ∀ C, LimitingCharge A (index ht 0 0) C) :
    WightmanAxioms D ∧ LowOrders ht D ∧ Threshold ht D δ ∧
    ∀ M : Model (Space r), Represents D M → Gap M δ := by
  have hw := (h.weak w).1
  have hh : Charge ht D := fun C =>
    (short_charge hw _ _).mp (limiting_charge w (hc C))
  obtain ⟨hq,hs⟩ := h.stress w
  exact ⟨hw,(low_orders_iff hw).mpr ⟨hq,hh⟩,hs,fun _ m => in_model m hq hh h.positive hs⟩

end PC141.Tensor
