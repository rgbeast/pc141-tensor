module

public import PC141Limits
public import ReehFour

@[expose] public section

/-!
# Closure of the full stress normalization

The Reeh–Schlieder argument in the upstream PC-141 library propagates
the Ward identity from an arbitrarily small neighborhood to a fixed
window. This removes the uniformity assumption in the weak limit.
-/

noncomputable section
open Function Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (component)
open SpinGap.Pilot.ChargeBoundary (NearZero near_mem)
open SpinGap.Pilot.Reeh (Window fixed_action check_iff charge_test)

namespace PC141.Tensor
open Fields (Index)
open Corr (SpaceTest)
variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2}
    {δ : ℝ} {A : ℕ → Kernels r}

/-- The same two test regions work for every component of every theory. -/
theorem LowOrders.fixed (l : LowOrders ht D) (h : WightmanAxioms D)
    {a : ℝ} (ha : 0 < a) {q : Window} (hq : Window.Fits a q)
    (C : Index r) (ψ : SpaceTest) (hc : HasCompactSupport ⇑ψ)
    (hs : tsupport ψ ⊆ NearZero a) :
    squareNorm D (wardTerms (index ht 0 0) C q.test ψ) wardSigns = 0 := by
  obtain ⟨he,hl⟩ := (low_orders_iff h).mp l
  let K := tensorData h he
  let V := (theory h).space.vectors
  have hB := PC141.Tensor.charge h hl (component C) ⟨C,rfl⟩
  have hz := fixed_action (axioms h) K ha hq (component C) hB (g := ψ) ⟨hc,hs⟩
  have hw := (charge_test (SpinGap.Pilot.Reeh.system V (axioms h)) q.test_support hc).mp
    ((check_iff V).mpr hz)
  apply (ward_test h _ _ _ _ q.test_support hc).mpr
  intro u v
  simp only [← read_lift h,lift_append]
  exact hw (liftList u) (liftList v)

theorem fixed_normalization (ha : ∀ k, WightmanAxioms (A k))
    (hl : ∀ k, LowOrders ht (A k)) (C : Index r) :
    LimitingCharge A (index ht 0 0) C := by
  obtain ⟨q,hq⟩ := Window.exists_window zero_lt_one
  refine ⟨9*1,by norm_num,q.b,q.regular,q.bounded,hq.2,q.α,q.smooth,q.compact,
    hq.1.trans (Ioo_subset_Ioo (by norm_num) (by norm_num)),q.unit,
    NearZero 1,near_mem zero_lt_one,?_⟩
  intro ψ hc _ hs
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
    ((hl k).fixed (ha k) zero_lt_one hq C ψ hc hs).symm)

structure Certified (ht : r t = 2) (D : Kernels r) (δ : ℝ) : Prop where
  positive : 0 < δ
  axioms : WightmanAxioms D
  tests : LowOrders ht D
  spin : Threshold ht D δ

theorem Certified.gap (h : Certified ht D δ) {M : Model (Space r)}
    (m : Represents D M) : Gap M δ :=
  low_gap m (fun _ _ => rfl) h.tests h.positive h.spin

theorem Certified.charge (h : Certified ht D δ) : Charge ht D :=
  ((low_orders_iff h.axioms).mp h.tests).2

/-- Given an admissible target, convergence through order four suffices
for all stress and threshold tests. No bounds at other orders enter. -/
theorem Certified.closed_through {I : Type} {A : I → Kernels r} {L : Filter I} [L.NeBot]
    (w : WeakLimitThrough A L D 4) (hw : WightmanAxioms D)
    (ha : ∀ᶠ k in L, Certified ht (A k) δ) : Certified ht D δ := by
  obtain ⟨_,hδ⟩ := ha.exists
  refine ⟨hδ.positive,hw,⟨?_,?_,?_⟩,threshold_closed_through (w.mono (by decide)) hw
    (ha.mono fun _ hk => ⟨hk.axioms,hk.spin⟩)⟩
  · intro i j f hf
    have hn : ∀ a b, (symmetryTerms ht i j f a).length +
        (symmetryTerms ht i j f b).length ≤ 4 := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [symmetryTerms]
    exact tendsto_nhds_unique (w.squares hn _) (tendsto_const_nhds.congr'
      (ha.mono fun _ hk => (hk.tests.symmetry i j f hf).symm))
  · intro j f hf
    have hn : ∀ a b, (divergenceTerms ht j f a).length +
        (divergenceTerms ht j f b).length ≤ 4 := fun _ _ => (by decide : 1+1 ≤ 4)
    exact tendsto_nhds_unique (w.squares hn _) (tendsto_const_nhds.congr'
      (ha.mono fun _ hk => (hk.tests.conservation j f hf).symm))
  · intro C
    obtain ⟨q,hq⟩ := Window.exists_window zero_lt_one
    refine ⟨9*1,by norm_num,q.b,q.regular,q.bounded,hq.2,q.α,q.smooth,q.compact,
      hq.1.trans (Ioo_subset_Ioo (by norm_num) (by norm_num)),q.unit,
      NearZero 1,near_mem zero_lt_one,?_⟩
    intro ψ hc _ hs
    have hn := ward_length (index ht 0 0) C q.test ψ
    exact tendsto_nhds_unique (w.squares (fun i j => Nat.add_le_add (hn i) (hn j)) wardSigns)
      (tendsto_const_nhds.congr'
        (ha.mono fun _ hk => (hk.tests.fixed hk.axioms zero_lt_one hq C ψ hc hs).symm))

/-- For a full weak limit the gap obtained on the approximants supplies
the Wightman axioms before the finite-order tests are transferred. -/
theorem Certified.closed {I : Type} {A : I → Kernels r} {L : Filter I} [L.NeBot]
    (w : WeakLimit A L D) (ha : ∀ᶠ k in L, Certified ht (A k) δ) : Certified ht D δ := by
  obtain ⟨_,hδ⟩ := ha.exists
  have hm : ∀ᶠ k in L, MassBound (A k) (δ/2) := by
    filter_upwards [ha] with k hk
    exact ⟨hk.axioms.reconstruct,hk.axioms.represents,(hk.gap hk.axioms.represents).mass⟩
  have hw := (w.mass_bound (half_pos hδ.positive) hm).axioms
  exact Certified.closed_through (w.through 4) hw ha

theorem Approximants.closed (h : Approximants ht A δ) (w : WeakLimit A atTop D) :
    Certified ht D δ := by
  obtain ⟨hw,hl,hs,_⟩ := h.normalized w (fixed_normalization h.axioms h.tests)
  exact ⟨h.positive,hw,hl,hs⟩

namespace Approximants
variable (h : Approximants ht A δ)

theorem along (φ : ℕ → ℕ) (h : Approximants ht A δ) :
    Approximants ht (fun k => A (φ k)) δ :=
  ⟨h.positive,fun k => h.axioms (φ k),fun k => h.tests (φ k),fun k => h.spin (φ k)⟩

include h

theorem certified_subsequence [Countable Tag] (hd : DiagonalBounds A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ Certified ht D δ := by
  obtain ⟨φ,hφ,D,w,_⟩ := h.compactness hd
  exact ⟨φ,hφ,D,w,(h.along φ).closed w⟩

theorem certified_nontrivial [Countable Tag] (hd : DiagonalBounds A) (l : ComponentList r)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᶠ k in atTop, c ≤ ‖variance (A k) l‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ Certified ht D δ ∧
      ∀ U : Set H4, IsOpen U → U.Nonempty → LocalExcitation D U := by
  obtain ⟨φ,hφ,D,w,_,_,he⟩ := h.nontrivial hd l hc hl
  exact ⟨φ,hφ,D,w,(h.along φ).closed w,he⟩

theorem certified_limit (hp : ProductLimits A) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ Certified ht D δ := by
  obtain ⟨D,w⟩ := hp.exists_limit
  exact ⟨D,⟨w,h.closed w⟩,fun _ hb => WeakLimit.unique hb.1 w⟩

theorem certified_local (hd : DiagonalBounds A) (hl : LocalLimits A) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ Certified ht D δ := by
  obtain ⟨D,⟨w,_⟩,_⟩ := h.of_local hd hl
  exact ⟨D,⟨w,h.closed w⟩,fun _ hb => WeakLimit.unique hb.1 w⟩

open EuclideanStates

theorem certified_euclidean (hd : DiagonalBounds A) (V : Windows (Index r))
    (hs : ∀ s : Sample V, ∃ z,
      Tendsto (fun k => ((h.axioms k).sampled V).gram (emptySample V) s) atTop (𝓝 z)) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ Certified ht D δ := by
  obtain ⟨D,⟨w,_⟩,_⟩ := h.of_euclidean hd V hs
  exact ⟨D,⟨w,h.closed w⟩,fun _ hb => WeakLimit.unique hb.1 w⟩

end Approximants

end PC141.Tensor
