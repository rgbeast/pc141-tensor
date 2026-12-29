module

public import PC141Closure
public import TensorWightman.FiniteConvergence
public import LimitsEndpoint

@[expose] public section

/-!
# Interior probe thresholds and fourth-order limits

At each strictly interior threshold, only arbitrarily late occurrences
of an admissible theory with that threshold are needed. Diagonal upper
bounds give a certified cluster point for arbitrary species and a
subsequential limit for countably many species. Convergence of selected
reflection entries suffices for all orders through four.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData

namespace PC141.Tensor
open Fields (Index)
open EuclideanStates
variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D B : Kernels r} {ht : r t = 2}
    {δ b : ℝ} {A : ℕ → Kernels r}

theorem Certified.lower (h : Certified ht D δ) (hb : 0 < b) (hbd : b ≤ δ) :
    Certified ht D b :=
  ⟨hb,h.axioms,h.tests,SpinGap.Pilot.Limits.below hb hbd h.spin⟩

theorem Certified.transfer (h : Certified ht D δ) (k : WightmanAxioms B)
    (he : SameThrough D B 4) : Certified ht B δ :=
  ⟨h.positive,k,h.tests.transfer he,((probe_transfer ht he).2 δ).mp h.spin⟩

theorem Certified.often (w : WeakLimit A atTop D)
    (hf : ∃ᶠ k in atTop, Certified ht (A k) δ) : Certified ht D δ := by
  obtain ⟨φ,hφ,hs⟩ := extraction_of_frequently_atTop hf
  have ha : Approximants ht (fun k => A (φ k)) δ :=
    ⟨(hs 0).positive,fun k => (hs k).axioms,fun k => (hs k).tests,fun k => (hs k).spin⟩
  exact ha.closed fun i F => (w i F).comp hφ.tendsto_atTop

/-- Every strictly interior threshold is certified frequently. The
indices may depend on the threshold. A net is also allowed. -/
structure InteriorCutsAt {I : Type} (ht : r t = 2) (A : I → Kernels r)
    (L : Filter I) (δ : ℝ) : Prop where
  positive : 0 < δ
  often : ∀ b : ℝ, 0 < b → b < δ → ∃ᶠ k in L, Certified ht (A k) b

namespace InteriorCutsAt

variable {I : Type} {A : I → Kernels r} {L : Filter I}
    (h : InteriorCutsAt ht A L δ)

include h

/-- The sets of indices shrink as the threshold increases. They select
a single ultrafilter that retains every interior cut. -/
theorem select :
    ∃ u : Ultrafilter I, ↑u ≤ L ∧
      ∀ b : ℝ, 0 < b → b < δ → ∀ᶠ k in u, Certified ht (A k) b := by
  let b₀ : Ioo 0 δ := ⟨δ/2,half_pos h.positive,half_lt_self h.positive⟩
  let : Nonempty (Ioo 0 δ) := ⟨b₀⟩
  let H := fun b : Ioo 0 δ => L ⊓ 𝓟 {k | Certified ht (A k) b}
  have hd : Directed (· ≥ ·) H := by
    intro b c
    let e : Ioo 0 δ := ⟨max b.val c.val,
      b.property.1.trans_le (le_max_left _ _),max_lt b.property.2 c.property.2⟩
    refine ⟨e,inf_le_inf_left L (principal_mono.mpr ?_),
      inf_le_inf_left L (principal_mono.mpr ?_)⟩
    · exact fun _ hk => Certified.lower hk b.property.1 (le_max_left _ _)
    · exact fun _ hk => Certified.lower hk c.property.1 (le_max_right _ _)
  have : (iInf H).NeBot := iInf_neBot_of_directed' hd fun b =>
    frequently_iff_neBot.mp (h.often b b.property.1 b.property.2)
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (iInf H)
  refine ⟨u,(hu.trans (iInf_le H b₀)).trans inf_le_left,fun b hb he => ?_⟩
  exact le_principal_iff.mp ((hu.trans (iInf_le H ⟨b,hb,he⟩)).trans inf_le_right)

/-- Indices outside all certified sets need not be Wightman theories.
On an ultrafilter retaining the half cut one can restrict the bounds to
certified indices before applying compactness. -/
theorem cluster_point (hd : DiagonalBounds A) :
    ∃ (u : Ultrafilter I) (D : Kernels r), ↑u ≤ L ∧ WeakLimit A u D ∧ Certified ht D δ := by
  classical
  obtain ⟨u,hu,hs⟩ := h.select
  have hp := half_pos h.positive
  have he := half_lt_self h.positive
  have ha := hs _ hp he
  obtain ⟨k₀,h₀⟩ := ha.exists
  let g : I → I := fun i => if Certified ht (A i) (δ/2) then i else k₀
  have hw : ∀ i, WightmanAxioms (A (g i)) := by
    intro i
    dsimp only [g]
    split
    · next hi => exact hi.axioms
    · exact h₀.axioms
  have hg : ∀ᶠ i in u, g i = i := ha.mono fun _ hi => ite_eq_left hi
  have hb : DiagonalBounds (fun i => A (g i)) := by
    intro p
    obtain ⟨C,hC⟩ := hd p
    exact ⟨C,fun i => hC (g i)⟩
  obtain ⟨D,w⟩ := ProductBounds.ultralimit (hb.products hw) u
  have w' : WeakLimit A u D := by
    intro n i F
    exact (w i F).congr' (hg.mono fun j hj => by dsimp only; rw [hj])
  have hh (b : ℝ) (hb : 0 < b) (he : b < δ) := Certified.closed w' (hs b hb he)
  have a := hh _ hp he
  exact ⟨u,D,hu,w',h.positive,a.axioms,a.tests,SpinGap.Pilot.Limits.endpoint
    h.positive (fun b hb he => (hh b hb he).spin)⟩

/-- An admissible target inherits every interior cut from four weak
orders. The closures for different cuts can use different filters. -/
theorem certify (k : WightmanAxioms B) (w : WeakLimitThrough A L B 4) :
    Certified ht B δ := by
  have g (b : ℝ) (hb : 0 < b) (he : b < δ) : Certified ht B b := by
    let H := L ⊓ 𝓟 {i | Certified ht (A i) b}
    have : H.NeBot := frequently_iff_neBot.mp (h.often b hb he)
    exact Certified.closed_through (w.along (H := H) inf_le_left) k
      (le_principal_iff.mp inf_le_right)
  have a := g _ (half_pos h.positive) (half_lt_self h.positive)
  exact ⟨h.positive,k,a.tests,SpinGap.Pilot.Limits.endpoint h.positive
    (fun b hb he => (g b hb he).spin)⟩

/-- No uniform bound is used beyond the two- and four-point diagonals.
Away from indices witnessing the cuts, kinematics suffices. -/
theorem certify_entries (hd : DiagonalThrough A 2) (ha : ∀ i, Kinematics (A i))
    (k : WightmanAxioms B) {V : Windows (Index r)} {R : ℕ → ℕ → Prop}
    (hc : CoversOrders R 4) (he : EntryLimit A L B V R) : Certified ht B δ :=
  h.certify k (he.weak_through hc (hd.products ha) (Eventually.of_forall ha) k.kinematics)

/-- Selected reflection entries through order four give a certified
completion, and every admissible completion has the same low orders.
The filter can have arbitrary cofinality. -/
theorem completion (hd : DiagonalBounds A) (ha : ∀ i, Kinematics (A i))
    {V : Windows (Index r)} {R : ℕ → ℕ → Prop} (hc : CoversOrders R 4)
    (he : EntryLimits A L V R) :
    ∃ D : Kernels r, Certified ht D δ ∧ WeakLimitThrough A L D 4 ∧
      ∀ B : Kernels r, WightmanAxioms B → WeakLimitThrough A L B 4 →
        SameThrough D B 4 ∧ Certified ht B δ := by
  obtain ⟨u,D,hu,w,g⟩ := h.cluster_point hd
  have : L.NeBot := neBot_of_le hu
  have hw : WeakLimitThrough A L D 4 := (he.realized hu w).weak hc
    (hd.products_of_kinematics ha) (Eventually.of_forall ha) g.axioms.kinematics
  refine ⟨D,g,hw,fun B k v => ?_⟩
  exact ⟨hw.unique v,g.transfer k (hw.unique v)⟩

end InteriorCutsAt

/-- No single index has to attain the final threshold. -/
abbrev InteriorCuts (ht : r t = 2) (A : ℕ → Kernels r) (δ : ℝ) :=
  InteriorCutsAt ht A atTop δ

namespace InteriorCuts

theorem of_thresholds {d : ℕ → ℝ} (hδ : 0 < δ)
    (hd : Tendsto d atTop (𝓝 δ)) (ha : ∀ k, Certified ht (A k) (d k)) :
    InteriorCuts ht A δ := by
  refine ⟨hδ,fun b hb he => ?_⟩
  exact ((hd.eventually (lt_mem_nhds he)).mono fun k hk => (ha k).lower hb hk.le).frequently

variable (h : InteriorCuts ht A δ)
include h

theorem limit (w : WeakLimit A atTop D) : Certified ht D δ := by
  have g (b : ℝ) (hb : 0 < b) (he : b < δ) := Certified.often w (h.often b hb he)
  have a := g (δ/2) (half_pos h.positive) (half_lt_self h.positive)
  exact ⟨h.positive,a.axioms,a.tests,SpinGap.Pilot.Limits.endpoint h.positive
    (fun b hb he => (g b hb he).spin)⟩

theorem product (hp : ProductLimits A) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ Certified ht D δ := by
  obtain ⟨D,w⟩ := hp.exists_limit
  exact ⟨D,⟨w,h.limit w⟩,fun _ hb => WeakLimit.unique hb.1 w⟩

theorem diagonal :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, WightmanAxioms (A (φ k))) ∧
      ∀ b : ℝ, 0 < b → b < δ → ∀ᶠ k in atTop, Certified ht (A (φ k)) b := by
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictMono_tendsto' h.positive
  obtain ⟨φ,hφ,hg⟩ := extraction_forall_of_frequently
    (P := fun n k => Certified ht (A k) (u n)) (fun n => h.often _ (hu n).1 (hu n).2)
  refine ⟨φ,hφ,fun k => (hg k).axioms,fun b hb he => ?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds he)] with k hk
  exact (hg k).lower hb hk.le

theorem compactness [Countable Tag] (hd : DiagonalBounds A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ Certified ht D δ := by
  obtain ⟨φ,hφ,ha,hg⟩ := h.diagonal
  have hh : DiagonalBounds (fun k => A (φ k)) := by
    intro l
    obtain ⟨C,hC⟩ := hd l
    exact ⟨C,fun k => hC (φ k)⟩
  have hp : ProductBounds (fun k => A (φ k)) := hh.products ha
  obtain ⟨ψ,hψ,D,w⟩ := hp.compactness
  have ht' : InteriorCuts ht (fun k => A (φ (ψ k))) δ :=
    ⟨h.positive,fun b hb he => (hψ.tendsto_atTop.eventually (hg b hb he)).frequently⟩
  exact ⟨φ ∘ ψ,hφ.comp hψ,D,w,ht'.limit w⟩

theorem nontrivial [Countable Tag] (hd : DiagonalBounds A) (l : ComponentList r)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᶠ k in atTop, c ≤ ‖variance (A k) l‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ Certified ht D δ ∧
      ∀ U : Set H4, IsOpen U → U.Nonempty → LocalExcitation D U := by
  obtain ⟨φ,hφ,D,w,g⟩ := h.compactness hd
  have he := w.nontrivial hc l (hφ.tendsto_atTop.eventually hl)
  exact ⟨φ,hφ,D,w,g,fun U ho hu => (g.axioms.local_excitation ho hu).mp he⟩

/-- The prescribed-target theorem uses no input above order four. -/
theorem finite_reflected (hd : DiagonalThrough A 2)
    {ha : ∀ k, WightmanAxioms (A k)} {k : WightmanAxioms B}
    {V : Windows (Index r)} (hg : GramConvergence ha k V 2) :
    Certified ht B δ :=
  h.certify_entries hd (fun i => (ha i).kinematics) k (rectangle_covers 2 2) hg.entries

theorem finite_gap (hd : DiagonalThrough A 2)
    {ha : ∀ k, WightmanAxioms (A k)} {k : WightmanAxioms B}
    {V : Windows (Index r)} (hg : GramConvergence ha k V 2)
    {M : Model (Space r)} (m : Represents B M) : Gap M δ :=
  (h.finite_reflected hd hg).gap m

theorem reflected (hd : DiagonalBounds A)
    {ha : ∀ k, WightmanAxioms (A k)} {k : WightmanAxioms B}
    {V : Windows (Index r)} (hg : GramConvergence ha k V 2) :
    Certified ht B δ :=
  h.finite_reflected (hd.through 2) hg

theorem reflected_gap (hd : DiagonalBounds A)
    {ha : ∀ k, WightmanAxioms (A k)} {k : WightmanAxioms B}
    {V : Windows (Index r)} (hg : GramConvergence ha k V 2)
    {M : Model (Space r)} (m : Represents B M) : Gap M δ :=
  (h.reflected hd hg).gap m

/-- Convergence of the original sequence through order four needs
no auxiliary common positive lower bound on the physical mass. -/
theorem fourth_completion (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (V : Windows (Index r))
    (he : ∀ s t : Sample V, s.1 ≤ 2 → t.1 ≤ 2 →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, Certified ht D δ ∧ WeakThrough A D 4 ∧
      ∀ B : Kernels r, WightmanAxioms B → WeakThrough A B 4 →
        SameThrough D B 4 ∧ Certified ht B δ :=
  h.completion hd (fun i => (ha i).kinematics) (rectangle_covers 2 2)
    (entry_limits_of_gram ha V 2 he)

/-- Only the five pairs (0,0), (0,1), (1,1), (1,2), (2,2) are needed. -/
theorem balanced_completion (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (V : Windows (Index r))
    (he : ∀ s t : Sample V, Balanced 4 s.1 t.1 →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, Certified ht D δ ∧ WeakThrough A D 4 ∧
      ∀ B : Kernels r, WightmanAxioms B → WeakThrough A B 4 →
        SameThrough D B 4 ∧ Certified ht B δ := by
  apply h.completion (V := V) hd (fun i => (ha i).kinematics) (balanced_covers 4)
  intro s t hst
  rw [reflectionEntries ha]
  exact he s t hst

end InteriorCuts

theorem Approximants.interior (h : Approximants ht A δ) : InteriorCuts ht A δ := by
  refine ⟨h.positive,fun b hb he => ?_⟩
  exact (Eventually.of_forall fun k =>
    (show Certified ht (A k) δ from ⟨h.positive,h.axioms k,h.tests k,h.spin k⟩).lower
      hb he.le).frequently

/-- A fixed threshold is a special case of interior cuts. -/
theorem Approximants.fourth_completion (h : Approximants ht A δ)
    (hd : DiagonalBounds A) (V : Windows (Index r))
    (he : ∀ s t : Sample V, s.1 ≤ 2 → t.1 ≤ 2 →
      ∃ z, Tendsto (fun k => ((h.axioms k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, Certified ht D δ ∧ WeakThrough A D 4 ∧
      ∀ B : Kernels r, WightmanAxioms B → WeakThrough A B 4 →
        SameThrough D B 4 ∧ Certified ht B δ :=
  h.interior.fourth_completion hd h.axioms V he

end PC141.Tensor
