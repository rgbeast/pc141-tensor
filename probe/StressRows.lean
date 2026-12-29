module

public import TensorWightman.FixedOrders
public import PC141SharpTrials

@[expose] public section

/-!
# Three one-window functions suffice for the PC-141 spin test

Choose one fixed rational left insertion for each stress component.
Keep the right event variable and only the upper triangle of the
component table. The omitted transpose is recovered after extending
the chosen row to the whole pair of windows.
-/

set_option autoImplicit false
noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open Reconstruction JointVacuum ComponentData EuclideanStates
open PC141.Tensor.StressPair
open SpinGap.Pilot.Covariance (ranks)

namespace PC141.Tensor.StressRows
open Fields (Index)
open Lists (Cut)

variable {Tag I : Type} {r : Tag → ℕ} {t : Tag} {ht : r t = 2}
    {D B : Kernels r} {δ : ℝ} {V : Windows (Index r)}
    {A : I → Kernels r} {L : Filter I} {C : Bool → Corr.SpaceTest → ℝ}

abbrev Anchors (ht : r t = 2) (V : Windows (Index r)) :=
  ∀ i : Bool, (V (tuple ht i)).Nodes

theorem anchors_exist (ht : r t = 2) (V : Windows (Index r)) : Nonempty (Anchors ht V) := by
  have h (i : Bool) : Nonempty (V (tuple ht i)).Nodes := by
    let U := V (tuple ht i)
    obtain ⟨x,hx⟩ := U.nonempty
    obtain ⟨q,hq⟩ := sample_sequence x
    obtain ⟨j,hj⟩ := (hq.eventually (U.isOpen.eventually_mem hx)).exists
    exact ⟨⟨q j,hj⟩⟩
  exact ⟨fun i => Classical.choice (h i)⟩

/-- The three choices are 12/12, 12/02 and 02/02. -/
abbrev Spot (ht : r t = 2) (V : Windows (Index r)) :=
  {p : Bool × Node ht V // p.1 = false ∨ p.2.1 = true}

def atRow (a : Anchors ht V) (p : Spot ht V) : Point ht V :=
  (⟨p.val.1,a p.val.1⟩,p.val.2)

def row (a : Anchors ht V) (D : Kernels r) (p : Spot ht V) := values D (atRow a p)

variable {a : Anchors ht V}

theorem row_limit (ha : ∀ k, Kinematics (A k)) (hc : ∀ k, Cap ht (A k) C)
    (hd : Kinematics D) (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (i j : Bool) (hij : i = false ∨ j = true) (F : JointTest 2) :
    Tendsto (fun k => A k (pairLabels ht i j) F) L (𝓝 (D (pairLabels ht i j) F)) := by
  apply pinned_limit (Cut.atLength 1 1) (V (tuple ht i)) (V (tuple ht j)) 0
    (x := embed (a i).val) (a i).property (products ha hc i j) (Eventually.of_forall fun k =>
      ⟨(ha k).invariant _,tails_of_conserved ((ha k).spectrum _)⟩)
    (hd.invariant _) (tails_of_conserved (hd.spectrum _))
  intro q _ p hp
  have e : pin 0 (embed (a i).val 0) (embed q) = embed (a i).val := by
    funext k
    rw [Subsingleton.elim k (0 : Fin 1)]
    simp [pin]
  rw [e]
  have h := hv ⟨(i,⟨j,p,hp⟩),hij⟩
  simp only [row,atRow,values,sample,reflectionEntry_eq] at h
  exact (tendsto_const_smul_iff₀ (reflectionPhase_ne (tuple ht i) (tuple ht j))).mp h

lemma conjugate (hd : WightmanAxioms D) (p q : Node ht V) :
    conj (values D (p,q)) = values D (q,p) := by
  rw [values,values,hd.reflectionEntry_eq,hd.reflectionEntry_eq,
    ← (hd.sampled V).inner,← (hd.sampled V).inner,inner_conj_symm]

/-- Recover all four two-point tables, including arbitrary left events. -/
theorem full_limit (ha : ∀ k, WightmanAxioms (A k)) (hc : ∀ k, Cap ht (A k) C)
    (hd : WightmanAxioms D) (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p))) :
    ∀ p : Point ht V, Tendsto (fun k => values (A k) p) L (𝓝 (values D p)) := by
  have h (p q : Node ht V) (hp : p.1 = false ∨ q.1 = true) :
      Tendsto (fun k => values (A k) (p,q)) L (𝓝 (values D (p,q))) := by
    simp only [values,sample,reflectionEntry_eq]
    exact (row_limit (fun k => (ha k).kinematics) hc hd.kinematics hv p.1 q.1 hp _).const_mul _
  rintro ⟨p,q⟩
  have total (i j : Bool) : (i = false ∨ j = true) ∨ (j = false ∨ i = true) := by
    cases i <;> cases j <;> simp
  rcases total p.1 q.1 with hp|hq
  · exact h p q hp
  have e := (Complex.continuous_conj.tendsto _).comp (h q p hq)
  rw [conjugate hd] at e
  exact e.congr' (Eventually.of_forall fun k => conjugate (ha k) q p)

theorem threshold [L.NeBot] (ha : ∀ k, WightmanAxioms (A k)) (hc : ∀ k, Cap ht (A k) C)
    (hd : WightmanAxioms D) (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (hs : ∀ᶠ k in L, Threshold ht (A k) δ) : Threshold ht D δ :=
  threshold_limit ha hc hd (full_limit ha hc hd hv) hs

theorem transfer (hb : WightmanAxioms B) (hd : WightmanAxioms D)
    (he : row a B = row a D) (hs : Threshold ht B δ) : Threshold ht D δ := by
  apply threshold (A := fun _ : ℕ => B) (L := atTop) (a := a) (fun _ => hb)
    (C := diagonal ht B) (fun _ _ _ => le_rfl) hd _ (Eventually.of_forall fun _ => hs)
  intro p
  rw [← he]
  exact tendsto_const_nhds

/-- Each finite experiment may choose a different Wightman system.
Only two one-field diagonal bounds must be common to the experiments. -/
def RowApprox (b : Anchors ht V) (D : Kernels r) (δ : ℝ)
    (C : Bool → Corr.SpaceTest → ℝ) : Prop :=
  ∀ s : Finset (Spot ht V), ∀ ε : ℝ, 0 < ε → ∃ B : Kernels r,
    WightmanAxioms B ∧ Cap ht B C ∧ Threshold ht B δ ∧
      ∀ p ∈ s, dist (row b B p) (row b D p) < ε

theorem RowApprox.threshold {b : Anchors ht V} (h : RowApprox b D δ C) (hd : WightmanAxioms D) :
    Threshold ht D δ := by
  classical
  let J := Finset (Spot ht V) × ℕ
  choose A hA using fun a : J => h a.1 (1 / ((a.2 : ℝ) + 1)) (by positivity)
  have hk : Tendsto (fun a : J => a.2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop (∅,k)).mono fun _ h => h.2
  have hv (p : Spot ht V) : Tendsto (fun a => row b (A a) p) atTop (𝓝 (row b D p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop ({p},0),
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually (gt_mem_nhds hε)] with a hs hl
    exact ((hA a).2.2.2 p (hs.1 (Finset.mem_singleton_self _))).trans hl
  exact StressRows.threshold (fun a => (hA a).1) (fun a => (hA a).2.1) hd hv
    (Eventually.of_forall fun a => (hA a).2.2.1)

theorem threshold_iff (hd : WightmanAxioms D) (b : Anchors ht V) (δ : ℝ) :
    Threshold ht D δ ↔ ∃ C, RowApprox b D δ C := by
  refine ⟨fun h => ⟨diagonal ht D,fun _ _ hε => ⟨D,hd,fun _ _ => le_rfl,h,?_⟩⟩,
    fun ⟨_,h⟩ => h.threshold hd⟩
  exact fun _ _ => by simpa using! hε

/-- A single finite selection separates the target from the entire
class satisfying the claimed threshold and the proposed diagonal bound. -/
theorem separate (hd : WightmanAxioms D) (hn : ¬ Threshold ht D δ)
    (b : Anchors ht V) (C : Bool → Corr.SpaceTest → ℝ) :
    ∃ s : Finset (Spot ht V), ∃ ε : ℝ, 0 < ε ∧
      ∀ B : Kernels r, WightmanAxioms B → Cap ht B C → Threshold ht B δ →
        ∃ p ∈ s, ε ≤ dist (row b B p) (row b D p) := by
  have h : ¬ RowApprox b D δ C := fun a => hn (a.threshold hd)
  unfold RowApprox at h
  push Not at h
  exact h

/-- A small perturbation of the finitely many central values still
separates every theory in the bounded comparison class. -/
theorem robust_separation (hd : WightmanAxioms D) (hn : ¬ Threshold ht D δ)
    (b : Anchors ht V) (C : Bool → Corr.SpaceTest → ℝ) :
    ∃ s : Finset (Spot ht V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Spot ht V → ℂ, (∀ p ∈ s, dist (g p) (row b D p) ≤ ε) →
        ∀ B : Kernels r, WightmanAxioms B → Cap ht B C → Threshold ht B δ →
          ∃ p ∈ s, ε < dist (row b B p) (g p) := by
  obtain ⟨s,η,hη,h⟩ := separate hd hn b C
  refine ⟨s,η/3,by positivity,fun g hg B hb hc hs => ?_⟩
  obtain ⟨p,hp,he⟩ := h B hb hc hs
  refine ⟨p,hp,?_⟩
  have h₁ := hg p hp
  have h₂ := he.trans (dist_triangle _ (g p) _)
  linarith

open ComponentData.FiniteTests
open Constraints (Models)

/-- The scalar equations observe only the three selected rows.
The full system of laws remains in the definition of scalar trials. -/
def rowData (a : Anchors ht V) (g : Spot ht V → ℂ) : Set (FiniteTests.Test r) :=
  range fun p => equals (observation (sample (atRow a p).1) (sample (atRow a p).2)) (.scalar (g p))

theorem row_data (a : Anchors ht V) (B : Kernels r) (g : Spot ht V → ℂ) :
    Models (packetEval B) (rowData a g) ↔ row a B = g := by
  rw [rowData,Constraints.models_range,funext_iff]
  simp only [equals_iff,eval_observation,row,values]
  rfl

theorem trials_iff (hd : WightmanAxioms D) (hl : LowOrders ht D)
    (a : Anchors ht V) (δ : ℝ) :
    Scalar.Trials ht δ (rowData a (row a D)) ↔ 0 < δ ∧ Threshold ht D δ := by
  rw [Scalar.trials_iff]
  constructor
  · rintro ⟨B,hb,hg⟩
    exact ⟨hb.positive,StressRows.transfer hb.axioms hd ((row_data _ _ _).mp hg) hb.spin⟩
  rintro ⟨hδ,hs⟩
  exact ⟨D,⟨hδ,hd,hl,hs⟩,(row_data _ _ _).mpr rfl⟩

theorem gap_of_trials {g : Spot ht V → ℂ} (h : Scalar.Trials ht δ (rowData a g))
    {M : Model (Space r)} (m : Represents D M) (hl : LowOrders ht D) (he : row a D = g) :
    Gap M δ := by
  rw [← he,StressRows.trials_iff m.axioms hl] at h
  exact low_gap m (fun _ _ => rfl) hl h.1 h.2

theorem rational_iff [Countable Tag] (hd : WightmanAxioms D) (hl : LowOrders ht D)
    (a : Anchors ht V) (hδ : 0 < δ) :
    ∃ Q ⊆ (Scalar.Law ht δ ∪ rowData a (row a D) : Set (FiniteTests.Test r)),
      Q.Countable ∧ (RationalChecks Q ↔ Threshold ht D δ) := by
  obtain ⟨Q,hq,hc,_,he⟩ := rational_reduction (Scalar.Law ht δ ∪ rowData a (row a D))
  refine ⟨Q,hq,hc,he.trans ?_⟩
  have h := StressRows.trials_iff hd hl a δ
  simpa only [Scalar.Trials,hδ,true_and] using! h

/-- The larger five groups also transfer the stress laws. The first
left event of each nonempty left tuple may still be held fixed. -/
theorem fixed_certificate (hd : Certified ht D δ) {M : Model (Space r)}
    (hb : Represents B M) (ref : Reference V)
    (he : ∀ s t : Sample V, Balanced 4 s.1 t.1 → FirstFixed ref s →
      reflectionEntry D s t = reflectionEntry B s t) :
    Certified ht B δ ∧ Gap M δ := by
  have h : SameThrough D B 4 :=
    fixed_determine (balanced_covers 4) (hd.axioms.kinematics.truncated 4).spectral
      (hb.axioms.kinematics.truncated 4).spectral he
  have k := hd.transfer hb.axioms h
  exact ⟨k,k.gap hb⟩

end PC141.Tensor.StressRows

namespace PC141.Tensor.Free
open StressRows ComponentData.FiniteTests

variable {m δ : ℝ} {V : Windows (Fields.Index ranks)}

theorem row_trials (hm : 0 < m) (a : Anchors rank V) (δ : ℝ) :
    Scalar.Trials rank δ (rowData a (row a (distributions hm))) ↔
      0 < δ ∧ δ ≤ 2*m := by
  rw [StressRows.trials_iff (axioms hm) (low hm)]
  exact and_congr_right (edge hm δ)

theorem row_rational (hm : 0 < m) (a : Anchors rank V) (hδ : 0 < δ) :
    ∃ Q ⊆ (Scalar.Law rank δ ∪ rowData a (row a (distributions hm)) : Set (FiniteTests.Test ranks)),
      Q.Countable ∧ (RationalChecks Q ↔ δ ≤ 2*m) := by
  obtain ⟨Q,hq,hc,he⟩ := StressRows.rational_iff (axioms hm) (low hm) a hδ
  exact ⟨Q,hq,hc,he.trans (edge hm δ hδ)⟩

theorem row_approximation (hm : 0 < m) (a : Anchors rank V) (hδ : 0 < δ) :
    (∃ C, RowApprox a (distributions hm) δ C) ↔ δ ≤ 2*m :=
  (StressRows.threshold_iff (axioms hm) a δ).symm.trans (edge hm δ hδ)

theorem row_separation (hm : 0 < m) (hδ : 2*m < δ) (a : Anchors rank V)
    (C : Bool → Corr.SpaceTest → ℝ) :
    ∃ s : Finset (Spot rank V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Spot rank V → ℂ, (∀ p ∈ s, dist (g p) (row a (distributions hm) p) ≤ ε) →
        ∀ B : Kernels ranks, WightmanAxioms B → Cap rank B C → Threshold rank B δ →
          ∃ p ∈ s, ε < dist (row a B p) (g p) := by
  have hp : 0 < δ := lt_trans (by positivity) hδ
  exact StressRows.robust_separation (axioms hm)
    (fun h => not_le.mpr hδ ((edge hm δ hp).mp h)) a C

theorem fixed_saturation (hm : 0 < m) (ref : Reference V)
    {B : Kernels ranks} {M : Model (Space ranks)} (hb : Represents B M)
    (he : ∀ s t : Sample V, Balanced 4 s.1 t.1 → FirstFixed ref s →
      reflectionEntry (distributions hm) s t = reflectionEntry B s t) :
    Excited B ∧ Gap M (2*m) ∧ bounds M = Iic m ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧ probeMass rank B = Ici (2*m) := by
  have h : SameThrough (distributions hm) B 4 :=
    fixed_determine (balanced_covers 4) ((axioms hm).kinematics.truncated 4).spectral
      (hb.axioms.kinematics.truncated 4).spectral he
  exact ⟨low_excited h,low_saturation h hb⟩

end PC141.Tensor.Free
