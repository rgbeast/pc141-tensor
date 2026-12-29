module

public import PC141Scalar

@[expose] public section

/-!
# Finite tests for the spin threshold using only two stress components

There is one insertion per side. All four ordered pairings of the
components T12 and T02 are allowed. Only diagonal bounds on those
single fields are used in the approximation statement. Other fields,
the Ward identities and a physical gap play no part in this step.
-/

set_option autoImplicit false
noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open SpinGap.Pilot.Wightman.FieldsOn (pulse)

namespace PC141.Tensor.StressPair
open Fields (Index)
open Corr (SpaceTest)
open EuclideanStates
open Lists (Cut)

variable {Tag I : Type} {r : Tag → ℕ} {t : Tag} {ht : r t = 2}
    {D B : Kernels r} {δ : ℝ} {V : Windows (Index r)}
    {A : I → Kernels r} {L : Filter I}

def label (ht : r t = 2) : Bool → Index r
  | false => index ht 1 2
  | true => index ht 0 2

def single (ht : r t = 2) (i : Bool) (f : SpaceTest) : ComponentList r := [(label ht i,f)]

def tuple (ht : r t = 2) (i : Bool) : Fin 1 → Index r := fun _ => label ht i

def pairLabels (ht : r t = 2) (i j : Bool) : Fin 2 → Index r :=
  (Cut.atLength 1 1).join (tuple ht i) (tuple ht j)

abbrev Node (ht : r t = 2) (V : Windows (Index r)) :=
  Σ i : Bool, (V (tuple ht i)).Nodes

def sample (p : Node ht V) : Sample V := ⟨1,tuple ht p.1,p.2⟩

abbrev Point (ht : r t = 2) (V : Windows (Index r)) := Node ht V × Node ht V

def values (D : Kernels r) (p : Point ht V) :=
  reflectionEntry D (sample p.1) (sample p.2)

def diagonal (ht : r t = 2) (D : Kernels r) (i : Bool) (f : SpaceTest) : ℝ :=
  (read D (adjointList (single ht i f) ++ single ht i f)).re

def Cap (ht : r t = 2) (D : Kernels r) (C : Bool → SpaceTest → ℝ) : Prop :=
  ∀ i f, diagonal ht D i f ≤ C i f

variable {C : Bool → SpaceTest → ℝ}

theorem products (ha : ∀ k, Kinematics (A k)) (hc : ∀ k, Cap ht (A k) C)
    (i j : Bool) (f : Fin 2 → SpaceTest) :
    Schwartz.BoundedAt (fun k => A k (pairLabels ht i j)) (product f) := by
  let l := single ht i (f 0)
  let m := single ht j (f 1)
  have he : wordAt (pairLabels ht i j) f = l ++ m := by
    simp only [wordAt,List.ofFn_succ,List.ofFn_zero]
    rfl
  refine ⟨Real.sqrt (C i (Corr.adj (f 0)) * C j (f 1)),fun k => Real.le_sqrt_of_sq_le ?_⟩
  have hp : PositiveOn (A k) (· ≤ 1) := ((ha k).truncated (2*1)).positive
  obtain ⟨hx,hy,hxy⟩ := hp.pair (adjointList l) m le_rfl le_rfl
  have h := hxy.trans (mul_le_mul (hc k i (Corr.adj (f 0))) (hc k j (f 1)) hy
    (hx.trans (hc k i (Corr.adj (f 0)))))
  rw [adjoint_twice] at h
  rw [← read_wordAt,he]
  exact h

theorem pair_limit (ha : ∀ k, Kinematics (A k)) (hc : ∀ k, Cap ht (A k) C)
    (hd : Kinematics D) (hv : ∀ p : Point ht V, Tendsto (fun k => values (A k) p) L (𝓝 (values D p)))
    (i j : Bool) (F : JointTest 2) :
    Tendsto (fun k => A k (pairLabels ht i j) F) L (𝓝 (D (pairLabels ht i j) F)) := by
  apply reflected_limit (Cut.atLength 1 1) (V (tuple ht i)) (V (tuple ht j))
    (products ha hc i j) (Eventually.of_forall fun k =>
    ⟨(ha k).invariant _,tails_of_conserved ((ha k).spectrum _)⟩)
    (hd.invariant _) (tails_of_conserved (hd.spectrum _))
  intro q hq p hp
  have he := hv (⟨i,q,hq⟩,⟨j,p,hp⟩)
  simp only [values,sample,reflectionEntry_eq] at he
  exact (tendsto_const_smul_iff₀ (reflectionPhase_ne (tuple ht i) (tuple ht j))).mp he

theorem spin_limit (ha : ∀ k, Kinematics (A k)) (hc : ∀ k, Cap ht (A k) C)
    (hd : Kinematics D) (hv : ∀ p : Point ht V, Tendsto (fun k => values (A k) p) L (𝓝 (values D p)))
    (f : Last.Bochner.Test) :
    Tendsto (fun k => spinRead ht (A k) f) L (𝓝 (spinRead ht D f)) := by
  have h (i j : Bool) (x y : SpaceTest) :
      let p := cutoff (single ht i x) (single ht j y) f
      Tendsto (fun k => packetEval (A k) p) L (𝓝 (packetEval D p)) := by
    intro p
    have e : p.labels = pairLabels ht i j := by
      funext a
      change Fin 2 at a
      fin_cases a <;> rfl
    simp only [packetEval,e]
    exact pair_limit ha hc hd hv i j _
  exact ((h false false (pulse 0) (pulse 0)).sub (h false true (pulse 0) (pulse 1))).sub
    ((h true false (pulse 1) (pulse 0)).sub (h true true (pulse 1) (pulse 1)))

theorem threshold_limit [L.NeBot] (ha : ∀ k, WightmanAxioms (A k)) (hc : ∀ k, Cap ht (A k) C)
    (hd : WightmanAxioms D) (hv : ∀ p : Point ht V, Tendsto (fun k => values (A k) p) L (𝓝 (values D p)))
    (hs : ∀ᶠ k in L, Threshold ht (A k) δ) : Threshold ht D δ := by
  intro f hf hu
  refine (spin_read hd ht f).symm.trans ?_
  apply tendsto_nhds_unique (spin_limit (fun k => (ha k).kinematics) hc hd.kinematics hv f)
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with k hk
  rw [spin_read (ha k)]
  exact (hk f hf hu).symm

/-- Each finite experiment may choose a different Wightman system.
Only two one-field diagonal bounds must be common to the experiments. -/
def Approachable (ht : r t = 2) (D : Kernels r) (V : Windows (Index r)) (δ : ℝ)
    (C : Bool → SpaceTest → ℝ) : Prop :=
  ∀ s : Finset (Point ht V), ∀ ε : ℝ, 0 < ε → ∃ B : Kernels r,
    WightmanAxioms B ∧ Cap ht B C ∧ Threshold ht B δ ∧
      ∀ p ∈ s, dist (values B p) (values D p) < ε

theorem Approachable.threshold (h : Approachable ht D V δ C) (hd : WightmanAxioms D) :
    Threshold ht D δ := by
  classical
  let J := Finset (Point ht V) × ℕ
  choose A hA using fun a : J => h a.1 (1 / ((a.2 : ℝ) + 1)) (by positivity)
  have hk : Tendsto (fun a : J => a.2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop (∅,k)).mono fun _ h => h.2
  have hv (p : Point ht V) : Tendsto (fun a => values (A a) p) atTop (𝓝 (values D p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop ({p},0),
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually (gt_mem_nhds hε)] with a hs hl
    exact ((hA a).2.2.2 p (hs.1 (Finset.mem_singleton_self _))).trans hl
  exact threshold_limit (fun a => (hA a).1) (fun a => (hA a).2.1) hd hv
    (Eventually.of_forall fun a => (hA a).2.2.1)

theorem threshold_iff (ht : r t = 2) (hd : WightmanAxioms D) (V : Windows (Index r)) (δ : ℝ) :
    Threshold ht D δ ↔ ∃ C, Approachable ht D V δ C := by
  refine ⟨fun h => ⟨diagonal ht D,fun _ _ hε => ⟨D,hd,fun _ _ => le_rfl,h,?_⟩⟩,
    fun ⟨_,h⟩ => h.threshold hd⟩
  exact fun _ _ => by simpa using! hε

/-- A single finite selection separates the target from the entire
class satisfying the claimed threshold and the proposed diagonal bound. -/
theorem separate (hd : WightmanAxioms D) (hn : ¬ Threshold ht D δ)
    (V : Windows (Index r)) (C : Bool → SpaceTest → ℝ) :
    ∃ s : Finset (Point ht V), ∃ ε : ℝ, 0 < ε ∧
      ∀ B : Kernels r, WightmanAxioms B → Cap ht B C → Threshold ht B δ →
        ∃ p ∈ s, ε ≤ dist (values B p) (values D p) := by
  have h : ¬ Approachable ht D V δ C := fun a => hn (a.threshold hd)
  unfold Approachable at h
  push Not at h
  exact h

/-- A small perturbation of the finitely many central values still
separates every theory in the bounded comparison class. -/
theorem robust_separation (hd : WightmanAxioms D) (hn : ¬ Threshold ht D δ)
    (V : Windows (Index r)) (C : Bool → SpaceTest → ℝ) :
    ∃ s : Finset (Point ht V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Point ht V → ℂ, (∀ p ∈ s, dist (g p) (values D p) ≤ ε) →
        ∀ B : Kernels r, WightmanAxioms B → Cap ht B C → Threshold ht B δ →
          ∃ p ∈ s, ε < dist (values B p) (g p) := by
  obtain ⟨s,η,hη,h⟩ := separate hd hn V C
  refine ⟨s,η/3,by positivity,fun g hg B hb hc hs => ?_⟩
  obtain ⟨p,hp,he⟩ := h B hb hc hs
  refine ⟨p,hp,?_⟩
  have h₁ := hg p hp
  have h₂ := he.trans (dist_triangle _ (g p) _)
  linarith

theorem transfer (hb : WightmanAxioms B) (hd : WightmanAxioms D)
    (he : ∀ p : Point ht V, values B p = values D p) (hs : Threshold ht B δ) :
    Threshold ht D δ := by
  apply (threshold_iff ht hd V δ).mpr
  refine ⟨diagonal ht B,fun _ _ hε => ⟨B,hb,fun _ _ => le_rfl,hs,?_⟩⟩
  intro p _
  rwa [he p,dist_self]

/-- The Ward identities and conservation are required only in the target.
The witnesses need only have the asserted spin threshold. -/
theorem gap_of_experiments {M : Model (Space r)} (m : Represents D M)
    (hl : LowOrders ht D) (hδ : 0 < δ) (h : Approachable ht D V δ C) :
    Gap M δ :=
  low_gap m (fun _ _ => rfl) hl hδ (h.threshold m.axioms)

open ComponentData.FiniteTests
open Constraints (Models)

/-- Scalar observations on just the two selected one-point windows. -/
def exactData {ht : r t = 2} {V : Windows (Index r)} (g : Point ht V → ℂ) :
    Set (FiniteTests.Test r) :=
  range fun p => equals (observation (sample p.1) (sample p.2)) (.scalar (g p))

theorem exact_data (B : Kernels r) (g : Point ht V → ℂ) :
    Models (packetEval B) (exactData g) ↔ values B = g := by
  rw [exactData,Constraints.models_range,funext_iff]
  simp only [equals_iff,eval_observation,values]
  rfl

/-- When the data have an admissible realization with normalized stress,
its actual probe threshold is characterized by finite scalar trials. -/
theorem trials_iff (hd : WightmanAxioms D) (hl : LowOrders ht D)
    (V : Windows (Index r)) (δ : ℝ) :
    Scalar.Trials ht δ (exactData (values (ht := ht) (V := V) D)) ↔
      0 < δ ∧ Threshold ht D δ := by
  rw [Scalar.trials_iff]
  constructor
  · rintro ⟨B,hb,hg⟩
    exact ⟨hb.positive,transfer hb.axioms hd (congrFun ((exact_data _ _).mp hg)) hb.spin⟩
  rintro ⟨hδ,hs⟩
  exact ⟨D,⟨hδ,hd,hl,hs⟩,(exact_data _ _).mpr rfl⟩

/-- A completion at the asserted spin cut and the two-field table is
enough to force the bound in all normalized stress realizations of it. -/
theorem gap_of_trials {g : Point ht V → ℂ} (h : Scalar.Trials ht δ (exactData g))
    {M : Model (Space r)} (m : Represents D M) (hl : LowOrders ht D) (he : values D = g) :
    Gap M δ := by
  rw [← he,trials_iff m.axioms hl] at h
  exact low_gap m (fun _ _ => rfl) hl h.1 h.2

theorem rational_iff [Countable Tag] (hd : WightmanAxioms D) (hl : LowOrders ht D)
    (V : Windows (Index r)) (hδ : 0 < δ) :
    ∃ Q ⊆ (Scalar.Law ht δ ∪ exactData (values (ht := ht) (V := V) D) : Set (FiniteTests.Test r)),
      Q.Countable ∧ (RationalChecks Q ↔ Threshold ht D δ) := by
  obtain ⟨Q,hq,hc,_,he⟩ := rational_reduction
    (Scalar.Law ht δ ∪ exactData (values (ht := ht) (V := V) D))
  refine ⟨Q,hq,hc,he.trans ?_⟩
  have h := trials_iff hd hl V δ
  simpa only [Scalar.Trials,hδ,true_and] using! h

end PC141.Tensor.StressPair
