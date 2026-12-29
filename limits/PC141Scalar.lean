module

public import PC141Experiments
public import TensorWightman.ReadingConstraints

@[expose] public section

/-!
# A finite scalar criterion for the stress hypotheses and the spin threshold

Each trial only assigns finitely many complex values. The fixed Ward
window and the four spectral packets express all extra conditions by
scalar equations. The conclusion supplies a Wightman model. No candidate
theory, physical mass bound or sequence of field theories is an input.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate Classical
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.ComponentData.FiniteTests
open TensorWightman.QFT.Constraints (Models Clause Expr models_union)
open SpinGap.Pilot.ChargeBoundary (NearZero near_mem)
open SpinGap.Pilot.Reeh (Window)
open SpinGap.Pilot.Wightman.FieldsOn (pulse spinWindow)

namespace PC141.Tensor.Scalar
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2}
    {δ : ℝ} {P : Set (FiniteTests.Test r)}

def normTerm {I : Type} [Fintype I] (p : I → ComponentList r) (c : I → ℂ) : Term r :=
  Expr.sum fun i => .mul (.scalar (conj (c i))) (Expr.sum fun j =>
    .mul (.scalar (c j)) (FiniteTests.word (adjointList (p i) ++ p j)))

theorem norm_value {I : Type} [Fintype I] (D : Kernels r)
    (p : I → ComponentList r) (c : I → ℂ) :
    (normTerm p c).eval (packetEval D) = squareNorm D p c := by
  rw [normTerm,Expr.eval_sum,squareNorm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Expr.eval,Expr.eval_sum]
  rfl

def spinTerm (ht : r t = 2) (f : Last.Bochner.Test) : Term r :=
  let l := [(index ht 1 2,pulse 0)]
  let m := [(index ht 0 2,pulse 1)]
  .diff (.diff (.atom (cutoff l l f)) (.atom (cutoff l m f)))
    (.diff (.atom (cutoff m l f)) (.atom (cutoff m m f)))

theorem spin_value (ht : r t = 2) (D : Kernels r) (f : Last.Bochner.Test) :
    (spinTerm ht f).eval (packetEval D) = spinRead ht D f := rfl

def window : Window := (Window.exists_window zero_lt_one).choose
theorem window_fits : Window.Fits 1 window := (Window.exists_window zero_lt_one).choose_spec

/-- The degree-four Ward tests all use a single normalized smearing. -/
inductive Law (ht : r t = 2) (δ : ℝ) : FiniteTests.Test r → Prop where
  | symmetry (i j : Fin 4) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
      Law ht δ (.zero (normTerm (symmetryTerms ht i j f) ![1,-1]))
  | conservation (j : Fin 4) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
      Law ht δ (.zero (normTerm (divergenceTerms ht j f)
        (fun i => (SpinGap.Polarization.sign i : ℂ))))
  | ward (C : Index r) (ψ : SpaceTest) (hc : HasCompactSupport ⇑ψ)
      (hs : tsupport ψ ⊆ NearZero 1) :
      Law ht δ (.zero (normTerm (wardTerms (index ht 0 0) C window.test ψ) wardSigns))
  | threshold (f : Last.Bochner.Test) (hf : HasCompactSupport ⇑f)
      (hs : tsupport f ⊆ spinWindow δ) : Law ht δ (.zero (spinTerm ht f))

theorem law_iff (h : WightmanAxioms D) :
    Models (packetEval D) (Law ht δ) ↔ LowOrders ht D ∧ Threshold ht D δ := by
  constructor
  · intro hv
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i j f hf
      have he := hv _ (.symmetry i j f hf)
      rwa [Clause.zero_iff,norm_value] at he
    · intro j f hf
      have he := hv _ (.conservation j f hf)
      rwa [Clause.zero_iff,norm_value] at he
    · intro C
      refine ⟨9*1,by norm_num,window.b,window.regular,window.bounded,window_fits.2,
        window.α,window.smooth,window.compact,
        window_fits.1.trans (Ioo_subset_Ioo (by norm_num) (by norm_num)),window.unit,
        NearZero 1,near_mem zero_lt_one,?_⟩
      intro ψ hc _ hs
      have he := hv _ (.ward C ψ hc hs)
      rw [Clause.zero_iff,norm_value] at he
      exact he
    intro f hf hs
    have he := hv _ (.threshold f hf hs)
    rw [Clause.zero_iff,spin_value,spin_read h] at he
    exact he
  rintro ⟨l,s⟩ _ hc
  cases hc with
  | symmetry i j f hf => rw [Clause.zero_iff,norm_value]; exact l.symmetry i j f hf
  | conservation j f hf => rw [Clause.zero_iff,norm_value]; exact l.conservation j f hf
  | ward C ψ hc hs =>
    rw [Clause.zero_iff,norm_value]
    exact l.fixed h zero_lt_one window_fits C ψ hc hs
  | threshold f hf hs =>
    rw [Clause.zero_iff,spin_value,spin_read h]
    exact s f hf hs

def Trials (ht : r t = 2) (δ : ℝ) (P : Set (FiniteTests.Test r)) : Prop :=
  0 < δ ∧ Consistent (Law ht δ ∪ P)

theorem trials_iff (ht : r t = 2) (δ : ℝ) (P : Set (FiniteTests.Test r)) :
    Trials ht δ P ↔ ∃ D : Kernels r, Certified ht D δ ∧ Models (packetEval D) P := by
  rw [Trials,consistent_iff]
  constructor
  · rintro ⟨hδ,D,h,hp⟩
    obtain ⟨he,hp⟩ := models_union.mp hp
    obtain ⟨hl,hs⟩ := (law_iff h).mp he
    exact ⟨D,⟨hδ,h,hl,hs⟩,hp⟩
  rintro ⟨D,h,hp⟩
  exact ⟨h.positive,D,h.axioms,models_union.mpr
    ⟨(law_iff h.axioms).mpr ⟨h.tests,h.spin⟩,hp⟩⟩

theorem Trials.reconstruct (h : Trials ht δ P) :
    ∃ X : OperatorTheory.System r, Certified ht X.kernels δ ∧ Models (packetEval X.kernels) P ∧
      X.domain = X.borchers ∧ Gap X.model δ := by
  obtain ⟨D,hd,hp⟩ := (trials_iff _ _ _).mp h
  obtain ⟨X,hx,he,hb,_⟩ := OperatorTheory.packet_reconstruction hd.axioms
  refine ⟨X,?_,?_,hb,hd.gap hx.represents⟩
  · rw [he]; exact hd
  · rw [he]; exact hp

theorem rational_criterion [Countable Tag] (ht : r t = 2) (δ : ℝ) (P : Set (FiniteTests.Test r)) :
    ∃ Q ⊆ (Law ht δ ∪ P : Set (FiniteTests.Test r)), Q.Countable ∧
      ((0 < δ ∧ RationalChecks Q) ↔ ∃ X : OperatorTheory.System r, Certified ht X.kernels δ ∧
        Models (packetEval X.kernels) P ∧ X.domain = X.borchers ∧ Gap X.model δ) := by
  obtain ⟨Q,hq,hc,_,he⟩ := rational_reduction (Law ht δ ∪ P)
  refine ⟨Q,hq,hc,?_⟩
  rw [he]
  constructor
  · exact Trials.reconstruct
  rintro ⟨X,hx,hp,_⟩
  exact (trials_iff _ _ _).mpr ⟨X.kernels,hx,hp⟩

/-- Mark a single word with a nonzero centered vacuum expectation of its square. -/
def variance (l : ComponentList r) (z : ℂ) : FiniteTests.Test r :=
  equals (.diff (FiniteTests.word (adjointList l ++ l)) (vacuumSquare l)) (.scalar z)

theorem excited_iff (ht : r t = 2) (δ : ℝ) (P : Set (FiniteTests.Test r)) :
    (∃ (l : ComponentList r) (z : ℂ), z ≠ 0 ∧ Trials ht δ ({variance l z} ∪ P)) ↔
    ∃ X : OperatorTheory.System r, Certified ht X.kernels δ ∧ Excited X.kernels ∧
      Models (packetEval X.kernels) P ∧ X.domain = X.borchers ∧ Gap X.model δ := by
  constructor
  · rintro ⟨l,z,hz,h⟩
    obtain ⟨X,hx,hm,hd,hg⟩ := h.reconstruct
    obtain ⟨hv,hp⟩ := models_union.mp hm
    have he := hv _ (mem_singleton _)
    rw [variance,equals_iff] at he
    refine ⟨X,hx,⟨l,sub_ne_zero.mp ?_⟩,hp,hd,hg⟩
    exact ne_of_eq_of_ne he hz
  rintro ⟨X,hx,⟨l,hl⟩,hp,_⟩
  refine ⟨l,_,sub_ne_zero.mpr hl,(trials_iff _ _ _).mpr
    ⟨X.kernels,hx,models_union.mpr ⟨?_,hp⟩⟩⟩
  rintro _ hc
  rw [mem_singleton_iff] at hc
  subst_vars
  rw [variance,equals_iff]
  rfl

open EuclideanStates (Windows)
variable {V : Windows (Index r)} {R : ℕ → ℕ → Prop} {g : Reading V R → ℂ}

/-- Any matching admissible target inherits the original PC-141 hypotheses. -/
theorem Trials.transfer (h : Trials ht δ (Exact g)) (hc : CoversOrders R 4)
    (hd : WightmanAxioms D) (he : reading D = g) : Certified ht D δ := by
  obtain ⟨B,hb,hg⟩ := (trials_iff _ _ _).mp h
  have eq : SameThrough B D 4 :=
    determine hb.axioms.kinematics hd.kinematics ((exact_iff _ _).mp hg) he hc
  exact ⟨hb.positive,hd,hb.tests.transfer eq,((probe_transfer ht eq).2 _).mp hb.spin⟩

/-- No supplied model is required. All completions of the same five
degree pairs agree through fourth order and have the physical lower bound. -/
theorem balanced (ht : r t = 2) (δ : ℝ) (g : Reading V (Balanced 4) → ℂ) :
    Trials ht δ (Exact g) ↔ ∃ X : OperatorTheory.System r, Certified ht X.kernels δ ∧
      reading X.kernels = g ∧ Gap X.model δ ∧
      ∀ Y : OperatorTheory.System r, reading Y.kernels = g →
        SameThrough X.kernels Y.kernels 4 ∧ Certified ht Y.kernels δ ∧ Gap Y.model δ := by
  constructor
  · intro h
    obtain ⟨X,hx,hg,_,hk⟩ := h.reconstruct
    have he := (exact_iff _ _).mp hg
    refine ⟨X,hx,he,hk,fun Y hy => ?_⟩
    have hc := h.transfer (balanced_covers _) Y.axioms hy
    exact ⟨determine X.axioms.kinematics Y.axioms.kinematics he hy (balanced_covers _),
      hc,hc.gap Y.matches_kernels.represents⟩
  rintro ⟨X,hx,he,_⟩
  exact (trials_iff _ _ _).mpr ⟨X.kernels,hx,(exact_iff _ _).mpr he⟩

/-- Exact readings at all balanced orders also determine the holomorphic functions. -/
theorem analytic (ht : r t = 2) (δ : ℝ) (g : Reading V Staircase → ℂ)
    (h : Trials ht δ (Exact g)) :
    ∃ F : AnalyticData.Family r, AnalyticData.Axioms F V ∧ Interpolates F g ∧
      ∀ X : OperatorTheory.System r, reading X.kernels = g → Gap X.model δ := by
  obtain ⟨D,hd,hg⟩ := (trials_iff _ _ _).mp h
  have hf : Consistent (Exact g) := (consistent_iff _).mpr ⟨D,hd.axioms,hg⟩
  obtain ⟨F,ha,he,_⟩ := FiniteTests.continuation hf staircase_covers
  exact ⟨F,ha,he,fun X hx =>
    (h.transfer (staircase_covers _) X.axioms hx).gap X.matches_kernels.represents⟩

end PC141.Tensor.Scalar
