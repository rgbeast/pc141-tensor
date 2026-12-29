module

public import PC141Closure
public import ReehCriterion

/-!
# A fixed finite test for the local laws in component notation

A refinement of the word tests in ReehCriterion and the distributional
criterion in PC141LowOrders. No enumeration of species is needed until the
finite sum. Only the given component distributions enter the tests. Neither
the existence of a Wightman completion nor the spin cut is certified by them.
-/

@[expose] public section

open Set Filter Function Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open PC141.Tensor

noncomputable section
set_option autoImplicit false
namespace PC141.Observations.LocalLaw
variable {S : Type} {r : S → ℕ} {t : S} {ht : r t = 2} {D B : Kernels r}
    {M : Model (Space r)} {δ : ℝ}

open Fields (Index)
open Corr (SpaceTest)
open TensorLabels (component)
open SpinGap.Pilot.ChargeBoundary (NearZero near_mem)
open SpinGap.Pilot.Reeh (WaveTest Window)
open TensorWightman.QFT.Reeh (squareTest)

set_option maxHeartbeats 1200000

variable {a : ℝ} {f : SpaceTest} {w : Window}

/-- Choose the window and the probe before seeing any theory. -/
theorem exists_pair (ha : 0 < a) :
    ∃ w : Window, ∃ f : SpaceTest, Window.Fits a w ∧ WaveTest (NearZero a) f :=
  SpinGap.Pilot.Reeh.test_pair ha

/-- Each scalar equation uses the original mixed distributions.
The test f and the charge smearing w.test are fixed throughout. -/
structure Spot (ht : r t = 2) (D : Kernels r) (w : Window) (f : SpaceTest) : Prop where
  sym : ∀ i j, squareNorm D (symmetryTerms ht i j f) ![1,-1] = 0
  div : ∀ j, squareNorm D (divergenceTerms ht j f)
    (fun i => (SpinGap.Polarization.sign i : ℂ)) = 0
  ward : ∀ C : Index r, squareNorm D (wardTerms (index ht 0 0) C w.test f) wardSigns = 0

theorem square_lift (h : WightmanAxioms D) {I : Type} [Fintype I]
    (p : I → ComponentList r) (c : I → ℂ) :
    squareNorm D p c = squareTest (theory h) (liftList ∘ p) c := by
  simp only [squareNorm,squareTest,TensorWightman.QFT.Reeh.matrix,comp_apply,List.append_nil,
    ← read_lift h,lift_append,lift_adjoint]
  rfl

lemma lifted_sym (h : WightmanAxioms D) (u : Spot ht D w f) (i j : Fin 4) :
    SpinGap.Pilot.Reeh.symmetry (theory h) (stress ht) f i j := by
  have hx := u.sym i j
  rw [square_lift h] at hx
  have e : liftList ∘ symmetryTerms ht i j f =
      SpinGap.Pilot.Reeh.equation ![stress ht i j,stress ht j i]
        (fun _ => ContinuousLinearMap.id ℂ SpaceTest) f := by
    funext z
    fin_cases z <;> rfl
  rw [e] at hx
  exact hx

lemma lifted_div (h : WightmanAxioms D) (u : Spot ht D w f) (j : Fin 4) :
    SpinGap.Pilot.Reeh.divergence (theory h) (stress ht) f j := by
  have hx := u.div j
  rw [square_lift h] at hx
  exact hx

lemma lifted_ward (h : WightmanAxioms D) (u : Spot ht D w f) (C : Index r) :
    SpinGap.Pilot.Reeh.ChargeCheck (theory h) (stress ht 0 0) (component C) w.test f := by
  have hx := u.ward C
  rw [square_lift h] at hx
  have e : liftList ∘ wardTerms (index ht 0 0) C w.test f =
      SpinGap.Pilot.Reeh.terms (stress ht 0 0) (component C) w.test f := by
    funext z
    fin_cases z <;> rfl
  rw [e] at hx
  exact hx

lemma insert (h : WightmanAxioms D) (i : Index r) (g : SpaceTest)
    (l m : ComponentList r) :
    (theory h).W (liftList l ++ (component i,g)::liftList m) = read D (l ++ (i,g)::m) := by
  rw [← read_lift h,lift_append]
  rfl

theorem Spot.equations (h : WightmanAxioms D) (hf : WaveTest (NearZero a) f)
    (u : Spot ht D w f) : Equations ht D := by
  let s := SpinGap.Pilot.Reeh.system (theory h).space.vectors (axioms h)
  constructor
  · intro i j g hg l m
    rw [← insert h,← insert h]
    exact (SpinGap.Pilot.Reeh.symmetry_iff s hf i j).mp
      (lifted_sym h u i j) g hg (liftList l) (liftList m)
  · intro j g hg l m
    simp only [← insert h]
    exact (SpinGap.Pilot.Reeh.divergence_iff s hf j).mp
      (lifted_div h u j) g hg (liftList l) (liftList m)

theorem Spot.charge (h : WightmanAxioms D) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f) (u : Spot ht D w f) :
    Charge ht D := by
  let K := tensorData h (u.equations h hf)
  intro C
  have hC := (SpinGap.Pilot.Reeh.charge_iff (axioms h) K ha hw hf (component C)).mp
    (lifted_ward h u C)
  obtain ⟨ρ,hρ,b,hr,hk,hp,α,hα,hc,hs,hn,U,hU,he⟩ := hC
  refine ⟨ρ,hρ,b,hr,hk,hp,α,hα,hc,hs,hn,U,hU,?_⟩
  intro g hg hg' hi l m
  rw [← insert h,← insert h,← insert h]
  exact he g hg hg' hi (liftList l) (liftList m)

/-- A fixed, exact test for all local stress and commutator identities.
It uses only orders two, three and four of the given distributions. -/
theorem spot_iff (h : WightmanAxioms D) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f) :
    Spot ht D w f ↔ LowOrders ht D := by
  constructor
  · intro u
    exact (low_orders_iff h).mpr ⟨u.equations h hf,u.charge h ha hw hf⟩
  · intro q
    exact ⟨fun i j => q.symmetry i j f hf.inside.1,
      fun j => q.conservation j f hf.inside.1,
      fun C => q.fixed h ha hw C f hf.inside.1 hf.inside.2⟩

/-- A single reading is a finite linear combination of mixed Wightman values. -/
abbrev Slot (r : S → ℕ) := (Fin 4 × Fin 4) ⊕ (Fin 4 ⊕ Index r)

def value (ht : r t = 2) (D : Kernels r) (w : Window) (f : SpaceTest) :
    Slot r → ℂ
  | .inl (i,j) => squareNorm D (symmetryTerms ht i j f) ![1,-1]
  | .inr (.inl j) => squareNorm D (divergenceTerms ht j f)
      (fun i => (SpinGap.Polarization.sign i : ℂ))
  | .inr (.inr C) => squareNorm D (wardTerms (index ht 0 0) C w.test f) wardSigns

theorem value_iff (h : WightmanAxioms D) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f) :
    (∀ j, value ht D w f j = 0) ↔ LowOrders ht D := by
  rw [← spot_iff h ha hw hf]
  constructor
  · intro u
    exact ⟨fun i j => u (.inl (i,j)),fun j => u (.inr (.inl j)),fun C => u (.inr (.inr C))⟩
  · rintro u (⟨i,j⟩ | j | C)
    · exact u.sym i j
    · exact u.div j
    · exact u.ward C

section Finite
variable [Fintype S]

def residual (ht : r t = 2) (D : Kernels r) (w : Window) (f : SpaceTest) :=
  ∑ j : Slot r, ‖value ht D w f j‖

theorem size :
    Fintype.card (Slot r) = 20 + ∑ i : S, 4 ^ r i := by
  simp [Slot,Index,Fintype.card_sigma,← Nat.add_assoc]

theorem residual_iff (h : WightmanAxioms D) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f) :
    residual ht D w f = 0 ↔ LowOrders ht D := by
  rw [residual,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg _),← value_iff h ha hw hf]
  simp

theorem residual_gap (hm : Represents D M) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (hz : residual ht D w f = 0) (hp : 0 < δ) (hc : Threshold ht D δ) :
    Gap M δ :=
  low_gap hm (fun _ _ => rfl) ((residual_iff hm.axioms ha hw hf).mp hz) hp hc

end Finite

/-- It suffices to pass to the limit in the preselected scalar residuals.
Each slot may be tested on its own cofinal set. -/
theorem close {I : Type} {A : I → Kernels r} {L : Filter I}
    (h : WightmanAxioms D) (ha : 0 < a) (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (hv : ∀ j, Tendsto (fun k => value ht (A k) w f j) L (𝓝 (value ht D w f j)))
    (ho : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in L, ‖value ht (A k) w f j‖ ≤ ε) :
    LowOrders ht D := by
  apply (value_iff h ha hw hf).mp
  intro j
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨k,hk,hk'⟩ := ((ho j _ (half_pos hp)).and_eventually
    ((hv j).norm.eventually (lt_mem_nhds (half_lt_self hp)))).exists
  exact (not_lt.mpr hk) hk'

end PC141.Observations.LocalLaw
