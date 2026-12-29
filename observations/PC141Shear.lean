module

public import PC141TwoPoint
public import PC141FreeFinite
public import TensorWightman.FixedOrders
public import TensorWightman.PolynomialGenerators

@[expose] public section

/-!
# A single shear row determines the spin-two cut

The proof uses the finite-order and scalar tests in
TensorWightman and the definitions in PC141TwoPoint. The product bound,
pinned limit and finite-request proofs specialize the arguments of
PC141TwoPoint and StressRows. The new reduction is shear_formula.

The free model is an example. No positive threshold is inferred for a
particular Yang–Mills theory. A row is a function on a rational open
window of events. It is not a single reading or a fixed spatial ray.
-/

open Set Filter Function Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open PC141.Tensor

noncomputable section
set_option autoImplicit false
namespace PC141.Observations.OneRow
variable {S : Type} {r : S → ℕ} {t : S} {ht : r t = 2} {D B : Kernels r}
    {M : Model (Space r)} {δ : ℝ}

open Profile
open Corr (SpaceTest)
open Fields (Index)
open SpinGap.Pilot.Wightman.FieldsOn (pulse pairRead probeCoefficient)
open PC141.Tensor.StressPair EuclideanStates
open TensorLabels (component)
open OperatorTheory
open Lists (Cut)
set_option maxHeartbeats 1200000

/-!
The pulse indices can be interchanged at fixed, ordered field labels.
Both translation generators are symmetric and commute on the Borchers
domain. The translation is kept between the two field vectors.
-/
open Wightman.System (smear)

def baseTest := smear heat

lemma pulse_derivative (i : Fin 4) :
    directional (Last.pos (Null.U i)) baseTest = (-Complex.I) • pulse i := by
  change Wightman.partialLast i (smear heat) = _
  rw [smear, ContinuousLinearMap.comp_apply, ← SpinGap.Pilot.Wightman.adapt_derivative,
    Wightman.momentum_derivative, _root_.map_smul]
  rfl

variable (X : OperatorTheory.System r)

lemma pulse_vector (i : Index r) (a : Fin 4) :
    X.differentiated (Last.pos (Null.U a)) (X.basisVector [(i,baseTest)]) =
      X.basisVector [(i,pulse a)] := by
  have h := X.field_commutator (Last.pos (Null.U a)) i baseTest X.ground
  rw [X.derivative_vacuum, map_zero, sub_zero, pulse_derivative, map_smul,
    LinearMap.smul_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h
  change X.differentiated _ (X.packetFields i baseTest (X.basisVector [])) =
    X.packetFields i (pulse a) (X.basisVector []) at h
  rwa [X.packetFields_basis, X.packetFields_basis] at h

lemma pair_move (hX : X.Matches D) (i j : Index r) (f g : SpaceTest) (x : H4) :
    ⟪(X.basisVector [(i,f)] : X.E),
      (X.transport (Frame.move x) (X.basisVector [(j,g)]) : X.E)⟫_ℂ =
         ComponentData.read D [(i,Corr.adj f),(j,shiftTest x g)] := by
  have ht := (hX.represents.realizes hX.represents.axioms).ket_translation x
    (liftList [(j,g)])
  rw [X.ket_eq] at ht
  change X.S.U (Frame.move x) (X.ket [(j,g)]) =
    X.model.ket (liftList [(j,shiftTest x g)]) at ht
  rw [X.ket_eq] at ht
  change ⟪X.ket [(i,f)],X.S.U (Frame.move x) (X.ket [(j,g)])⟫_ℂ = _
  rw [ht, hX.gram]
  rfl

lemma exchange_pulses (hd : WightmanAxioms D) (i j : Index r) (a b : Fin 4) (x : H4) :
    pairRead (ComponentData.read D) shiftTest x i j a b =
    pairRead (ComponentData.read D) shiftTest x i j b a := by
  let Y := OperatorTheory.onCore hd.represents
  have hy : Y.Matches D := OperatorTheory.onCore_matches hd.represents
  unfold pairRead
  rw [← pair_move Y hy, ← pair_move Y hy, ← pulse_vector, ← pulse_vector,
    ← pulse_vector, ← pulse_vector, Y.differentiated_pair, Y.differentiated_pair,
    Y.differentiated_move, Y.differentiated_move, Y.commute]

/-!
Two opposite boosts with cosh 5/4 and sinh ±3/4 mix the shear
and momentum components. We retain the real coefficient explicitly.
-/
def velocity (s : ℝ) : Space3 := (-s,0,0)
def back (s : ℝ) (F : JointTest 2) : JointTest 2 :=
  (changeVariables (onEach (Frame.boostAt (velocity s)).inverseLinear 2)).symm F

lemma undo (s : ℝ) (F : JointTest 2) :
    JointVacuum.act 2 (Frame.boostAt (velocity s)) (back s F) = F := by
  rw [JointVacuum.act, ContinuousLinearMap.comp_apply, back,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  apply SchwartzMap.ext
  intro x
  rw [translate_apply]
  simp [Frame.boostAt]

lemma mix (ht : r t = 2) (s : ℝ) (hs : s^2 = 9 / 16) :
    (action r).onLabel (Frame.boostAt (velocity s)) (stress ht 1 2) =
    (5/4 : ℂ) • stress ht 1 2 + (s : ℂ) • stress ht 0 2 := by
  have hg : γ (velocity s) = 5/4 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 5/4)).mpr
    simp [velocity, Pairing.dot]
    nlinarith
  have h1 : QFT.boost (velocity s) (Null.U 1) = (s,5/4,0,0) := by
    rw [QFT.boost,hg]
    simp [Null.U,Lie.v,Lie.dir,velocity,Pairing.dot]
    field_simp
    nlinarith
  have h2 : QFT.boost (velocity s) (Null.U 2) = (0,0,1,0) := by
    simp [QFT.boost, Null.U,Lie.v,Lie.dir,velocity,Pairing.dot]
  rw [PC141.Tensor.boost]
  norm_num [h1,h2,SpinGap.Pilot.Null.entry_eq,Fin.sum_univ_succ]
  rw [add_comm]
  simp only [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_ofNat]

lemma expand (Y : Data r) (F : JointTest 2) (u v : Space r) (a b : ℂ) :
    Y.lifted ![a • u + b • v, a • u + b • v] F =
      a^2 * Y.lifted ![u,u] F +
      a*b * (Y.lifted ![u,v] F + Y.lifted ![v,u] F) +
      b^2 * Y.lifted ![v,v] F := by
  have left (z : Space r) :
      Y.lifted ![a • u + b • v,z] F =
        a * Y.lifted ![u,z] F + b * Y.lifted ![v,z] F := by
    obtain ⟨T,hT⟩ := Y.slots F ![0,z] 0
    have h (w : Space r) : Y.lifted ![w,z] F = T w := by
      rw [← hT w]
      congr 2
      funext k
      fin_cases k <;> rfl
    rw [h,h,h,map_add,map_smul,map_smul]
    rfl
  have right (z : Space r) :
      Y.lifted ![z,a • u + b • v] F =
        a * Y.lifted ![z,u] F + b * Y.lifted ![z,v] F := by
    obtain ⟨T,hT⟩ := Y.slots F ![z,0] 1
    have h (w : Space r) : Y.lifted ![z,w] F = T w := by
      rw [← hT w]
      congr 2
      funext k
      fin_cases k <;> rfl
    rw [h,h,h,map_add,map_smul,map_smul]
    rfl
  rw [left,right,right]
  ring

def two (ht : r t = 2) (D : Kernels r) (i j : Bool) (F : JointTest 2) :=
  D (pairLabels ht i j) F

lemma lifted_two (hd : WightmanAxioms D) (ht : r t = 2) (i j : Bool) (F : JointTest 2) :
    hd.data.lifted ![component (label ht i), component (label ht j)] F = two ht D i j F := by
  have he : ![component (label ht i), component (label ht j)] = component ∘ pairLabels ht i j := by
    funext k
    fin_cases k <;> rfl
  rw [he,hd.data.lifted_component]
  rfl

lemma mixed_diagonal (hd : WightmanAxioms D) (ht : r t = 2) (s : ℝ) (hs : s^2 = 9/16)
    (F : JointTest 2) :
    two ht D false false (back s F) =
      (5/4 : ℂ)^2 * two ht D false false F +
      5/4 * (s : ℂ) * (two ht D false true F + two ht D true false F) +
      (s : ℂ)^2 * two ht D true true F := by
  let g := Frame.boostAt (velocity s)
  let u := stress ht 1 2
  let v := stress ht 0 2
  have hi := (hd.data.covariant_iff.mp hd.axioms.covariant).2 g ![u,u] (back s F)
  change hd.data.lifted ((action r).onLabel g ∘ ![u,u]) (act 2 g (back s F)) =
    hd.data.lifted ![u,u] (back s F) at hi
  have h : (action r).onLabel g ∘ ![u,u] =
      ![(5/4 : ℂ) • u + (s : ℂ) • v,(5/4 : ℂ) • u + (s : ℂ) • v] := by
    funext k
    fin_cases k <;> exact mix ht s hs
  rw [h,undo,expand] at hi
  simp only [← lifted_two hd ht]
  exact hi.symm

lemma symmetrized (hd : WightmanAxioms D) (ht : r t = 2) (F : JointTest 2) :
    two ht D false true F + two ht D true false F =
      8/15 * (two ht D false false (back (3/4) F) -
              two ht D false false (back (-3/4) F)) := by
  rw [mixed_diagonal hd ht (3/4) (by norm_num), mixed_diagonal hd ht (-3/4) (by norm_num)]
  push_cast
  ring

lemma longitudinal (hd : WightmanAxioms D) (ht : r t = 2) (F : JointTest 2) :
    two ht D true true F =
      8/9 * (two ht D false false (back (3/4) F) +
             two ht D false false (back (-3/4) F)) - 25/9 * two ht D false false F := by
  rw [mixed_diagonal hd ht (3/4) (by norm_num), mixed_diagonal hd ht (-3/4) (by norm_num)]
  push_cast
  ring

/-!
At order two the complete spin test is a single linear functional of
the shear distribution. No symmetry or conservation law is used here.
-/
def packetTest (ht : r t = 2) (a b : Fin 4) (f : Last.Bochner.Test) : JointTest 2 :=
  (cutoff (single ht false (pulse a)) (single ht false (pulse b)) f).test

lemma packet_pair (ht : r t = 2) (D : Kernels r) (i j : Bool) (a b : Fin 4)
    (f : Last.Bochner.Test) :
    packetEval D (cutoff (single ht i (pulse a)) (single ht j (pulse b)) f) =
      two ht D i j (packetTest ht a b f) := by
  let p := cutoff (single ht i (pulse a)) (single ht j (pulse b)) f
  have e : p.labels = pairLabels ht i j := by
    funext k
    change Fin 2 at k
    fin_cases k <;> rfl
  change D p.labels p.test = _
  rw [e]
  unfold two
  congr 1

lemma packet_swap (hd : WightmanAxioms D) (ht : r t = 2) (i j : Bool) (a b : Fin 4)
    (f : Last.Bochner.Test) :
    two ht D i j (packetTest ht a b f) = two ht D i j (packetTest ht b a f) := by
  rw [← packet_pair, ← packet_pair, cutoff_eval, cutoff_eval]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (Last.Bochner.transform f x * ·)
    (exchange_pulses hd (label ht i) (label ht j) a b (Last.Bochner.scale x))

def shearTest (ht : r t = 2) (f : Last.Bochner.Test) : JointTest 2 :=
  let P := packetTest ht 0 1 f
  let Q := packetTest ht 1 1 f
  packetTest ht 0 0 f - (8/15 : ℂ) • (back (3/4) P - back (-3/4) P) +
    ((8/9 : ℂ) • (back (3/4) Q + back (-3/4) Q) - (25/9 : ℂ) • Q)

theorem shear_formula (hd : WightmanAxioms D) (ht : r t = 2) (f : Last.Bochner.Test) :
    spinRead ht D f = two ht D false false (shearTest ht f) := by
  let g (i j : Bool) (a b : Fin 4) :=
    packetEval D (cutoff (single ht i (pulse a)) (single ht j (pulse b)) f)
  change (g false false 0 0 - g false true 0 1) - (g true false 1 0 - g true true 1 1) = _
  simp only [g,packet_pair]
  rw [packet_swap hd ht true false 1 0]
  have h := symmetrized hd ht (packetTest ht 0 1 f)
  have e := longitudinal hd ht (packetTest ht 1 1 f)
  simp only [two] at h e
  simp only [two,shearTest,map_sub,map_add,map_smul,smul_eq_mul]
  linear_combination -h + e

/-!
One fixed left event. All right events range over one rational window.
The single envelope bounds only the shear, on every Schwartz smearing.
-/
variable {I : Type} {V : Windows (Index r)} {A : I → Kernels r} {L : Filter I}
    {C : SpaceTest → ℝ}

abbrev Nodes (ht : r t = 2) (V : Windows (Index r)) := (V (tuple ht false)).Nodes

def row (a : Nodes ht V) (D : Kernels r) (p : Nodes ht V) : ℂ :=
  values (ht := ht) (V := V) D (⟨false,a⟩,⟨false,p⟩)

def Bound (ht : r t = 2) (D : Kernels r) (C : SpaceTest → ℝ) : Prop :=
  ∀ f, diagonal ht D false f ≤ C f

theorem shear_bounded (ha : ∀ k, Kinematics (A k)) (hc : ∀ k, Bound ht (A k) C)
    (f : Fin 2 → SpaceTest) :
    Schwartz.BoundedAt (fun k => A k (pairLabels ht false false)) (product f) := by
  let l := single ht false (f 0)
  let m := single ht false (f 1)
  have he : wordAt (pairLabels ht false false) f = l ++ m := by
    simp only [wordAt,List.ofFn_succ,List.ofFn_zero]
    rfl
  refine ⟨Real.sqrt (C (Corr.adj (f 0)) * C (f 1)),fun k => Real.le_sqrt_of_sq_le ?_⟩
  have hp : PositiveOn (A k) (· ≤ 1) := ((ha k).truncated (2*1)).positive
  obtain ⟨hx,hy,hxy⟩ := hp.pair (adjointList l) m le_rfl le_rfl
  have h := hxy.trans (mul_le_mul (hc k (Corr.adj (f 0))) (hc k (f 1)) hy
    (hx.trans (hc k (Corr.adj (f 0)))))
  rw [adjoint_twice] at h
  rw [← read_wordAt, he]
  exact h

variable {a : Nodes ht V}

theorem shear_limit (ha : ∀ k, Kinematics (A k)) (hc : ∀ k, Bound ht (A k) C)
    (hd : Kinematics D) (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (F : JointTest 2) :
    Tendsto (fun k => two ht (A k) false false F) L (𝓝 (two ht D false false F)) := by
  apply pinned_limit (Cut.atLength 1 1) (V (tuple ht false)) (V (tuple ht false)) 0
    (x := embed a.val) a.property (shear_bounded ha hc) (Eventually.of_forall fun k =>
      ⟨(ha k).invariant _, tails_of_conserved ((ha k).spectrum _)⟩)
    (hd.invariant _) (tails_of_conserved (hd.spectrum _))
  intro q _ p hp
  have e : pin 0 (embed a.val 0) (embed q) = embed a.val := by
    funext k
    rw [Subsingleton.elim k (0 : Fin 1)]
    simp [pin]
  rw [e]
  have h := hv ⟨p,hp⟩
  simp only [row,values,sample,reflectionEntry_eq] at h
  exact (tendsto_const_smul_iff₀ (reflectionPhase_ne (tuple ht false) (tuple ht false))).mp h

theorem test_limit (ha : ∀ k, WightmanAxioms (A k)) (hc : ∀ k, Bound ht (A k) C)
    (hd : WightmanAxioms D) (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (f : Last.Bochner.Test) :
    Tendsto (fun k => spinRead ht (A k) f) L (𝓝 (spinRead ht D f)) := by
  simp_rw [shear_formula hd, fun k => shear_formula (ha k) ht]
  exact shear_limit (fun k => (ha k).kinematics) hc hd.kinematics hv _

theorem cut_limit [L.NeBot] (ha : ∀ k, WightmanAxioms (A k)) (hc : ∀ k, Bound ht (A k) C)
    (hd : WightmanAxioms D) (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (hs : ∀ᶠ k in L, Threshold ht (A k) δ) : Threshold ht D δ := by
  intro f hf hu
  refine (spin_read hd ht f).symm.trans ?_
  apply tendsto_nhds_unique (test_limit ha hc hd hv f)
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with k hk
  rw [spin_read (ha k)]
  exact (hk f hf hu).symm

/-- Equality of this one row recovers all the probe mass support, even
for targets where positivity of the threshold is unknown. -/
theorem determination (hb : WightmanAxioms B) (hd : WightmanAxioms D)
    (he : row a B = row a D) :
    probeMass ht B = probeMass ht D ∧ ∀ b : ℝ, Threshold ht B b ↔ Threshold ht D b := by
  have htst (f : Last.Bochner.Test) : spinRead ht B f = spinRead ht D f := by
    have hv (p : Nodes ht V) : Tendsto (fun _ : ℕ => row a B p) atTop (𝓝 (row a D p)) := by
      rw [he]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds
      (test_limit (A := fun _ : ℕ => B) (C := diagonal ht B false)
        (fun _ => hb) (fun _ _ => le_rfl) hd hv f)
  have hz (U : Set H4) :
      Last.Bochner.SpectralZero (probeCoefficient (ComponentData.read B) shiftTest (index ht)) U ↔
      Last.Bochner.SpectralZero (probeCoefficient (ComponentData.read D) shiftTest (index ht)) U := by
    unfold Last.Bochner.SpectralZero
    simp_rw [← spin_read hb, ← spin_read hd, htst]
  refine ⟨?_,fun _ => hz _⟩
  unfold probeMass SpinGap.Pilot.Wightman.FieldsOn.probeSupport
  simp_rw [hz]

/-- Each request may use a different comparison hierarchy. -/
def Fits (a : Nodes ht V) (D : Kernels r) (δ : ℝ) (C : SpaceTest → ℝ) : Prop :=
  ∀ s : Finset (Nodes ht V), ∀ ε : ℝ, 0 < ε → ∃ B : Kernels r,
    WightmanAxioms B ∧ Bound ht B C ∧ Threshold ht B δ ∧
      ∀ p ∈ s, dist (row a B p) (row a D p) < ε

/-- Use the finite-request net of StressRows with only one smeared-field bound. -/
theorem Fits.cut (h : Fits a D δ C) (hd : WightmanAxioms D) : Threshold ht D δ := by
  classical
  let J := Finset (Nodes ht V) × ℕ
  choose Y hY using fun z : J => h z.1 (1 / ((z.2 : ℝ) + 1)) (by positivity)
  have hk : Tendsto (fun z : J => z.2) atTop atTop := by
    apply tendsto_atTop.2
    exact fun k => (eventually_ge_atTop (∅,k)).mono fun _ hz => hz.2
  have hv (p : Nodes ht V) : Tendsto (fun z => row a (Y z) p) atTop (𝓝 (row a D p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop ({p},0),
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually (gt_mem_nhds hε)] with z hs hl
    exact ((hY z).2.2.2 p (hs.1 (Finset.mem_singleton_self _))).trans hl
  exact cut_limit (fun z => (hY z).1) (fun z => (hY z).2.1) hd hv
    (Eventually.of_forall fun z => (hY z).2.2.1)

theorem fits_iff (hd : WightmanAxioms D) (a : Nodes ht V) (δ : ℝ) :
    (∃ C, Fits a D δ C) ↔ Threshold ht D δ := by
  refine ⟨fun ⟨_,h⟩ => h.cut hd, fun h => ⟨diagonal ht D false, ?_⟩⟩
  intro _ ε hp
  exact ⟨D, hd, fun _ => le_rfl, h, fun _ _ => by simpa using! hp⟩

theorem separate (hd : WightmanAxioms D) (hn : ¬ Threshold ht D δ)
    (a : Nodes ht V) (C : SpaceTest → ℝ) :
    ∃ s : Finset (Nodes ht V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Nodes ht V → ℂ, (∀ p ∈ s, dist (g p) (row a D p) ≤ ε) →
        ∀ B : Kernels r, WightmanAxioms B → Bound ht B C → Threshold ht B δ →
          ∃ p ∈ s, ε < dist (row a B p) (g p) := by
  have h : ¬ Fits a D δ C := fun h => hn (h.cut hd)
  unfold Fits at h
  push Not at h
  obtain ⟨s,η,hη,he⟩ := h
  refine ⟨s,η/3,by positivity,fun g hg B hb hc hs => ?_⟩
  obtain ⟨p,hp,hp'⟩ := he B hb hc hs
  refine ⟨p,hp,?_⟩
  have h₁ := hg p hp
  have h₂ := hp'.trans (dist_triangle _ (g p) _)
  linarith

/-- Even the envelope can depend on the strictly interior threshold.
Only indices selected at that threshold have to obey it. -/
theorem endpoint (hd : WightmanAxioms D) (hp : 0 < δ)
    (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (ho : ∀ b : ℝ, 0 < b → b < δ → ∃ C : SpaceTest → ℝ,
      ∃ᶠ k in L, WightmanAxioms (A k) ∧ Bound ht (A k) C ∧ Threshold ht (A k) b) :
    Threshold ht D δ := by
  apply SpinGap.Pilot.Limits.endpoint hp
  intro b hb hbδ
  obtain ⟨Z,hz⟩ := ho b hb hbδ
  apply (fits_iff hd a b).mp
  refine ⟨Z,fun s ε hε => ?_⟩
  have hs : ∀ᶠ k in L, ∀ p ∈ s, dist (row a (A k) p) (row a D p) < ε :=
    (eventually_all_finset s).mpr fun p _ => (Metric.tendsto_nhds.mp (hv p)) ε hε
  obtain ⟨k,⟨hk,hk',hk''⟩,hnear⟩ := (hz.and_eventually hs).exists
  exact ⟨A k,hk,hk',hk'',hnear⟩

theorem gap_at_endpoint (hm : Represents D M) (hl : LowOrders ht D) (hp : 0 < δ)
    (hv : ∀ p, Tendsto (fun k => row a (A k) p) L (𝓝 (row a D p)))
    (ho : ∀ b : ℝ, 0 < b → b < δ → ∃ C : SpaceTest → ℝ,
      ∃ᶠ k in L, WightmanAxioms (A k) ∧ Bound ht (A k) C ∧ Threshold ht (A k) b) :
    Gap M δ :=
  low_gap hm (fun _ _ => rfl) hl hp (endpoint hm.axioms hp hv ho)

open ComponentData.FiniteTests
open Constraints (Models)

/-- Only the shear row is observed. The variables of the finite
feasibility test still enforce the full laws for the label family. -/
def data (a : Nodes ht V) (g : Nodes ht V → ℂ) : Set (FiniteTests.Test r) :=
  range fun p => equals
    (observation (sample (ht := ht) (V := V) ⟨false,a⟩)
      (sample (ht := ht) (V := V) ⟨false,p⟩)) (.scalar (g p))

theorem model_data (a : Nodes ht V) (B : Kernels r) (g : Nodes ht V → ℂ) :
    Models (packetEval B) (data a g) ↔ row a B = g := by
  rw [data,Constraints.models_range,funext_iff]
  simp only [equals_iff,eval_observation,row,values]
  rfl

theorem scalar_iff (hd : WightmanAxioms D) (hl : LowOrders ht D)
    (a : Nodes ht V) (δ : ℝ) :
    Scalar.Trials ht δ (data a (row a D)) ↔ 0 < δ ∧ Threshold ht D δ := by
  rw [Scalar.trials_iff]
  constructor
  · rintro ⟨B,hb,hg⟩
    have e := determination hb.axioms hd ((model_data a _ _).mp hg)
    exact ⟨hb.positive,(e.2 δ).mp hb.spin⟩
  rintro ⟨hδ,hs⟩
  exact ⟨D,⟨hδ,hd,hl,hs⟩,(model_data a _ _).mpr rfl⟩

theorem rational_iff [Countable S] (hd : WightmanAxioms D) (hl : LowOrders ht D)
    (a : Nodes ht V) (hδ : 0 < δ) :
    ∃ Q ⊆ (Scalar.Law ht δ ∪ data a (row a D) : Set (FiniteTests.Test r)),
      Q.Countable ∧ (RationalChecks Q ↔ Threshold ht D δ) := by
  obtain ⟨Q,hq,hc,_,he⟩ := rational_reduction (Scalar.Law ht δ ∪ data a (row a D))
  refine ⟨Q,hq,hc,he.trans ?_⟩
  simpa only [Scalar.Trials,hδ,true_and] using! scalar_iff hd hl a δ

theorem physical_of_trials {g : Nodes ht V → ℂ} (h : Scalar.Trials ht δ (data a g))
    (hm : Represents D M) (hl : LowOrders ht D) (he : row a D = g) : Gap M δ := by
  rw [← he,scalar_iff hm.axioms hl] at h
  exact low_gap hm (fun _ _ => rfl) hl h.1 h.2

section Sharp
open SpinGap.Pilot.Covariance (ranks)
variable {m : ℝ} {V : Windows (Index ranks)}

/-- At any positive mass these tests include the boundary, and for
a cut above the boundary each proposed envelope is separated. -/
theorem sharp (hm : 0 < m) (a : Nodes Free.rank V) (hδ : 0 < δ) :
    ((∃ C, Fits a (Free.distributions hm) δ C) ↔ δ ≤ 2*m) ∧
    (Scalar.Trials Free.rank δ (data a (row a (Free.distributions hm))) ↔ δ ≤ 2*m) ∧
    (2*m < δ → ∀ C : SpaceTest → ℝ, ∃ s : Finset (Nodes Free.rank V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Nodes Free.rank V → ℂ, (∀ p ∈ s, dist (g p) (row a (Free.distributions hm) p) ≤ ε) →
        ∀ B : Kernels ranks, WightmanAxioms B → Bound Free.rank B C → Threshold Free.rank B δ →
          ∃ p ∈ s, ε < dist (row a B p) (g p)) := by
  have hd := Free.axioms hm
  have hl : LowOrders Free.rank (Free.distributions hm) :=
    (low_orders_iff hd).mpr ⟨Free.equations hm, Free.charge hm⟩
  have he := Free.edge hm δ hδ
  refine ⟨(fits_iff hd a δ).trans he, ?_, fun h C => ?_⟩
  · exact (scalar_iff hd hl a δ).trans ((and_iff_right hδ).trans he)
  · exact separate hd (fun k => not_le.mpr h (he.mp k)) a C

end Sharp

end PC141.Observations.OneRow
