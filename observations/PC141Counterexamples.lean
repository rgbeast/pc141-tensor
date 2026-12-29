module

public import PC141Stability
public import PC141SpinCut

/-!
# Examples separating existence of limits, uniqueness and admissibility

The zero-filled finite stages of a nontrivial hierarchy fail full positivity
yet recover their target. Alternating two masses gives a different warning:
even admissible stages with exact local laws and bounded diagonals do not
force convergence. These tests use the massive scalar construction.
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
open scoped Filter
namespace PC141.Observations.Examples
open Stability
open SpinGap.Pilot.Covariance (ranks)
variable {S : Type} {r : S → ℕ} {t : S} {ht : r t = 2} {D B : Kernels r}
    {M : Model (Space r)} {δ : ℝ}

open Fields (Index)
open Corr (SpaceTest)
open TensorLabels (component)
open SpinGap.Pilot.ChargeBoundary (NearZero near_mem)
open SpinGap.Pilot.Reeh (WaveTest Window)
open LocalLaw OneRow EuclideanStates
open SpinGap.Pilot.Wightman.FieldsOn (threshold_spin)
variable {N : Model (Space r)} {V : Windows (Fields.Index r)}

set_option maxHeartbeats 1200000

variable {a : ℝ} {f : SpaceTest} {w : Window}

variable {I : Type} {A : I → Kernels r} {L : Filter I} {x : Reference V}
open SpinGap.Pilot.Wightman.FieldsOn (spinWindow)
open PC141.Tensor.StressPair (pairLabels)

def stage (D : Kernels r) (k : ℕ) : Kernels r :=
  fun {n} i => if n ≤ k+4 then D i else 0

theorem stage_same (D : Kernels r) (k : ℕ) : SameThrough (stage D k) D (k+4) := by
  intro n hn i
  simp [stage,hn]

theorem stage_weak (D : Kernels r) : WeakLimit (stage D) atTop D := by
  intro n i F
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (DFunLike.congr_fun (stage_same D k (n := n) (by omega) i) F).symm

theorem stage_truncated (h : WightmanAxioms D) (k : ℕ) :
    Truncated (stage D k) (k+4) := by
  have w : WeakLimitThrough (fun _ : ℕ => D) atTop (stage D k) (k+4) := by
    intro n hn i F
    rw [stage_same D k hn i]
    exact tendsto_const_nhds
  exact w.truncated (Eventually.of_forall fun _ => h.kinematics.truncated (k+4))

theorem stage_growing (h : WightmanAxioms D) : Growing (stage D) atTop := by
  intro d
  filter_upwards [eventually_ge_atTop d] with k hk
  exact (stage_truncated h k).mono (by omega)

/-- A zero tail forces every nonempty product to vanish by repeated
Cauchy–Schwarz. No moment determinacy theorem is needed. -/
theorem zero_tail {d : ℕ} (h : WightmanAxioms D) (hz : ZeroAbove D d)
    (l : ComponentList r) (hl : 0 < l.length) : read D l = 0 := by
  have aux (k : ℕ) : ∀ p : ComponentList r, 0 < p.length → d < p.length + k →
      read D p = 0 := by
    induction k with
    | zero =>
      intro p _ hp
      unfold ComponentData.read
      rw [hz (by simpa using! hp : d < p.length)]
      rfl
    | succ k ih =>
      intro p hp hi
      have hlen : (adjointList p ++ p).length = p.length+p.length := by
        simp [adjointList]
      have hq := ih (adjointList p ++ p) (by omega) (by omega)
      have htest := h.diagonal p
      rw [hq,Complex.zero_re] at htest
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (read D p)])
  exact aux d l hl (by omega)

theorem free_stage_invalid {m : ℝ} (hm : 0 < m) (k : ℕ) :
    ¬ WightmanAxioms (stage (Free.distributions hm) k) := by
  intro h
  let D : Kernels ranks := Free.distributions hm
  have hz : ZeroAbove (stage D k) (k+4) := by
    intro n hn i
    simp [stage,not_le.mpr hn]
  have h₁ := zero_tail h hz Free.scalarWord (by decide)
  have h₂ := zero_tail h hz (adjointList Free.scalarWord ++ Free.scalarWord) (by decide)
  rw [SameThrough.read_eq (stage_same (Free.distributions hm) k) Free.scalarWord (show 1 ≤ k+4 by omega)] at h₁
  rw [SameThrough.read_eq (stage_same (Free.distributions hm) k) (adjointList Free.scalarWord ++ Free.scalarWord) (show 2 ≤ k+4 by omega)] at h₂
  apply Free.scalar_variance hm
  rw [h₁,h₂,mul_zero]

theorem free_cert {m : ℝ} (hm : 0 < m) :
    Certified Free.rank (Free.distributions hm) (2*m) :=
  ⟨by positivity,Free.axioms hm,(low_orders_iff (Free.axioms hm)).mpr
    ⟨Free.equations hm,Free.charge hm⟩,(Free.edge hm _ (by positivity)).mpr le_rfl⟩

/-- Verification of every input of the theorem for a growing truncation. -/
theorem stage_conditions (h : Certified ht D δ)
    (ha : 0 < a) (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (x : Reference V) :
    Growing (stage D) atTop ∧ DiagonalBounds (stage D) ∧
    FixedLimits (stage D) atTop x Staircase ∧ FrequentCluster (stage D) atTop V ∧
    LocalSmall ht (stage D) atTop w f ∧ Small ht (stage D) atTop δ := by
  have hv : WeakLimit (stage D) atTop D := stage_weak D
  refine ⟨stage_growing h.axioms,hv.diagonal,fun s t hr _ => ⟨_,hv.all_entries V Staircase s t hr⟩,
    (hv.cluster_iff V).mpr ((window_cluster_iff V).mp h.axioms).2,?_,?_⟩
  · intro j ε hε
    have hl := local_values (hv.through 4) ht w f j
    rw [(value_iff h.axioms ha hw hf).mpr h.tests j] at hl
    have he := hl.norm
    rw [norm_zero] at he
    exact (he.eventually (gt_mem_nhds hε)).frequently.mono fun _ h => h.le
  intro b hb hδ F hc hs ε hε
  have hr : raw ht D F = 0 := by
    change two ht D false false (shearTest ht F) = 0
    rw [← shear_formula h.axioms,spin_read h.axioms]
    exact (h.lower hb hδ.le).spin F hc hs
  exact (Eventually.of_forall fun k => by
    have e : raw ht (stage D k) F = raw ht D F :=
      DFunLike.congr_fun (stage_same D k (n := 2) (by omega) _) _
    rw [e,hr,norm_zero]
    exact hε.le).frequently

/-- Each finite stage is padded by zeros and is not Wightman as a full
hierarchy. Its low orders do have an extension. The limit realizes equality. -/
theorem free_recovery {m : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    {V : Windows (Index ranks)} (x : Reference V) :
    let A := stage (Free.distributions hm)
    (∀ k, ¬ WightmanAxioms (A k)) ∧
      (∃! D : Kernels ranks, WeakLimit A atTop D ∧ Certified Free.rank D (2*m)) ∧
      ∀ D : Kernels ranks, WeakLimit A atTop D → ∀ M : Model (Space ranks),
        Represents D M → bounds M = Iic m := by
  obtain ⟨hg,hd,he,hc,hl,hs⟩ := stage_conditions (free_cert hm) ha hw hf x
  refine ⟨free_stage_invalid hm,
    genuine hg (hd.tail atTop) he hc (by positivity) ha hw hf hl hs,?_⟩
  intro D hx M hM
  have h := WeakLimit.unique hx (stage_weak (Free.distributions hm))
  subst D
  exact Free.energy hM

/-- Interleave free theories of masses 1 and 1/4 with the same ranks. -/
def swap (k : ℕ) : Kernels ranks :=
  if k % 2 = 0 then Free.distributions (show (0:ℝ) < 1 by norm_num)
  else Free.distributions (show (0:ℝ) < 1/4 by norm_num)

theorem even_stage (n : ℕ) :
    @swap (2*n) = (Free.distributions (show (0:ℝ) < 1 by norm_num) : Kernels ranks) := by
  funext m i
  simp [swap]

theorem odd_stage (n : ℕ) :
    @swap (2*n+1) = (Free.distributions (show (0:ℝ) < 1/4 by norm_num) : Kernels ranks) := by
  funext m i
  simp [swap,Nat.add_mod]

theorem every_stage (n : ℕ) : Certified Free.rank (swap n) (1/2) := by
  unfold swap
  split
  · exact (free_cert _).lower (by norm_num) (by norm_num)
  · exact (free_cert _).lower (by norm_num) (by norm_num)

theorem interior : InteriorCuts Free.rank swap 2 := by
  refine ⟨by norm_num,fun b hb he => frequently_atTop.mpr ?_⟩
  intro k
  refine ⟨2*k,by omega,?_⟩
  rw [even_stage]
  exact (free_cert _).lower hb (by linarith)

theorem diagonals : DiagonalBounds swap := by
  intro l
  let obs (D : Kernels ranks) := (ComponentData.read D (adjointList l ++ l)).re
  refine ⟨max (obs (swap 0)) (obs (swap 1)),?_⟩
  intro i
  change obs (swap i) ≤ _
  unfold swap
  by_cases h : i % 2 = 0 <;> simp [h]

theorem incompatible :
    ¬ ∃ D : Kernels ranks, WeakLimitThrough swap atTop D 2 := by
  rintro ⟨D,w⟩
  let X : Kernels ranks := swap 0
  let Y : Kernels ranks := swap 1
  have hX : WeakLimitThrough (fun n => swap (2*n)) atTop X 2 := by
    intro n hn i F
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    simp [X,swap]
  have hY : WeakLimitThrough (fun n => swap (2*n+1)) atTop Y 2 := by
    intro n hn i F
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    simp [Y,swap,Nat.add_mod]
  have te : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have to' : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have he : SameThrough X D 2 := hX.unique (fun hn i F => (w hn i F).comp te)
  have ho : SameThrough Y D 2 := hY.unique (fun hn i F => (w hn i F).comp to')
  have hh : SameThrough X Y 2 := fun hn i => (he hn i).trans (ho hn i).symm
  have hc := (PC141.Observations.cut_through_two Free.rank hh).2 1
  have hxe : Threshold Free.rank X 1 :=
    (Free.edge (show (0:ℝ) < 1 by norm_num) _ zero_lt_one).mpr (by norm_num)
  have hye := hc.mp hxe
  have hz := (Free.edge (show (0:ℝ) < 1/4 by norm_num) _ zero_lt_one).mp hye
  norm_num at hz

theorem no_unique_limit :
    (∃ (u : Ultrafilter ℕ) (D : Kernels ranks),
      ↑u ≤ (atTop : Filter ℕ) ∧ WeakLimit swap u D ∧ Certified Free.rank D 2) ∧
    ¬ ∃ D : Kernels ranks, WeakLimit swap atTop D := by
  refine ⟨InteriorCutsAt.cluster_point interior diagonals,?_⟩
  rintro ⟨D,w⟩
  exact incompatible ⟨D,w.through 2⟩

/-- Even indices stay at mass one. Odd indices have positive masses
approaching zero. Here no uniform control of the odd diagonals is needed. -/
def mass (k : ℕ) : ℝ := if k%2 = 0 then 1 else 1 / ((k:ℝ)+1)
lemma mass_pos (k : ℕ) : 0 < mass k := by
  unfold mass
  split <;> positivity

def shrinking (k : ℕ) : Kernels ranks := Free.distributions (mass_pos k)

lemma even_mass (n : ℕ) : mass (2*n) = 1 := by simp [mass]

theorem all_good (i : ℕ) : WightmanAxioms (shrinking i) ∧ LowOrders Free.rank (shrinking i) ∧
    Excited (shrinking i) := by
  let h := free_cert (mass_pos i)
  exact ⟨h.axioms,h.tests,Free.excited (mass_pos i)⟩

theorem shrinking_interior : InteriorCuts Free.rank shrinking 2 := by
  refine ⟨by norm_num,fun b hb he => frequently_atTop.mpr ?_⟩
  intro k
  refine ⟨2*k,by omega,(free_cert (mass_pos (2*k))).lower hb ?_⟩
  rw [even_mass]
  linarith

/-- Every sufficiently late odd term violates any proposed positive
bound, in every realization. -/
theorem no_floor (b : ℝ) (hb : 0 < b) :
    ∃ᶠ i in atTop, ∀ M : Model (Space ranks), Represents (shrinking i) M → b ∉ bounds M := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/b)
  refine frequently_atTop.mpr fun k => ⟨2*(k+n)+1,by omega,?_⟩
  intro M hm
  rw [Free.energy (hm := mass_pos (2*(k+n)+1)) hm,mem_Iic,not_le]
  simp only [mass,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_eq_of_lt (by decide : 1 < 2),
    ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  rw [div_lt_iff₀ (by positivity)]
  have hn' := (div_lt_iff₀ hb).mp hn
  push_cast
  nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) n)]

theorem along_good_indices : AlongCuts Free.rank shrinking atTop 2 := by
  intro d
  refine ⟨1,by norm_num,by norm_num,{i : ℕ | 2 ≤ i ∧ Certified Free.rank (shrinking i) 1},
    inter_mem (mem_inf_of_left (eventually_ge_atTop 2)) (mem_inf_of_right (mem_principal_self _)),?_⟩
  intro l _
  let F := fun m : {m : ℝ // 0 < m} =>
    (ComponentData.read (Free.distributions m.property) (adjointList l ++ l)).re
  refine ⟨F ⟨1,by norm_num⟩,?_⟩
  rintro i ⟨hi,hc⟩
  have he := (Free.edge (mass_pos i) 1 zero_lt_one).mp hc.spin
  have h : mass i = 1 := by
    unfold mass at *
    split
    · rfl
    · next h =>
      rw [ite_eq_right h,← mul_div_assoc] at he
      have hc : (2:ℝ) ≤ i := by exact_mod_cast hi
      have hle := (le_div_iff₀ (by positivity : 0 < (i:ℝ)+1)).mp he
      linarith
  change F ⟨mass i,mass_pos i⟩ ≤ _
  exact (congrArg F (Subtype.ext h)).le

theorem selection_without_floor :
    (∃ (u : Ultrafilter ℕ) (D : Kernels ranks),
      ↑u ≤ (atTop : Filter ℕ) ∧ WeakLimit shrinking u D ∧ Certified Free.rank D 2) ∧
    ∀ b : ℝ, 0 < b →
      ∃ᶠ i in atTop, ∀ M : Model (Space ranks), Represents (shrinking i) M → b ∉ bounds M :=
  ⟨selected shrinking_interior along_good_indices,no_floor⟩

end PC141.Observations.Examples
