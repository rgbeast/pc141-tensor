module

public import PC141JointTests
public import TensorWightman.FixedTails

/-!
# Limits and endpoint certification

Two logically separate routes are checked. An actual hierarchy or a
growing truncation with a controlled cluster limit only needs small
preselected residuals and raw shear tests. If instead full certified
hierarchies occur cofinally, one uniform bound on a selected filter
provides clustering, even when nothing is assumed away from it.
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
namespace PC141.Observations.Stability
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

/-- This quantity is defined even at stages which need not extend to
theories. On the Wightman target it equals the Fourier probe test. -/
def raw (ht : r t = 2) (D : Kernels r) (F : Last.Bochner.Test) :=
  D (pairLabels ht false false) (shearTest ht F)

def LocalSmall (ht : r t = 2) (A : I → Kernels r) (L : Filter I)
    (w : Window) (f : SpaceTest) :=
  ∀ j, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in L, ‖value ht (A k) w f j‖ ≤ ε

def Small (ht : r t = 2) (A : I → Kernels r) (L : Filter I) (δ : ℝ) :=
  ∀ b : ℝ, 0 < b → b < δ → ∀ F : Last.Bochner.Test,
    HasCompactSupport ⇑F → tsupport F ⊆ spinWindow b →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ k in L, ‖raw ht (A k) F‖ ≤ ε

theorem cut (hd : WightmanAxioms D) (hp : 0 < δ)
    (hw : WeakLimitThrough A L D 2) (hs : Small ht A L δ) : Threshold ht D δ := by
  apply SpinGap.Pilot.Limits.endpoint hp
  intro b hb hb' F hc hf
  refine (spin_read hd ht F).symm.trans ?_
  rw [shear_formula hd]
  change raw ht D F = 0
  by_contra hn
  have h := norm_pos_iff.mpr hn
  have hu : Tendsto (fun k => raw ht (A k) F) L (𝓝 (raw ht D F)) :=
    hw le_rfl _ _
  obtain ⟨k,hk,hk'⟩ := ((hs b hb hb' F hc hf _ (half_pos h)).and_eventually
    (hu.norm.eventually (lt_mem_nhds (half_lt_self h)))).exists
  exact (not_lt.mpr hk) hk'

theorem local_values (hv : WeakLimitThrough A L D 4)
    (ht : r t = 2) (w : Window) (f : SpaceTest) (j : Slot r) :
    Tendsto (fun k => value ht (A k) w f j) L (𝓝 (value ht D w f j)) := by
  rcases j with ⟨i,j⟩ | j | C
  · have hn : ∀ u v, (symmetryTerms ht i j f u).length +
        (symmetryTerms ht i j f v).length ≤ 4 := by
      intro u v
      fin_cases u <;> fin_cases v <;> simp [symmetryTerms]
    exact hv.squares hn _
  · have hn : ∀ u v, (divergenceTerms ht j f u).length +
        (divergenceTerms ht j f v).length ≤ 4 := fun _ _ => (by decide : 1+1 ≤ 4)
    exact hv.squares hn _
  · have hn := ward_length (index ht 0 0) C w.test f
    exact hv.squares (fun i j => Nat.add_le_add (hn i) (hn j)) wardSigns

/-- Each raw test may have its own indices and tolerances. Neither
multilinear identity nor Wightman positivity is used at finite stages. -/
theorem prescribed (hd : WightmanAxioms D) (hp : 0 < δ) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (hv : WeakLimitThrough A L D 4)
    (hl : LocalSmall ht A L w f) (hs : Small ht A L δ) : Certified ht D δ :=
  ⟨hp,hd,LocalLaw.close hd ha hw hf (local_values hv ht w f) hl,
      cut hd hp (hv.mono (by decide)) hs⟩

/-- No admissible hierarchy or common positive gap has to be supplied
at a finite stage. The cluster test is essential to this route. -/
theorem genuine [L.NeBot] (hg : Growing A L) (hd : ∀ d, DiagonalTail A L d)
    (he : FixedLimits A L x Staircase) (hc : FrequentCluster A L V)
    (hp : 0 < δ) (ha : 0 < a) (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (hl : LocalSmall ht A L w f) (hs : Small ht A L δ) :
    ∃! D : Kernels r, WeakLimit A L D ∧ Certified ht D δ := by
  obtain ⟨D,⟨hk,hv⟩,_⟩ := (FixedTails.reconstruction hg hd x staircase_covers).mp ⟨he,hc⟩
  exact ⟨D,⟨hv,prescribed hk hp ha hw hf (hv.through 4) hl hs⟩,fun _ u => WeakLimit.unique u.1 hv⟩

/-- Alternative route. A full weak limit becomes admissible by selecting
a filter with a fixed positive interior cut. No diagonal bounds are used. -/
theorem full (h : InteriorCutsAt ht A L δ) (hw : WeakLimit A L D) : Certified ht D δ := by
  obtain ⟨u,hu,hs⟩ := h.select
  have hv : WeakLimit A u D := fun i F => (hw i F).mono_left hu
  have he := Certified.closed hv (hs _ (half_pos h.positive) (half_lt_self h.positive))
  exact h.certify he.axioms (hw.through 4)

/-- The degree-d bound may start on any filter member. It only has to
control certified indices at one interior threshold depending on d. -/
def AlongCuts (ht : r t = 2) (A : I → Kernels r) (L : Filter I) (δ : ℝ) : Prop :=
  ∀ d : ℕ, ∃ b : ℝ, 0 < b ∧ b < δ ∧
    DiagonalTail A (L ⊓ 𝓟 {i | Certified ht (A i) b}) d

theorem selected (h : InteriorCutsAt ht A L δ) (hd : AlongCuts ht A L δ) :
    ∃ (u : Ultrafilter I) (D : Kernels r), ↑u ≤ L ∧ WeakLimit A u D ∧ Certified ht D δ := by
  obtain ⟨u,hu,hs⟩ := h.select
  have he := hs _ (half_pos h.positive) (half_lt_self h.positive)
  have hg : Growing A u := fun d => he.mono fun _ hk => hk.axioms.kinematics.truncated d
  have hb (d : ℕ) : DiagonalTail A u d := by
    obtain ⟨b,hb,hb',s,hs',hbnd⟩ := hd d
    have ht' : ↑u ≤ L ⊓ 𝓟 {i | Certified ht (A i) b} :=
      le_inf hu (le_principal_iff.mpr (hs _ hb hb'))
    exact ⟨s,ht' hs',hbnd⟩
  obtain ⟨D,⟨_,w⟩,_⟩ := FixedTails.ultra u hg hb
  have h' : InteriorCutsAt ht A u δ :=
    ⟨h.positive,fun b hb hb' => (hs b hb hb').frequently⟩
  exact ⟨u,D,hu,w,full h' w⟩

theorem fourth (h : InteriorCutsAt ht A L δ) (hd : AlongCuts ht A L δ)
    (hb : DiagonalTail A L 2) (ha : ∀ᶠ i in L, Truncated (A i) 4)
    (he : FixedLimits A L x (Balanced 4)) :
    ∃ D : Kernels r, Certified ht D δ ∧ WeakLimitThrough A L D 4 ∧
      ∀ B : Kernels r, WightmanAxioms B → WeakLimitThrough A L B 4 →
        SameThrough D B 4 ∧ Certified ht B δ := by
  obtain ⟨u,D,hu,w,hc⟩ := selected h hd
  have : L.NeBot := neBot_of_le hu
  obtain ⟨E,⟨_,_,hv⟩,_⟩ := FixedTails.on_filter he (balanced_covers 4) hb ha
  have hm : SameThrough D E 4 := WeakLimitThrough.unique (w.through 4) (hv.along hu)
  have hw : WeakLimitThrough A L D 4 := by
    intro n hn i F
    rw [hm hn i]
    exact hv hn i F
  exact ⟨D,hc,hw,fun B k v => ⟨hw.unique v,hc.transfer k (hw.unique v)⟩⟩

/-- Another route without a separate cluster assumption on the input.
This one needs cofinally many full theories. -/
theorem fixed (h : InteriorCutsAt ht A L δ) (hg : Growing A L) (hd : ∀ d, DiagonalTail A L d)
    (he : FixedLimits A L x Staircase) :
    ∃! D : Kernels r, WeakLimit A L D ∧ Certified ht D δ := by
  obtain ⟨u,hu,_⟩ := h.select
  have : L.NeBot := neBot_of_le hu
  obtain ⟨D,⟨_,hv⟩,_⟩ := (FixedTails.determination hg hd x staircase_covers).mp he
  exact ⟨D,⟨hv,full h hv⟩,fun _ u => WeakLimit.unique u.1 hv⟩

end PC141.Observations.Stability
