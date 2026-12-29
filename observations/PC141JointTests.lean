module

public import PC141Shear
public import PC141LocalTests
public import PC141Ward
public import PC141Compare

/-!
# Testing the spin gap with one shear row and a fixed set of local residuals

The local data and the spectral data have different roles. All conclusions about physical edges are for
admissible completions of the indicated label family.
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
namespace PC141.Observations.Joint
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

variable {x : Nodes ht V}

/-- A true physical lower bound excludes low spin mass even without a
translation charge. The charge is used in the opposite direction. -/
theorem cut_of_bound (hm : Represents D M) (q : Equations ht D)
    (hp : 0 < δ) (hb : δ ∈ bounds M) : Threshold ht D δ := by
  let Z := Ward.stressOn hm q
  have hb' := hb
  unfold bounds at hb'
  rw [← (same_generator hm _).mp (system hm).generates] at hb'
  have hz := ((system hm).mass_rayleigh_iff hp).mpr hb'
  apply (PC141.Tensor.threshold_iff hm.axioms ht δ).mp
  apply ((cyclic hm).threshold_spin_iff (axioms hm.axioms)
    (tensorData hm.axioms q) hp).mpr
  apply (Z.null_iff measurableSet_Ioo).mp
  apply (Z.project hp).mpr
  let J := (system hm).J
  apply (J.null_vector (SpinGap.Pilot.Wightman.FieldsOn.spinWindow_open δ).measurableSet Z.probe).mp
  refine measure_mono_null ?_ ((J.null_iff (Last.mass_open δ).measurableSet).mp hz Z.probe)
  intro p h
  refine ⟨?_,h.2⟩
  rintro rfl
  have h' : 0 < Last.square (0:H4) := h.1
  simp [Last.square] at h'
  exact (not_lt.mpr (sq_nonneg _)) h'

/-- A failed positive cut detects a genuine excitation. -/
theorem excited_of_failure (hm : Represents D M) (q : Equations ht D)
    (hp : 0 < δ) (hf : ¬ Threshold ht D δ) : Excited D := by
  by_contra he
  exact hf (cut_of_bound hm q hp (all_bounds hm he δ))

theorem excited_iff (hm : Represents D M) (hl : LowOrders ht D) :
    Excited D ↔ ∃ b : ℝ, 0 < b ∧ ¬ Threshold ht D b := by
  obtain ⟨q,c⟩ := (low_orders_iff hm.axioms).mp hl
  constructor
  · intro he
    obtain ⟨m,d,_,_,_,hc,hm',hmd,_⟩ := exact_spectrum hm q c he
    have h : 0 < d+1 := by linarith
    exact ⟨d+1,h,fun ht => by linarith [(hc (d+1) h).mp ht]⟩
  · rintro ⟨b,hb,h⟩
    exact excited_of_failure hm q hb h

/-- Comparison uses just one shear row. The second hierarchy is tested
for the local laws independently. The two hierarchies may disagree on
other two-point distributions and on the remaining orders. -/
theorem compare (hm : Represents D M) (hn : Represents B N)
    (ld : LowOrders ht D) (lb : LowOrders ht B) (hr : row x D = row x B)
    (he : Excited D) :
    Excited B ∧ ∃ m n Δ : ℝ, bounds M = Iic m ∧ bounds N = Iic n ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
      physicalSpectrum N = {z | z.im = 0 ∧ n ≤ z.re} ∧
      IsLeast (probeMass ht D) Δ ∧ IsLeast (probeMass ht B) Δ ∧
      0 ≤ m ∧ 0 ≤ n ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ n ≤ Δ ∧ Δ ≤ 2*n ∧
      m/2 ≤ n ∧ n/2 ≤ m ∧ (0 < m ↔ 0 < n) := by
  obtain ⟨hΔ,htst⟩ := determination hm.axioms hn.axioms hr
  have he' := (excited_iff hm ld).mp he
  simp_rw [htst] at he'
  have hb := (excited_iff hn lb).mpr he'
  obtain ⟨qd,cd⟩ := (low_orders_iff hm.axioms).mp ld
  obtain ⟨qb,cb⟩ := (low_orders_iff hn.axioms).mp lb
  obtain ⟨m,Δ,hm₁,hm₂,hΔm,_,hm₀,hlo,hhi,hpos⟩ := exact_spectrum hm qd cd he
  obtain ⟨n,d,hn₁,hn₂,hΔn,_,hn₀,hlo',hhi',hpos'⟩ := exact_spectrum hn qb cb hb
  have hq : IsLeast (probeMass ht B) Δ := hΔ ▸ hΔm
  have hdd : d = Δ := hΔn.unique hq
  subst d
  exact ⟨hb,m,n,Δ,hm₁,hn₁,hm₂,hn₂,hΔm,hq,hm₀,hn₀,hlo,hhi,hlo',hhi',
    by linarith,by linarith,hpos.trans hpos'.symm⟩

/-- Exact local values and one unbounded family of rational Euclidean values. -/
abbrev Readings (ht : r t = 2) (V : Windows (Index r)) := Slot r ⊕ Nodes ht V

def obs (w : Window) (f : SpaceTest) (x : Nodes ht V) (D : Kernels r) :
    Readings ht V → ℂ := Sum.elim (value ht D w f) (row x D)

theorem transfer (hd : Certified ht D δ) (hb : WightmanAxioms B)
    (ha : 0 < a) (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (he : obs w f x D = obs w f x B) : Certified ht B δ := by
  refine ⟨hd.positive,hb,(value_iff hb ha hw hf).mp ?_,?_⟩
  · intro j
    have h : value ht D w f j = value ht B w f j := congrFun he (.inl j)
    exact h.symm.trans ((value_iff hd.axioms ha hw hf).mpr hd.tests j)
  · have h : row x D = row x B := funext fun p => congrFun he (.inr p)
    exact ((determination hd.axioms hb h).2 δ).mp hd.spin

/-- Each finite approximation must satisfy the exact cuts and local
laws, and the same a priori shear bound. It may depend on the request. -/
def Approx (w : Window) (f : SpaceTest) (x : Nodes ht V)
    (D : Kernels r) (δ : ℝ) (Z : SpaceTest → ℝ) : Prop :=
  ∀ s : Finset (Readings ht V), ∀ ε : ℝ, 0 < ε → ∃ B : Kernels r,
    Certified ht B δ ∧ OneRow.Bound ht B Z ∧
      ∀ p ∈ s, dist (obs w f x B p) (obs w f x D p) < ε

theorem approx_iff (hd : WightmanAxioms D) (ha : 0 < a)
    (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f) (x : Nodes ht V) (hp : 0 < δ) :
    (∃ Z, Approx w f x D δ Z) ↔ Certified ht D δ := by
  classical
  constructor
  · rintro ⟨Z,hz⟩
    refine ⟨hp,hd,(value_iff hd ha hw hf).mp ?_,(fits_iff hd x δ).mp ⟨Z,?_⟩⟩
    · intro j
      by_contra hn
      obtain ⟨B,hb,_,he⟩ := hz {.inl j} _ (norm_pos_iff.mpr hn)
      have h : dist (value ht B w f j) (value ht D w f j) < ‖value ht D w f j‖ :=
        he (.inl j) (Finset.mem_singleton_self _)
      rw [(value_iff hb.axioms ha hw hf).mpr hb.tests j,dist_zero_left] at h
      exact (lt_irrefl _ h)
    · intro s ε hε
      obtain ⟨B,hb,hu,he⟩ := hz (s.image Sum.inr) ε hε
      exact ⟨B,hb.axioms,hu,hb.spin,fun p h => he (.inr p) (Finset.mem_image_of_mem _ h)⟩
  · intro u
    exact ⟨PC141.Tensor.StressPair.diagonal ht D false,
      fun s ε hε => ⟨D,u,fun _ => le_rfl,fun _ _ => by simpa using! hε⟩⟩

/-- Finite, robust rejection of the entire certificate for each specified
envelope. The location of the witness and the error tolerance can depend
on the target and on the envelope. -/
theorem reject (hd : WightmanAxioms D) (ha : 0 < a) (hw : Window.Fits a w)
    (hf : WaveTest (NearZero a) f) (x : Nodes ht V) (hp : 0 < δ) (hn : ¬ Certified ht D δ)
    (Z : SpaceTest → ℝ) :
    ∃ s : Finset (Readings ht V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Readings ht V → ℂ, (∀ p ∈ s, dist (g p) (obs w f x D p) ≤ ε) →
        ∀ B : Kernels r, Certified ht B δ → OneRow.Bound ht B Z →
          ∃ p ∈ s, ε < dist (obs w f x B p) (g p) := by
  have h : ¬ Approx w f x D δ Z :=
    fun h => hn ((approx_iff hd ha hw hf x hp).mp ⟨Z,h⟩)
  unfold Approx at h
  push Not at h
  obtain ⟨s,η,hη,he⟩ := h
  refine ⟨s,η/3,by positivity,fun g hg B hb hz => ?_⟩
  obtain ⟨p,hp,hp'⟩ := he B hb hz
  exact ⟨p,hp,by linarith [hg p hp,hp'.trans (dist_triangle _ (g p) _)]⟩

/-- A given Wightman target, coordinatewise convergence and independent
cofinal tests suffice. No uniform bound on the whole net is required. -/
theorem endpoint {I : Type} {A : I → Kernels r} {L : Filter I}
    (hd : WightmanAxioms D) (ha : 0 < a) (hw : Window.Fits a w) (hf : WaveTest (NearZero a) f)
    (hp : 0 < δ) (x : Nodes ht V)
    (hv : ∀ p, Tendsto (fun k => obs w f x (A k) p) L (𝓝 (obs w f x D p)))
    (hl : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in L, ‖value ht (A k) w f j‖ ≤ ε)
    (hs : ∀ b : ℝ, 0 < b → b < δ → ∃ Z : SpaceTest → ℝ,
      ∃ᶠ k in L, WightmanAxioms (A k) ∧ OneRow.Bound ht (A k) Z ∧ Threshold ht (A k) b) :
    Certified ht D δ :=
  ⟨hp,hd,LocalLaw.close hd ha hw hf (fun j => hv (.inl j)) hl,
    OneRow.endpoint (a := x) hd hp (fun p => hv (.inr p)) hs⟩

end PC141.Observations.Joint
