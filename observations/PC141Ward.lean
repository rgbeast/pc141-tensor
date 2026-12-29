module

public import PC141Endpoint
public import MultiPosition

/-!
# Ward hypotheses and changes of realization

A fixed window tests the local charge under the full Wightman hypotheses. Two further
sufficient conditions on the reconstructed fields are the exact and sampled
Euclidean laws. They need tests of unbounded order. Equality of the complete
hierarchy transports the reduced spectrum, also in the absence of a cut.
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
namespace PC141.Observations.Ward
variable {S : Type} {r : S → ℕ} {t : S} {ht : r t = 2} {D B : Kernels r}
    {M : Model (Space r)} {δ : ℝ}

open SpinGap.Pilot.ChargeBoundary (NearZero near_mem)
open SpinGap.Pilot.Reeh (Window)
open SpinGap.Pilot.Wightman.Multiplet (Tests)
open Corr (SpaceTest)
open Fields (Index)
set_option maxHeartbeats 1200000

/-- All components may use a preselected spatial plateau and a single
time test. The support restriction on the second smearing is retained. -/
def FixedChecks (ht : r t = 2) (D : Kernels r) (a : ℝ) (w : Window) : Prop :=
  (∀ i j (f : SpaceTest), HasCompactSupport ⇑f →
    squareNorm D (symmetryTerms ht i j f) ![1,-1] = 0) ∧
  (∀ j (f : SpaceTest), HasCompactSupport ⇑f →
    squareNorm D (divergenceTerms ht j f) (fun i => (SpinGap.Polarization.sign i : ℂ)) = 0) ∧
  ∀ (C : Index r) (ψ : SpaceTest), HasCompactSupport ⇑ψ → tsupport ψ ⊆ NearZero a →
    squareNorm D (wardTerms (index ht 0 0) C w.test ψ) wardSigns = 0

theorem fixed_iff (h : WightmanAxioms D) {a : ℝ} (ha : 0 < a) {w : Window}
    (hw : Window.Fits a w) :
    FixedChecks ht D a w ↔ Equations ht D ∧ Charge ht D := by
  rw [← low_orders_iff h]
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,fun C => ?_⟩
    refine ⟨9*a,by positivity,w.b,w.regular,w.bounded,hw.2,w.α,w.smooth,w.compact,
      hw.1.trans (Ioo_subset_Ioo (by linarith) (by linarith)),w.unit,
      NearZero a,near_mem ha,fun ψ hc _ hs => ?_⟩
    exact h3 C ψ hc hs
  · exact fun q => ⟨q.symmetry,q.conservation,q.fixed h ha hw⟩

variable {κ : ℂ} {P : Tests r}

abbrev family (hm : Represents D M) :=
  (cyclic hm).components (axioms hm.axioms) (fields hm.axioms)

abbrev stressOn (hm : Represents D M) (q : Equations ht D) :=
  (cyclic hm).stress (axioms hm.axioms) (tensorData hm.axioms q)

/-- Evaluate the Euclidean identity on the fields reconstructed from D.
The expression includes the separate vacuum subtractions. -/
def Exact (hm : Represents D M) (q : Equations ht D) (κ : ℂ) : Prop :=
  (family hm).family.EquationOne (stressOn hm q).tensor κ

/-- The sampled lower response in Stage I, equation (1a). For each
nonempty component tuple use one patch and one fine sequence in it. -/
def Sparse (hm : Represents D M) (q : Equations ht D) (κ : ℂ) (P : Tests r) : Prop :=
  (family hm).family.SparseWard (stressOn hm q).tensor κ P

theorem charge_exact (hm : Represents D M) (q : Equations ht D) (hc : Charge ht D) :
    Exact hm q (-1) :=
  (cyclic hm).proposition_one_b (axioms hm.axioms) (fields hm.axioms)
    (tensorData hm.axioms q) (TensorLabels.span r) (charge hm.axioms hc)

theorem Exact.sparse (hm : Represents D M) (q : Equations ht D) (w : Exact hm q κ)
    (P : Tests r) : Sparse hm q κ P := by
  have hw := ((family hm).family.generators (family hm).span).fixed
  intro m i k
  open SpinGap.Pilot.Wightman.Multiplet in
    exact SampleWard.sparse (Ward.sample (EquationOne.ward w) P) hw i k

theorem sparse_gap (hm : Represents D M) (q : Equations ht D) (hk : κ ≠ 0)
    (w : Sparse hm q κ P) (hp : 0 < δ) (hc : Threshold ht D δ) :
    Gap M δ ∧ ∀ u : M.Space, ⟪M.data.o.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖heat hm s u‖ ≤ Real.exp (-(δ/2*s)) * ‖u‖ := by
  have hσ := ((cyclic hm).threshold_spin_iff (axioms hm.axioms)
    (tensorData hm.axioms q) hp).mp (threshold hm.axioms hc)
  have hg := (PC141.Tensor.generator hm _).mpr M.data.generates
  unfold Sparse at w
  obtain ⟨_,_,_,he,hs,hu,_⟩ := w.mass_gap (family hm).span hk hg hp hσ
  have hb := ((system hm).energy_gap_iff (δ/2)).mp he
  rw [(same_generator hm _).mp (system hm).generates] at hb
  exact ⟨⟨(M.data.mass_rayleigh_iff (half_pos hp)).mpr hb,
    (M.data.energy_gap_iff _).mpr hb,hb,hs⟩,hu⟩

theorem exact_gap (hm : Represents D M) (q : Equations ht D) (hk : κ ≠ 0)
    (w : Exact hm q κ) (hp : 0 < δ) (hc : Threshold ht D δ) : Gap M δ :=
  (sparse_gap hm q hk (w.sparse hm q (Tests.full r)) hp hc).1

/-- The edge comparison without assuming a positive cut or a local charge. -/
theorem sparse_edges (hm : Represents D M) (q : Equations ht D) (hk : κ ≠ 0)
    (w : Sparse hm q κ P) (he : Excited D) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' physicalSpectrum M) m ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeMass ht D) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  let V := cyclic hm
  let h := axioms hm.axioms
  let Z := stressOn hm q
  obtain ⟨u,hu,hn⟩ := V.excited.mp (excited hm.axioms he)
  have hh := (PC141.Tensor.generator hm _).mpr M.data.generates
  obtain ⟨m,Δ,hm',hs,hΔ,h1,h2,h3,_⟩ :=
    SpinGap.Pilot.Wightman.FieldsOn.sparse_two_sided
      (C := family hm) (A := Z) hk w hh hu hn
  have hz := SpinGap.Pilot.Wightman.FieldsOn.probe_support (t := V.tests h) Z
  change SpinGap.Pilot.Wightman.FieldsOn.probeSupport
    (V.fields h).vacuumWord (V.fields h).translated (stress ht) = _ at hz
  rw [V.vacuum_words,V.translations] at hz
  refine ⟨m,Δ,hm',hs,?_,h1,h2,h3⟩
  rw [probeMass,support_eq hm.axioms ht,hz]
  exact hΔ

/-- The sparse predicate can be evaluated on the canonical fields of the
input hierarchy. No Hilbert space or generator is supplied to this theorem. -/
theorem sparse_from_distributions (h : WightmanAxioms D) (q : Equations ht D)
    (hk : κ ≠ 0) (w : Sparse h.represents q κ P) (hp : 0 < δ) (hc : Threshold ht D δ) :
    ∃ N : Model (Space r), Represents D N ∧ Gap N δ :=
  ⟨_,h.represents,(sparse_gap h.represents q hk w hp hc).1⟩

theorem exact_from_distributions (h : WightmanAxioms D) (q : Equations ht D)
    (hk : κ ≠ 0) (w : Exact h.represents q κ) (hp : 0 < δ) (hc : Threshold ht D δ) :
    ∃ N : Model (Space r), Represents D N ∧ Gap N δ :=
  ⟨_,h.represents,exact_gap h.represents q hk w hp hc⟩

variable {N : Model (Space r)}

/-- Pull a reduced bounded inverse back by the canonical unitary. -/
theorem pull_inverse (hm : Represents D M) (hn : Represents D N)
    (z : ℂ) (R : N.Space →L[ℂ] N.Space)
    (hR : SpinGap.ReducedInverse N.data.hamiltonian (vacuum N) z R) :
    ∃ S : M.Space →L[ℂ] M.Space, SpinGap.ReducedInverse M.data.hamiltonian (vacuum M) z S := by
  let f := hm.realizes hm.axioms
  let g := hn.realizes hm.axioms
  let U := f.unitary g
  refine ⟨U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp U.toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  have hΩ : U M.data.o.Ω = N.data.o.Ω := f.unitary_vacuum g
  have hinner (v : M.Space) : ⟪N.data.o.Ω,U v⟫_ℂ = ⟪M.data.o.Ω,v⟫_ℂ := by
    rw [← hΩ,U.inner_map_map]
  intro v hv u
  have hg := f.unitary_generator g M.data.generates N.data.generates u (v + z • u)
  change (u,v+z • u) ∈ M.data.hamiltonian.graph ↔
    (U u,U (v+z • u)) ∈ N.data.hamiltonian.graph at hg
  change ⟪M.data.o.Ω,u⟫_ℂ = 0 ∧ (u,v+z • u) ∈ M.data.hamiltonian.graph ↔
    u = U.symm (R (U v))
  have he := hR (U v) ((hinner v).trans hv) (U u)
  rw [← hinner u,hg,map_add,map_smul]
  have eu : u = U.symm (R (U v)) ↔ U u = R (U v) := by
    constructor
    · intro e
      rw [e,U.apply_symm_apply]
    · intro e
      rw [← e,U.symm_apply_apply]
  rw [eu]
  exact he

/-- Equality of the full hierarchy suffices for equality of reduced spectra.
No dynamical assumptions enter the change of realization. -/
theorem same_physical (hm : Represents D M) (hn : Represents D N) :
    physicalSpectrum M = physicalSpectrum N := by
  ext z
  constructor
  · rintro hz ⟨R,hR⟩
    exact hz (pull_inverse hm hn z R hR)
  · rintro hz ⟨R,hR⟩
    exact hz (pull_inverse hn hm z R hR)

theorem move_gap (hm : Represents D M) (hn : Represents D N)
    (hp : 0 < δ) (h : Gap M δ) : Gap N δ := by
  have e : bounds M = bounds N := (bounds_eq hm.axioms hm).trans (bounds_eq hm.axioms hn).symm
  have y : δ/2 ∈ bounds N := e ▸ (show δ/2 ∈ bounds M from h.coercive)
  refine ⟨(N.data.mass_rayleigh_iff (half_pos hp)).mpr y,
    (N.data.energy_gap_iff _).mpr y, y, ?_⟩
  rw [← same_physical hm hn]
  exact h.spectrum

theorem sparse_every_model (h : WightmanAxioms D) (q : Equations ht D)
    (hk : κ ≠ 0) (w : Sparse h.represents q κ P) (hp : 0 < δ) (hc : Threshold ht D δ)
    (hn : Represents D N) : Gap N δ :=
  move_gap h.represents hn hp (sparse_gap h.represents q hk w hp hc).1

theorem exact_every_model (h : WightmanAxioms D) (q : Equations ht D)
    (hk : κ ≠ 0) (w : Exact h.represents q κ) (hp : 0 < δ) (hc : Threshold ht D δ)
    (hn : Represents D N) : Gap N δ :=
  move_gap h.represents hn hp (exact_gap h.represents q hk w hp hc)

theorem sparse_every_edge (h : WightmanAxioms D) (q : Equations ht D)
    (hk : κ ≠ 0) (w : Sparse h.represents q κ P) (he : Excited D)
    (hn : Represents D N) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' physicalSpectrum N) m ∧
      physicalSpectrum N = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeMass ht D) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  rw [← same_physical h.represents hn]
  exact sparse_edges h.represents q hk w he

/-- The modulus of the doubly differentiated Euclidean curl on a spatial
axis, at distance t+2. The shift matches unit heat damping on both vectors. -/
def axis (hm : Represents D M) (q : Equations ht D) (s : ℝ) :=
  (stressOn hm q).tensor.signal (s+2)

theorem axis_iff (hm : Represents D M) (q : Equations ht D) (hp : 0 < δ) :
    Threshold ht D δ ↔ SpinGap.Exponential (axis hm q) δ := by
  let Z := stressOn hm q
  have e := (SpinGap.Pilot.Curl.exp_iff (f := Z.tensor.signal)
    (g := axis hm q) (d := δ) (fun _ _ => rfl))
  rw [← e,Z.signal hp,Z.null_iff measurableSet_Ioo]
  exact (PC141.Tensor.threshold_iff hm.axioms ht δ).symm.trans
    ((cyclic hm).threshold_spin_iff (axioms hm.axioms) (tensorData hm.axioms q) hp)

/-- The same test with an arbitrarily sparse sequence of upper bounds.
No assumptions on the Ward law or the presence of excitations. -/
theorem sparse_axis_iff (hm : Represents D M) (q : Equations ht D) (hp : 0 < δ) :
    Threshold ht D δ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ s in atTop, axis hm q s ≤ c * Real.exp (-(s*δ)) := by
  constructor
  · intro w
    obtain ⟨c,hc,he⟩ := (axis_iff hm q hp).mp w
    exact ⟨c,hc,he.frequently⟩
  · rintro ⟨c,hc,he⟩
    let Z := stressOn hm q
    let B := Z.tensor
    apply (axis_iff hm q hp).mpr
    by_cases hn : B.shear = 0
    · have e := (SpinGap.Pilot.Curl.exp_iff (f := B.signal)
        (g := axis hm q) (d := δ) (fun _ _ => rfl))
      rw [← e,B.projection hp,hn,map_zero]
    have hg := SpinGap.Pilot.Full.sharp B.operators B.tensorial B.symmetric B.conserved hn
    change SpinGap.Sharp (B.input.R.correlator B.shear) B.input.R.spinEdge at hg
    have hu (s : ℝ) (hs : 0 ≤ s) : axis hm q s = B.input.R.correlator B.shear s :=
      SpinGap.Pilot.Curl.space_shift B.operators B.tensorial B.symmetric B.conserved s hs
    have hle : δ ≤ B.input.R.spinEdge := by
      refine hg.sparse.mp ⟨c,hc,?_⟩
      exact (he.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun s hs =>
        (hu s hs.2).symm.le.trans hs.1
    obtain ⟨a,ha,hs⟩ := hg.best.mpr hle
    refine ⟨a,ha,?_⟩
    filter_upwards [hs,eventually_ge_atTop (0:ℝ)] with s hs he
    exact (hu s he).le.trans hs

/-- No common observation times or exponential prefactor at the endpoint. -/
theorem interior_axis (hm : Represents D M) (q : Equations ht D) (hp : 0 < δ)
    (hx : ∀ b : ℝ, 0 < b → b < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ s in atTop, axis hm q s ≤ c * Real.exp (-(s*b))) :
    Threshold ht D δ :=
  SpinGap.Pilot.Limits.endpoint hp (fun b hb hd => (sparse_axis_iff hm q hb).mpr (hx b hb hd))

end PC141.Observations.Ward
