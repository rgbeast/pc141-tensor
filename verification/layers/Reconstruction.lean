module

public import ReconCanonical

@[expose] public section

/-! Public signatures for both the scalar and Hilbert space statements. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Profile SpinGap.Pilot SpinGap.Pilot.Wightman SpinGap.Pilot.Last
open SpinGap.Pilot.Last.Bochner SpinGap.Pilot.Reconstruction
open Wightman.FieldsOn Diagonal
open Corr (SpaceTest)
open Reconstruction.Functionals

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {W : Functionals L} {R : Labels L} {Tag : Type} {r : Tag → ℕ}
    {G : Set L} {D : ℝ}

example {I : Type} (K : I → I → ℂ)
    (h : ∀ f : I →₀ ℂ, 0 ≤ (form K f f).re ∧ (form K f f).im = 0) :
    Nonempty (Realization K) := KernelPositive.exists_cyclic h

example (l : Words L) : W.W (dagger W.A l) = conj (W.W l) := W.adjoint l

example (f : SpaceTest) (x y : H4) : shiftTest x f y = f (y-x) := shift_value x f y

example (l j : Words L) :
    Continuous (fun x => W.W (dagger W.A l ++ shiftWord x j)) := W.continuous_coefficient l j

example (g : Frame) (f : SpaceTest) (x : H4) :
    g.onTest f (g.lin.val.val x + g.offset) = f x := Frame.pull_forward g f x

example (h : Conditions W R) : (observables h).vacuumWord = W.W := recovers h

example (h : Conditions W R) :
    (physical h).J.projection Last.futureSetᶜ = 0 := (physical h).positiveEnergy

example (h : Conditions W R) (u : W.Hilbert)
    (hu : ∀ x, (physical h).M.shift x u = u) :
    ∃ c : ℂ, c • (physical h).o.Ω = u := (physical h).uniqueVacuum u hu

example (h : Conditions W R) (A : TensorData W R) (hD : 0 < D) :
    ScalarThreshold W.W shiftTest A.T D ↔ (stress h A).tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  spin_test h A hD

example (h : Conditions W R) (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) :
    (components h C).family.EquationOne (stress h A).tensor (-1) := ward h C A hg hq

example (h : Conditions W R) (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (l j : Words L) :
    SpectralZero (fun x => W.W (dagger W.A l ++ shiftWord x j))
      {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (fun x => W.W (dagger W.A l ++ shiftWord x j))
      {p | p 3 ∈ Ioo 0 (D/2)} := Functionals.theorem_one h C A hg hq hD ht l j

example (h : Conditions W R) (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : ∃ l, W.W (dagger W.A l ++ l) ≠ conj (W.W l) * W.W l) :
    ∃ m Δ : ℝ, energyTests (fun l => W.coefficient l l) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  Functionals.inequality_two h C A hg hq he

example (h : Conditions W R) (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖System.heatOp (physical h) s u‖ ≤ Real.exp (-(D/2*s)) * ‖u‖) :=
  Functionals.operator_gap h C A hg hq hD ht

example (h : Conditions W R) (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : W.Excited) :
    ∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧
      ∃ m Δ : ℝ, energyTests (fun l => W.coefficient l l) = Iic m ∧
        IsLeast (Complex.re '' reducedSpectrum H (physical h).o) m ∧
        reducedSpectrum H (physical h).o = {z | z.im = 0 ∧ m ≤ z.re} ∧
        IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
        (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
        0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) ∧ (stress h A).probe ≠ 0 ∧
        Tendsto (fun s => -Real.log ((stress h A).tensor.signal s) / s) atTop (𝓝 Δ) :=
  Functionals.operator_edges h C A hg hq he

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : Cyclic W.kernel E) (Y : Cyclic W.kernel F)

example : ∃! U : E ≃ₗᵢ[ℂ] F, ∀ l, U (V.ket l) = Y.ket l := V.unitary Y

example (i : L) (f : SpaceTest) (u : V.domain) :
    V.transport Y (V.field i f u) = Y.field i f (V.transport Y u) :=
  V.intertwines_field Y i f u

example (h : Conditions W R) {S : Set H4} (hs : MeasurableSet S) (u : E) :
    V.identify Y ((V.data h).J.projection S u) =
      (Y.data h).J.projection S (V.identify Y u) := V.intertwines_projection Y h hs u

example (h : Conditions W R) {H : E →ₗ.[ℂ] E} {K : F →ₗ.[ℂ] F}
    (hu : Generates (V.data h) H) (hk : Generates (Y.data h) K) (u v : E) :
    (u,v) ∈ H.graph ↔ (V.identify Y u,V.identify Y v) ∈ K.graph :=
  V.intertwines_generator Y h hu hk u v

example {d : Last.Data E} {B : FieldsOn d L} (C : B.Components r) (i : L) (f : SpaceTest) :
    (Original.realization C).field i f = B.restrictedAt i f := Original.fields_agree C i f

example {d : Last.Data E} {B : FieldsOn d L} (C : B.Components r)
    (h : Conditions (Original.functionals C) R) {S : Set H4} (hs : MeasurableSet S) :
    ((Original.realization C).data h).J.projection S = d.J.projection S :=
  Original.projections_agree C h hs

#print axioms SpinGap.Pilot.Reconstruction.KernelPositive.exists_cyclic
#print axioms SpinGap.Pilot.Reconstruction.KernelPositive.hermitian
#print axioms SpinGap.Pilot.Reconstruction.singles_total
#print axioms SpinGap.Pilot.Reconstruction.Functionals.adjoint
#print axioms SpinGap.Pilot.Reconstruction.Functionals.tempered
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.implement
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.operator_read
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.adjoint
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.locality
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.recover
#print axioms SpinGap.Pilot.Reconstruction.shift_value
#print axioms SpinGap.Pilot.Reconstruction.shift_continuous
#print axioms SpinGap.Pilot.Reconstruction.Functionals.continuous_block
#print axioms SpinGap.Pilot.Reconstruction.Functionals.Covariant.gram
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.implements
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.onto
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.tests
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.vacuum_words
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.symmetric
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.conserved
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.excited
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.proposition_one_b
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.theorem_one
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.inequality_two
#print axioms SpinGap.Pilot.Reconstruction.Functionals.theorem_one
#print axioms SpinGap.Pilot.Reconstruction.Functionals.inequality_two
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.unitary
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.intertwines_field
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.intertwines_motion
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.intertwines_projection
#print axioms SpinGap.Pilot.Reconstruction.Cyclic.intertwines_generator
#print axioms SpinGap.Pilot.Reconstruction.Original.positive
#print axioms SpinGap.Pilot.Reconstruction.Original.fields_agree
#print axioms SpinGap.Pilot.Reconstruction.Original.forward
#print axioms SpinGap.Pilot.Reconstruction.Original.projections_agree
#print axioms SpinGap.Pilot.Reconstruction.Original.generator_agrees
#print axioms SpinGap.Pilot.Reconstruction.Functionals.recovers
#print axioms SpinGap.Pilot.Reconstruction.Functionals.ward
#print axioms SpinGap.Pilot.Reconstruction.Functionals.spin_test
#print axioms SpinGap.Pilot.Reconstruction.Functionals.operator_gap
#print axioms SpinGap.Pilot.Reconstruction.Functionals.operator_edges
