module

public import PilotConventions

@[expose] public section

/-! Independent signature checks for the two pilot goals and the
remaining conditional implication. This file adds no hypotheses to
the library. All examples are elaborated against its public imports. -/
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace Matrix
open SpinGap SpinGap.Profile SpinGap.Diagonal SpinGap.Pilot
open SpinGap.Pilot.Wightman

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

-- Spectral covariance is a conclusion, including on Borel sets.
example (A : Action E) (P : PVM E)
    (tr : ∀ u q, coeff (P.μ u) q = ⟪u,A.T q u⟫_ℂ) (b : Space3) (u : E) :
    (P.μ u).map (boost b) = P.μ (A.V b u) :=
  A.pushforward tr b u

example (d : Last.Data E) (b : Space3) {S : Set H4} (hS : MeasurableSet S) :
    d.J.projection (Last.Data.dualBoost b ⁻¹' S) =
      (d.M.action.V (-b)).comp ((d.J.projection S).comp (d.M.action.V b)) :=
  d.original_covariance b hS

example (A : Action E) (R : Resolution E)
    (tr : ∀ u q, coeff ((R.weighted u).map R.momentum) q = ⟪u,A.T q u⟫_ℂ) :
    R.LawCovariance := lawCovariance A R tr

variable {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {W : Wightman.System d L} (A : StressTensor W)

-- The new resolution is internal, and has the original laws.
example : A.input.R.LawCovariance := A.input.covariance
example (v : E) :
    joint A.input.R v = (d.J.diagonal v).map Last.mom := A.input.original v
example : ∃! H : E →ₗ.[ℂ] E, Wightman.Generates d H := A.generator
example : KL.Law A.input.R (Full.rho A.operators) A.spin := A.law
example (b : Space3) : A.spin.map (boost b) = A.spin := A.invariant b

-- All noncoincident Euclidean pairs. No condition on either sign
-- of the time or longitudinal spatial coordinate is allowed here.
example (v : Space3) (u w : Fields.Args Stress.rank) :
    AnalyticOnNhd ℂ (fun z => Fields.S (Stress.kernel A.operators) v z u w)
      {z : ℂ | 0 < z.re ∨ z.re < 0 ∨ |z.im| < Real.sqrt (Pairing.dot v v)} :=
  A.continuation v u w
example (u v : Fields.Args Stress.rank) :
    AnalyticOnNhd ℝ (fun q => Fields.euclid (Stress.kernel A.operators) q u v)
      {q : Four | q ≠ 0} := A.punctured u v
example {q : Four} (h : q ≠ 0) :
    A.S (Corr.quarter alongX q) =
      !![A.S q 1 1, -A.S q 1 0; -A.S q 0 1, A.S q 0 0] ∧
    (!![-1,0;0,1] : Tensor.Block) * A.S (Corr.quarter alongX q) =
      Tensor.act !![0,1;-1,0] ((!![1,0;0,-1] : Tensor.Block) * A.S q) :=
  A.axes h
example {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1) (i j : Fin 2) :
    ((!![-1,0;0,1] : Tensor.Block) * A.S (y - Corr.rt x)) i j =
      ⟪A.state (Stress.comp i) x,A.state (Stress.comp j) y⟫_ℂ :=
  A.time hx hy i j
example {x y : Four} (hx : 0 < x.2.1) (hy : 0 < y.2.1) (i j : Fin 2) :
    ((!![1,0;0,-1] : Tensor.Block) * A.S (y - Corr.rx alongX x)) i j =
      ⟪A.along (Stress.comp i) x,A.along (Stress.comp j) y⟫_ℂ :=
  A.space hx hy i j

-- On this general word interface, translations fix the labels.
example (hw : W.Fixed) {q : Four} (h : q ≠ 0) : A.fromWords q = A.S q :=
  A.fromWords_eq hw h
example (hw : W.Fixed) {D : ℝ} (hD : 0 < D) :
    Exponential A.readSignal D ↔ A.spin (StressTensor.window D) = 0 :=
  A.word_criterion hw hD
example (hw : W.Fixed) {D : ℝ} (hD : 0 < D) :
    Exponential A.readSignal D ↔
      d.J.projection (Last.mom ⁻¹' StressTensor.window D) A.shear = 0 :=
  A.word_projection hw hD

-- This last example explicitly requires a common insertion for
-- each smeared word. There is no claim here to derive it from W0-W3.
example {G : W.Generators} {κ : ℂ} (I : A.Insertions G κ) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Wightman.Generates d H) {D : ℝ} (hD : 0 < D)
    (ht : A.spin (StressTensor.window D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  I.gap_mass hk hh hD ht

#print axioms SpinGap.Pilot.Last.Data.original_covariance
#print axioms SpinGap.Pilot.lawCovariance
#print axioms SpinGap.Pilot.Wightman.StressTensor.continuation
#print axioms SpinGap.Pilot.Wightman.StressTensor.axes
#print axioms SpinGap.Pilot.Wightman.StressTensor.fromWords_time
#print axioms SpinGap.Pilot.Wightman.StressTensor.fromWords_space
#print axioms SpinGap.Pilot.Wightman.StressTensor.word_criterion
#print axioms SpinGap.Pilot.Wightman.Multiplet.space_positive
#print axioms SpinGap.Pilot.Wightman.StressTensor.Insertions.gap_mass
#print axioms SpinGap.Pilot.Wightman.StressTensor.Insertions.two_sided
