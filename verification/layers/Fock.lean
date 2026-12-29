module

public import FockMain

@[expose] public section

/-! Public signatures for the common domain and the two kernels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Pilot.Last SpinGap.Pilot.Reconstruction
open SpinGap.Pilot.Shell SpinGap.Pilot.Fock
open Corr (SpaceTest)
open Flux (Ix)

variable {m : ℝ} {n : ℕ} {u v : Fock.State} {f g : SpaceTest} {i j : Ix}
    {K : FreeScalar.Pair → ℂ} {c : Fock.Label} {a : Space3 → ℂ}

example {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.HasTemperateGrowth]
    {G : X × Y → ℂ} (h : Rapid G) :
    Rapid (fun y => ∫ x, G (x,y) ∂μ) := Fock.integrate h μ

example (p : Fin (n+1)) :
    MeasurePreserving (extract p) (sector m (n+1)) ((Fock.σ m).prod (sector m n)) :=
  split_measure m p

example (hu : Good u) : 0 ≤ (bracket m u u).re := bracket_nonnegative m hu

example (hu : Good u) (hv : Good v) (ha : Rapid a) :
    bracket m u (create a v) = bracket m (destroy m (fun k => conj (a k)) u) v :=
  adjoint_create m ha hu hv

example (hu : Good u) (hv : Good v) (h : Rapid K) :
    bracket m u (createPair K v) = bracket m (destroyPair m (starPair K) u) v :=
  adjoint_pair m h hu hv

example (hu : Good u) (hv : Good v) (h : Mixed K) (ha : Mixed (reflected K)) :
    bracket m u (exchange m K v) = bracket m (exchange m (reflected K) u) v :=
  adjoint_exchange m h ha hu hv

example : Mixed (scatter m i j f) := scatter_mixed m i j f
example (hu : Good u) : Good (Fock.field m f u) := hu.field m f
example (hu : Good u) : Good (Fock.tensor m i j f u) := hu.tensor m i j f
example (hu : Good u) (hv : Good v) :
    bracket m u (Fock.tensor m i j f v) = bracket m (Fock.tensor m i j (Corr.adj f) u) v :=
  adjoint_tensor m i j f hu hv

example {X : Type} [MeasurableSpace X] {μ : Measure X} {F : SpaceTest → X → ℂ}
    (h : ∀ x, Slot (fun f => F f x)) (hi : ∀ f, Integrable (F f) μ) :
    Continuous (fun f => ∫ x, F f x ∂μ) := (Slot.integral h hi).cont

example (hu : Good u) (hv : Good v) :
    bracket m u (act m c f v) = bracket m (act m (adj c) (Corr.adj f) u) v :=
  act_adjoint m c f hu hv

example (l : Words Fock.Label) : Good (vector m l) := vector_good _ _
example (l r : Words Fock.Label) :
    (data m).kernel l r = bracket m (vector m l) (vector m r) := gram_value m l r

example (l r : Words Fock.Label) :
    Continuous (fun f : SpaceTest => (data m).W (l ++ (c,f)::r)) :=
  (data m).tempered l r c

example : KernelPositive (fun l r => value m (dagger adj l ++ r)) := vacuum_positive m
example : ScalarForm (data m) m φ := scalar_form m
example : TensorForm (data m) m T := tensor_form m
example (hm : 0 < m) : (data m).Excited := excited hm
example (hm : 0 < m) :
    Particle (data m) m [(φ,Wightman.System.smear Pilot.heat)] ∧ Pairs (data m) m T :=
  (realization hm).2.2.2

example : Wightman.FieldsOn.probeCoefficient (data m).W shiftTest T =
    charFun ((pairMeasure m).map (Shell.two m)) := spin_coefficient _

#print axioms SpinGap.Pilot.Fock.split_bound
#print axioms SpinGap.Pilot.Fock.majorant
#print axioms SpinGap.Pilot.Fock.integrate
#print axioms SpinGap.Pilot.Fock.move_front
#print axioms SpinGap.Pilot.Fock.emit_symmetric
#print axioms SpinGap.Pilot.Fock.emit_tuple
#print axioms SpinGap.Pilot.Fock.good_vacuum
#print axioms SpinGap.Pilot.Fock.Fast.emit
#print axioms SpinGap.Pilot.Fock.split_measure
#print axioms SpinGap.Pilot.Fock.integral_extract
#print axioms SpinGap.Pilot.Fock.average_step
#print axioms SpinGap.Pilot.Fock.average_emit
#print axioms SpinGap.Pilot.Fock.overlap_emit
#print axioms SpinGap.Pilot.Fock.bracket_nonnegative
#print axioms SpinGap.Pilot.Fock.bracket_vacuum
#print axioms SpinGap.Pilot.Fock.overlap_absorb
#print axioms SpinGap.Pilot.Fock.part_emit
#print axioms SpinGap.Pilot.Fock.Good.create
#print axioms SpinGap.Pilot.Fock.Good.destroy
#print axioms SpinGap.Pilot.Fock.adjoint_create
#print axioms SpinGap.Pilot.Fock.adjoint_destroy
#print axioms SpinGap.Pilot.Fock.pair_fast
#print axioms SpinGap.Pilot.Fock.pair_in_fast
#print axioms SpinGap.Pilot.Fock.Good.createPair
#print axioms SpinGap.Pilot.Fock.Good.destroyPair
#print axioms SpinGap.Pilot.Fock.part_pair
#print axioms SpinGap.Pilot.Fock.adjoint_pair
#print axioms SpinGap.Pilot.Fock.Mixed.fast
#print axioms SpinGap.Pilot.Fock.Mixed.weighted
#print axioms SpinGap.Pilot.Fock.Good.exchange
#print axioms SpinGap.Pilot.Fock.swap_exchange
#print axioms SpinGap.Pilot.Fock.adjoint_exchange
#print axioms SpinGap.Pilot.Fock.transfer_bound
#print axioms SpinGap.Pilot.Fock.pulse_mixed
#print axioms SpinGap.Pilot.Fock.crossing_diag
#print axioms SpinGap.Pilot.Fock.crossing_swap
#print axioms SpinGap.Pilot.Fock.vertex_swap
#print axioms SpinGap.Pilot.Fock.outgoing_rapid
#print axioms SpinGap.Pilot.Fock.scatter_mixed
#print axioms SpinGap.Pilot.Fock.scatter_star
#print axioms SpinGap.Pilot.Fock.Good.field
#print axioms SpinGap.Pilot.Fock.Good.tensor
#print axioms SpinGap.Pilot.Fock.adjoint_field
#print axioms SpinGap.Pilot.Fock.adjoint_tensor
#print axioms SpinGap.Pilot.Fock.closed_norm
#print axioms SpinGap.Pilot.Fock.Slot.integral
#print axioms SpinGap.Pilot.Fock.field_slot
#print axioms SpinGap.Pilot.Fock.tensor_slot
#print axioms SpinGap.Pilot.Fock.bracket_slot
#print axioms SpinGap.Pilot.Fock.form_eq_bracket
#print axioms SpinGap.Pilot.Fock.positive
#print axioms SpinGap.Pilot.Fock.basis_span
#print axioms SpinGap.Pilot.Fock.Good.act
#print axioms SpinGap.Pilot.Fock.act_adjoint
#print axioms SpinGap.Pilot.Fock.vector_good
#print axioms SpinGap.Pilot.Fock.reverse_bracket
#print axioms SpinGap.Pilot.Fock.matrix_entry
#print axioms SpinGap.Pilot.Fock.vacuum_positive
#print axioms SpinGap.Pilot.Fock.gram_value
#print axioms SpinGap.Pilot.Fock.scalar_centered
#print axioms SpinGap.Pilot.Fock.tensor_centered
#print axioms SpinGap.Pilot.Fock.field_one
#print axioms SpinGap.Pilot.Fock.tensor_two
#print axioms SpinGap.Pilot.Fock.scalar_form
#print axioms SpinGap.Pilot.Fock.tensor_form
#print axioms SpinGap.Pilot.Fock.variance
#print axioms SpinGap.Pilot.Fock.excited
#print axioms SpinGap.Pilot.Fock.realization
#print axioms SpinGap.Pilot.Fock.spin_coefficient
