module

public import DynamicsMain

@[expose] public section

/-! External checks of dynamics on words, joint support and sharp thresholds. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Pilot.Last SpinGap.Pilot.Reconstruction
open SpinGap.Pilot.Shell SpinGap.Pilot.Fock
open SpinGap.Pilot.Wightman.FieldsOn Last.Bochner
open Corr (SpaceTest)
open Flux (Ix)

variable {m b : ℝ} {n : ℕ} {u v : Fock.State} {l r : Words Label} {S : Set H4}
    {x : ℕ → H4} {R : Labels Label}

example (a : H4) (f : SpaceTest) (c : Label) :
    act m c (shiftTest a f) (Dynamics.move m a u) = Dynamics.move m a (act m c f u) :=
  Dynamics.act_move _ _ _ _ _

example (a : H4) : (Fock.data m).W (shiftWord a l) = (Fock.data m).W l :=
  Dynamics.invariant _ _ _
example : Limits.Stationary (Fock.data m) := Dynamics.stationary _
example (a : H4) : (Fock.data m).coefficient l r a =
    bracket m (Fock.vector m l) (Dynamics.move m a (Fock.vector m r)) :=
  Dynamics.coefficient_eq _ _ _ _

example (hm : 0 < m) (z : Tuple n) :
    ((n:ℝ)*m)^2 ≤ Last.square (Dynamics.total m n z) := (Dynamics.total_bounds hm z).2

example (μ : Measure H4) [IsFiniteMeasure μ] (hs : IsOpen S) :
    SpectralZero (charFun μ) S ↔ μ S = 0 := Dynamics.char_zero_iff hs

example (hm : 0 < m) : SpectralZero ((Fock.data m).coefficient l l) futureSetᶜ :=
  Dynamics.forward hm _
example (hm : 0 < m) : SpectralZero ((Fock.data m).coefficient l l) (lowMass m) :=
  Dynamics.gap hm _
example (hm : 0 < m) : energyTests (fun p => (Fock.data m).coefficient p p) = Iic m :=
  Dynamics.cutoff hm
example (hm : 0 < m) : probeSupport (Fock.data m).W shiftTest T = Ici (2*m) :=
  Dynamics.continuum hm
example (hm : 0 < m) (hb : 0 < b) :
    ScalarThreshold (Fock.data m).W shiftTest T b ↔ b ≤ 2*m :=
  Dynamics.threshold hm hb
example (hm : 0 < m) : Limits.Edges (Fock.data m) T m (2*m) := Dynamics.edges hm
example (hm : 0 < m) :
    IsGreatest {r : ℝ | ∀ b : ℝ, 0 < b → ScalarThreshold (Fock.data m).W shiftTest T b →
      r*b ∈ Limits.cuts (Fock.data m)} (1/2) := Dynamics.optimal hm

example (p : H4) (ht : 0 ≤ p 3) (hs : (2*m)^2 ≤ Last.square p) :
    ∃ q, Shell.two m q = p := Dynamics.two_split ht hs
example (hm : 0 < m) (hs : IsOpen S) :
    (∀ p, SpectralZero ((Fock.data m).coefficient p p) S) ↔
      Disjoint S {q : H4 | q = 0 ∨ (0 ≤ q 3 ∧ (Last.square q = m^2 ∨ (2*m)^2 ≤ Last.square q))} :=
  Dynamics.joint hm hs
example (hm : 0 < m) (hs : IsOpen S) :
    Dynamics.Six m S ↔ ∀ p, SpectralZero ((Fock.data m).coefficient p p) S :=
  Dynamics.six_iff hm hs
example (hm : 0 < m) (he : ∀ n, x n 3 = 0)
    (ht : Tendsto (fun n => ‖Last.spatial (x n)‖) atTop atTop) :
    Cluster.Factor (Fock.data m) atTop x := Dynamics.cluster hm he ht
example (hm : 0 < m) : Cluster.SomeSequence (Fock.data m) := Dynamics.sequence hm
example (hm : 0 < m) : Conditions (Fock.data m) R ↔
    (Fock.data m).Covariant R ∧ (Fock.data m).Local := Dynamics.conditions_iff hm R
example (hm : 0 < m) (h : (Fock.data m).Covariant R) (hs : IsOpen S) :
    (Dynamics.vacuum_tests hm h).data.J.projection S = 0 ↔ Disjoint S (Dynamics.region m) :=
  Dynamics.projection hm h hs

#print axioms SpinGap.Pilot.Dynamics.momentum_cons
#print axioms SpinGap.Pilot.Dynamics.phase_cons
#print axioms SpinGap.Pilot.Dynamics.phase_pair
#print axioms SpinGap.Pilot.Dynamics.phase_product
#print axioms SpinGap.Pilot.Dynamics.emit_move
#print axioms SpinGap.Pilot.Dynamics.creation
#print axioms SpinGap.Pilot.Dynamics.annihilation
#print axioms SpinGap.Pilot.Dynamics.create_both
#print axioms SpinGap.Pilot.Dynamics.destroy_both
#print axioms SpinGap.Pilot.Dynamics.exchange_line
#print axioms SpinGap.Pilot.Dynamics.channel_move
#print axioms SpinGap.Pilot.Dynamics.act_move
#print axioms SpinGap.Pilot.Dynamics.word_move
#print axioms SpinGap.Pilot.Dynamics.invariant
#print axioms SpinGap.Pilot.Dynamics.bracket_move
#print axioms SpinGap.Pilot.Dynamics.stationary
#print axioms SpinGap.Pilot.Dynamics.coefficient_eq
#print axioms SpinGap.Pilot.Dynamics.bracket_finite
#print axioms SpinGap.Pilot.Dynamics.total_cont
#print axioms SpinGap.Pilot.Dynamics.add_floor
#print axioms SpinGap.Pilot.Dynamics.mass_floor
#print axioms SpinGap.Pilot.Dynamics.total_bounds
#print axioms SpinGap.Pilot.Dynamics.total_future
#print axioms SpinGap.Pilot.Dynamics.nonempty_floor
#print axioms SpinGap.Pilot.Dynamics.modes_integrable
#print axioms SpinGap.Pilot.Dynamics.char_integrable
#print axioms SpinGap.Pilot.Dynamics.read_char
#print axioms SpinGap.Pilot.Dynamics.char_zero_iff
#print axioms SpinGap.Pilot.Dynamics.law_finite
#print axioms SpinGap.Pilot.Dynamics.part_law
#print axioms SpinGap.Pilot.Dynamics.diagonal_law
#print axioms SpinGap.Pilot.Dynamics.diagonal_read
#print axioms SpinGap.Pilot.Dynamics.avoids
#print axioms SpinGap.Pilot.Dynamics.forward
#print axioms SpinGap.Pilot.Dynamics.gap
#print axioms SpinGap.Pilot.Dynamics.cutoff
#print axioms SpinGap.Pilot.Dynamics.spin_zero
#print axioms SpinGap.Pilot.Dynamics.continuum
#print axioms SpinGap.Pilot.Dynamics.threshold
#print axioms SpinGap.Pilot.Dynamics.edges
#print axioms SpinGap.Pilot.Dynamics.optimal
#print axioms SpinGap.Pilot.Dynamics.one_split
#print axioms SpinGap.Pilot.Dynamics.perpendicular
#print axioms SpinGap.Pilot.Dynamics.transverse
#print axioms SpinGap.Pilot.Dynamics.halves
#print axioms SpinGap.Pilot.Dynamics.two_split
#print axioms SpinGap.Pilot.Dynamics.active_weight
#print axioms SpinGap.Pilot.Dynamics.active_one
#print axioms SpinGap.Pilot.Dynamics.trace_identity
#print axioms SpinGap.Pilot.Dynamics.active_vertex
#print axioms SpinGap.Pilot.Dynamics.active_two
#print axioms SpinGap.Pilot.Dynamics.active_vacuum
#print axioms SpinGap.Pilot.Dynamics.region_closed
#print axioms SpinGap.Pilot.Dynamics.in_region
#print axioms SpinGap.Pilot.Dynamics.detects
#print axioms SpinGap.Pilot.Dynamics.joint
#print axioms SpinGap.Pilot.Dynamics.six_iff
#print axioms SpinGap.Pilot.Dynamics.joint_support
#print axioms SpinGap.Pilot.Dynamics.translation_l1
#print axioms SpinGap.Pilot.Dynamics.vanishing
#print axioms SpinGap.Pilot.Dynamics.offset_small
#print axioms SpinGap.Pilot.Dynamics.offset_flip
#print axioms SpinGap.Pilot.Dynamics.shell_integral
#print axioms SpinGap.Pilot.Dynamics.shell_integrable
#print axioms SpinGap.Pilot.Dynamics.one_decay
#print axioms SpinGap.Pilot.Dynamics.move_quick
#print axioms SpinGap.Pilot.Dynamics.tail_decay
#print axioms SpinGap.Pilot.Dynamics.sector_decay
#print axioms SpinGap.Pilot.Dynamics.bracket_limit
#print axioms SpinGap.Pilot.Dynamics.cluster
#print axioms SpinGap.Pilot.Dynamics.sequence
#print axioms SpinGap.Pilot.Dynamics.conditions_iff
#print axioms SpinGap.Pilot.Dynamics.clusters
#print axioms SpinGap.Pilot.Dynamics.vacuum_tests
#print axioms SpinGap.Pilot.Dynamics.projection
#print axioms SpinGap.Pilot.Dynamics.six_projection
#print axioms SpinGap.Pilot.Dynamics.realization
