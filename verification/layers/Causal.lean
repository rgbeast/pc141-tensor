module

public import CausalMain

@[expose] public section

/-! Independent signatures for the spacelike limit and the operator commutator. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Pilot.Last SpinGap.Pilot.Reconstruction
open SpinGap.Pilot.Shell SpinGap.Pilot.Fock
open Corr (SpaceTest)
open Flux (Ix)
open Causal Wightman
variable {m s t a r : ℝ} {u v : Fock.State} {l : Fock.Momenta}
    {k : Space3} {f g : SpaceTest} {d : Axis} {A B z : ℂ} {x : H4}

example (ha : 0 < a) : Integrable (damping m a) (σ m) := damp_int ha _
example (hz : z ∈ wedge A B) : DifferentiableAt ℂ (path m d A B) z := path_diff _ _ hz
example : AnalyticOnNhd ℂ (path m d A B) (wedge A B) := path_analytic _ _ _ _
example (hm : 0 < m) (hs : 0 < s) : path m d A B s = path m d A B 1 :=
  real_path hm _ _ _ _ hs
example (hm : 0 < m) (h1 : (1:ℂ) ∈ wedge A B) (hz : z ∈ wedge A B) :
    path m d A B z = path m d A B 1 := constant_path hm d h1 hz
example (hx : |t| < r) : Continuous (turned m d t r) := turned_cont hx m d
example : conj (turned m d t r 0) = turned m d t r 0 := turned_real _ _ _ _
example (hm : 0 < m) (hs : 0 < s) (ha : 0 < a) (hx : a ≤ margin x) :
    ‖propagator m s x‖ ≤ ∫ k, damping m a k ∂σ m := prop_bound hm hs ha hx
example (hm : 0 < m) (hx : Last.square x < 0) :
    Tendsto (fun s => propagator m s x - propagator m s (-x)) (𝓝[>] 0) (𝓝 0) :=
  boundary hm hx
example (hs : 0 < s) : position m f s = smeared m f s := position_eq _ hs _
example : Tendsto (smeared m f) (𝓝[>] 0)
    (𝓝 (∫ k, scalar m f k - negative m f k ∂σ m)) := momentum_limit _ _
example (hm : 0 < m) (hf : HasCompactSupport ⇑f)
    (hx : ∀ x ∈ tsupport f, Last.square x < 0) :
    (∫ k, scalar m f k ∂σ m) = ∫ k, negative m f k ∂σ m := pauli_jordan hm hf hx
example (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) : contraction m f g = contraction m g f :=
  crossing_symmetry hm hf hg hs
example {a b : Space3 → ℂ} (ha : Growth a) (hb : Rapid b) (hu : Good u) :
    destroy m a (create b u) l = create b (destroy m a u) l +
      (∫ k, a k * b k ∂σ m) * u l := normal_order _ ha hb hu _
example (hu : Good u) :
    field m f (field m g u) l - field m g (field m f u) l =
      (contraction m f g - contraction m g f) * u l := field_commutator _ _ _ hu _
example (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (hu : Good u) :
    field m f (field m g u) = field m g (field m f u) := field_local hm hf hg hs hu
example (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (p q : Words Label) :
    (Fock.data m).W (p ++ (φ,f) :: (φ,g) :: q) =
    (Fock.data m).W (p ++ (φ,g) :: (φ,f) :: q) := scalar_local hm hf hg hs _ _

#print axioms SpinGap.Pilot.Causal.damp_bound
#print axioms SpinGap.Pilot.Causal.damp_rapid
#print axioms SpinGap.Pilot.Causal.damp_int
#print axioms SpinGap.Pilot.Causal.signs
#print axioms SpinGap.Pilot.Causal.plus_minus
#print axioms SpinGap.Pilot.Causal.kernel_bound
#print axioms SpinGap.Pilot.Causal.linear_bound
#print axioms SpinGap.Pilot.Causal.damp_moment
#print axioms SpinGap.Pilot.Causal.kernel_int
#print axioms SpinGap.Pilot.Causal.wedge_open
#print axioms SpinGap.Pilot.Causal.wedge_convex
#print axioms SpinGap.Pilot.Causal.reciprocal
#print axioms SpinGap.Pilot.Causal.kernel_deriv
#print axioms SpinGap.Pilot.Causal.control
#print axioms SpinGap.Pilot.Causal.path_diff
#print axioms SpinGap.Pilot.Causal.path_analytic
#print axioms SpinGap.Pilot.Causal.coordinates
#print axioms SpinGap.Pilot.Causal.real_path
#print axioms SpinGap.Pilot.Causal.constant_path
#print axioms SpinGap.Pilot.Causal.arg_wedge
#print axioms SpinGap.Pilot.Causal.turn_bound
#print axioms SpinGap.Pilot.Causal.turned_bound
#print axioms SpinGap.Pilot.Causal.turned_cont
#print axioms SpinGap.Pilot.Causal.turned_real
#print axioms SpinGap.Pilot.Causal.prop_cont
#print axioms SpinGap.Pilot.Causal.direction
#print axioms SpinGap.Pilot.Causal.coordinates_phase
#print axioms SpinGap.Pilot.Causal.prop_path
#print axioms SpinGap.Pilot.Causal.prop_turn
#print axioms SpinGap.Pilot.Causal.margin_pos
#print axioms SpinGap.Pilot.Causal.uniform_margin
#print axioms SpinGap.Pilot.Causal.prop_bound
#print axioms SpinGap.Pilot.Causal.prop_opposite
#print axioms SpinGap.Pilot.Causal.boundary
#print axioms SpinGap.Pilot.Causal.position_limit
#print axioms SpinGap.Pilot.Causal.opposite_wave
#print axioms SpinGap.Pilot.Causal.pair_int
#print axioms SpinGap.Pilot.Causal.position_eq
#print axioms SpinGap.Pilot.Causal.damp_unit
#print axioms SpinGap.Pilot.Causal.momentum_limit
#print axioms SpinGap.Pilot.Causal.pauli_jordan
#print axioms SpinGap.Pilot.Causal.reverse_response
#print axioms SpinGap.Pilot.Causal.diff_support
#print axioms SpinGap.Pilot.Causal.crossing_symmetry
#print axioms SpinGap.Pilot.Causal.create_add
#print axioms SpinGap.Pilot.Causal.create_scale
#print axioms SpinGap.Pilot.Causal.destroy_add
#print axioms SpinGap.Pilot.Causal.destroy_scale
#print axioms SpinGap.Pilot.Causal.tail_create
#print axioms SpinGap.Pilot.Causal.tail_destroy
#print axioms SpinGap.Pilot.Causal.commute_create
#print axioms SpinGap.Pilot.Causal.two_fixed
#print axioms SpinGap.Pilot.Causal.commute_destroy
#print axioms SpinGap.Pilot.Causal.normal_order
#print axioms SpinGap.Pilot.Causal.ordered
#print axioms SpinGap.Pilot.Causal.normal_swap
#print axioms SpinGap.Pilot.Causal.field_commutator
#print axioms SpinGap.Pilot.Causal.field_local
#print axioms SpinGap.Pilot.Causal.scalar_local
#print axioms SpinGap.Pilot.Causal.microcausality
