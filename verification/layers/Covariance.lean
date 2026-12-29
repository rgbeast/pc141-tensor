module

public import CovarianceMain

@[expose] public section

/-! Independent signatures for the shell symmetry and the GNS representation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Pilot.Last SpinGap.Pilot.Reconstruction
open SpinGap.Pilot.Shell SpinGap.Pilot.Fock
open Corr (SpaceTest)
open Flux (Ix)
open Covariance

variable {m : ℝ} {g : Last.Proper} {u v : Fock.State} {l r : Words Label} {S : Set H4}
    {k : Space3} {f : SpaceTest} {c : Label} {i j : Ix} {D : ℝ}

example : four m (rotate m g k) = linear g (four m k) := four_rotate _ _ _
example : Bijective (rotate m g) := rotate_bijective _ _
example (hm : 0 < m) : HasFDerivAt (rotate m g) (derivative m g k) k := d_rotate hm _ _
example (hm : 0 < m) : (derivative m g k).det =
    FreeScalar.energy m (rotate m g k) / FreeScalar.energy m k := jacobian hm _ _
example (hm : 0 < m) : MeasurePreserving (rotate m g) (σ m) (σ m) := rotate_preserves hm _
example (hm : 0 < m) (a : Space3 → ℂ) :
    (∫ k, a (rotate m g k) ∂σ m) = ∫ k, a k ∂σ m := integral_rotate hm _ _
example (p : H4) :
    Reeh.response (Covariance.dual g p) ((frameOf g).onTest f) = Reeh.response p f :=
  response_frame _ _ _
example : Covariance.transform g (Fock.adj c) = Fock.adj (Covariance.transform g c) :=
  transform_adj _ _
example : Covariance.transform g (T i j) = blend T (linear g (Null.U i)) (linear g (Null.U j)) :=
  transform_tensor _ _ _
example : Reconstruction.Components (Fock.data m) labels ranks := multiplet _
example : Reeh.Current (Fock.data m) labels := current _

example (hm : 0 < m) (h : Matches m g u v) (hv : Good v) :
    Matches m g (act m c f u) (act m (Covariance.transform g c) (test g f) v) :=
  act_match hm h hv _ _
example (hm : 0 < m) :
    Matches m g (Fock.vector m l) (Fock.vector m (labels.act (frameOf g) l)) :=
  vector_frame hm _ _
example (hm : 0 < m) : (Fock.data m).Covariant labels := covariance hm
example (hm : 0 < m) (d : Frame) :
    (Fock.data m).W (labels.act d l) = (Fock.data m).W l := Covariance.invariant hm _ _
example (hm : 0 < m) (hs : IsOpen S) :
    (Covariance.system hm).J.projection S = 0 ↔ Disjoint S (Dynamics.region m) :=
  Covariance.spectral hm hs
example (hm : 0 < m) (hs : IsOpen S) :
    (Covariance.system hm).J.projection S = 0 ↔ Dynamics.Six m S := six hm hs
example (hm : 0 < m) (hs : IsOpen S) (hne : S.Nonempty) :
    Last.Total (fun p : {p : Words Label // Reeh.Localized S p} => (Dynamics.V m).ket p.1) :=
  cyclic hm hs hne
example (hm : 0 < m) (hs : IsOpen S) (hne : S.Nonempty) (N : ℕ) :
    Last.Total (fun p : Reeh.selected (range basis) S N => (Dynamics.V m).ket p.1) :=
  sampled hm hs hne _
example (hm : 0 < m) :
    Conditions (Fock.data m) labels ↔ (Fock.data m).Local := conditions_iff hm
example (hm : 0 < m) (hl : (Fock.data m).Local) (P : Criterion.Probes D) :
    Reeh.Normalized (Fock.data m) labels T generators ↔ charges m P := charge_iff hm hl P

#print axioms SpinGap.Pilot.Covariance.block_det
#print axioms SpinGap.Pilot.Covariance.det_comp
#print axioms SpinGap.Pilot.Covariance.linear_mul
#print axioms SpinGap.Pilot.Covariance.quad_four
#print axioms SpinGap.Pilot.Covariance.four_rotate
#print axioms SpinGap.Pilot.Covariance.rotate_bijective
#print axioms SpinGap.Pilot.Covariance.rotate_cont
#print axioms SpinGap.Pilot.Covariance.energy_strict
#print axioms SpinGap.Pilot.Covariance.d_four
#print axioms SpinGap.Pilot.Covariance.tangent_spec
#print axioms SpinGap.Pilot.Covariance.d_rotate
#print axioms SpinGap.Pilot.Covariance.det_normal
#print axioms SpinGap.Pilot.Covariance.det_extend
#print axioms SpinGap.Pilot.Covariance.det_adapted
#print axioms SpinGap.Pilot.Covariance.jacobian
#print axioms SpinGap.Pilot.Covariance.density
#print axioms SpinGap.Pilot.Covariance.integral_rotate
#print axioms SpinGap.Pilot.Covariance.rotate_preserves
#print axioms SpinGap.Pilot.Covariance.dual_point
#print axioms SpinGap.Pilot.Covariance.dual_pair
#print axioms SpinGap.Pilot.Covariance.dual_transfer
#print axioms SpinGap.Pilot.Covariance.event_map
#print axioms SpinGap.Pilot.Covariance.event_orthogonal
#print axioms SpinGap.Pilot.Covariance.response_frame
#print axioms SpinGap.Pilot.Covariance.blend_axes
#print axioms SpinGap.Pilot.Covariance.expand_four
#print axioms SpinGap.Pilot.Covariance.bilinear_of_axes
#print axioms SpinGap.Pilot.Covariance.blend_action
#print axioms SpinGap.Pilot.Covariance.complex_blend
#print axioms SpinGap.Pilot.Covariance.transform_basis
#print axioms SpinGap.Pilot.Covariance.transform_tensor
#print axioms SpinGap.Pilot.Covariance.transform_blend
#print axioms SpinGap.Pilot.Covariance.transform_mul
#print axioms SpinGap.Pilot.Covariance.transform_one
#print axioms SpinGap.Pilot.Covariance.transform_adj
#print axioms SpinGap.Pilot.Covariance.boost_tensor
#print axioms SpinGap.Pilot.Covariance.component_span
#print axioms SpinGap.Pilot.Covariance.pair_contract
#print axioms SpinGap.Pilot.Covariance.component_boost
#print axioms SpinGap.Pilot.Covariance.symbol_frame
#print axioms SpinGap.Pilot.Covariance.mink_axis
#print axioms SpinGap.Pilot.Covariance.line_axis
#print axioms SpinGap.Pilot.Covariance.symbol_out
#print axioms SpinGap.Pilot.Covariance.symbol_cross
#print axioms SpinGap.Pilot.Covariance.blend_symbol
#print axioms SpinGap.Pilot.Covariance.blend_vertex
#print axioms SpinGap.Pilot.Covariance.blend_cross
#print axioms SpinGap.Pilot.Covariance.transform_outgoing
#print axioms SpinGap.Pilot.Covariance.transform_incoming
#print axioms SpinGap.Pilot.Covariance.transform_scatter
#print axioms SpinGap.Pilot.Covariance.emit_family
#print axioms SpinGap.Pilot.Covariance.emit_frame
#print axioms SpinGap.Pilot.Covariance.absorb_frame
#print axioms SpinGap.Pilot.Covariance.field_match
#print axioms SpinGap.Pilot.Covariance.pair_out
#print axioms SpinGap.Pilot.Covariance.pair_in
#print axioms SpinGap.Pilot.Covariance.pair_mixed
#print axioms SpinGap.Pilot.Covariance.act_sum
#print axioms SpinGap.Pilot.Covariance.transform_sum
#print axioms SpinGap.Pilot.Covariance.tensor_match
#print axioms SpinGap.Pilot.Covariance.channel_match
#print axioms SpinGap.Pilot.Covariance.act_match
#print axioms SpinGap.Pilot.Covariance.vector_frame
#print axioms SpinGap.Pilot.Covariance.homogeneous
#print axioms SpinGap.Pilot.Covariance.split_frame
#print axioms SpinGap.Pilot.Covariance.invariant
#print axioms SpinGap.Pilot.Covariance.covariance
#print axioms SpinGap.Pilot.Covariance.conditions_iff
#print axioms SpinGap.Pilot.Covariance.spectral
#print axioms SpinGap.Pilot.Covariance.six
#print axioms SpinGap.Pilot.Covariance.mixed
#print axioms SpinGap.Pilot.Covariance.unique
#print axioms SpinGap.Pilot.Covariance.spectrum
#print axioms SpinGap.Pilot.Covariance.cyclic
#print axioms SpinGap.Pilot.Covariance.sampled
#print axioms SpinGap.Pilot.Covariance.generator_span
#print axioms SpinGap.Pilot.Covariance.charge_iff
#print axioms SpinGap.Pilot.Covariance.saturation
#print axioms SpinGap.Pilot.Covariance.realization
