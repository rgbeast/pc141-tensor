module

public import LocalityMain

@[expose] public section

/-! Independent signatures for the weak product limit, the stress insertion and locality. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Pilot.Last SpinGap.Pilot.Reconstruction
open SpinGap.Pilot.Shell SpinGap.Pilot.Fock
open Corr (SpaceTest)
open Flux (Ix)
open Wightman Causal Locality Covariance
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
    {u v w y : Fock.State} {f g : SpaceTest} {c d : Channel} {l r : Words Label}

example (hu : Good u) (hv : Good v) : Rapid (produce m u v) := produce_rapid _ hu hv
example (hu : Good u) (hv : Good v) : Rapid (Locality.remove m u v) := remove_rapid _ hu hv
example (hu : Good u) (hv : Good v) : Rapid (interchange m u v) := interchange_rapid _ hu hv
example {A : Fock.Kernel} (hu : Good u) (h : Fast A) :
    bracket m u (emit A) = ∫ k, bracket m (tailAt k u) (A k) ∂σ m := bracket_emit _ hu h
example (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f v) = (2:ℂ)⁻¹ *
      Locality.evaluate m u v (Locality.multiply m f (Locality.vertex m i j)) :=
  tensor_symbol _ _ _ _ hu hv
example (hu : Good u) (hv : Good v) :
    bracket m u (normal m f g v) = Locality.evaluate m u v (factor m f g) :=
  normal_symbol _ _ _ hu hv
example (a b : Option Ix) (hu : Good u) (hv : Good v) :
    Tendsto (fun n => bracket m u (normal m (spike x n a) (spike x n b) v)) atTop
      (𝓝 (Locality.evaluate m u v (Locality.phase m x (Locality.product m a b)))) :=
  normal_limit m a b x hu hv
example : Locality.canonical m i j (Locality.product m) = Locality.vertex m i j :=
  canonical_vertex _ _ _
example (h : Apart x g) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ n in atTop, ∀ a, Separate (spike x n a) g := spike_apart hg h
example (e : Locality.Domain u v w y) (h : ProductsAgree m g u v w y)
    (hg : HasCompactSupport ⇑g) (hs : Separate f g) :
    bracket m u (tensor m i j f v) = bracket m w (tensor m i j f y) :=
  stress_agrees e h hg hs i j
example (hm : 0 < m) (hg : HasCompactSupport ⇑g) (hs : Separate f g)
    (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f (field m g v)) = bracket m u (field m g (tensor m i j f v)) :=
  stress_scalar hm hg hs i j hu hv
example (hm : 0 < m) (hg : HasCompactSupport ⇑g) (hs : Separate f g)
    (a b : Ix) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f (tensor m a b g v)) =
      bracket m u (tensor m a b g (tensor m i j f v)) :=
  stress_stress hm hg hs i j a b hu hv
example (hm : 0 < m) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : Separate f g) (a b : Label) (hu : Good u) (hv : Good v) :
    bracket m u (act m a f (act m b g v)) = bracket m u (act m b g (act m a f v)) :=
  act_local hm hf hg hs a b hu hv
example (hm : 0 < m) : (Fock.data m).Local := locality hm
example (hm : 0 < m) : Conditions (Fock.data m) labels := conditions hm
example (hm : 0 < m) : TensorData (Fock.data m) labels := Locality.stress hm
example (hm : 0 < m) : (Locality.stress hm).T = T := rfl
example (hm : 0 < m) :
    (m : ℂ)^2 * (Fock.data m).W (l ++ (φ,f)::r) +
    (∑ i, (Polarization.sign i : ℂ) *
      (Fock.data m).W (l ++ (φ,partialLast i (partialLast i f))::r)) = 0 :=
  klein_gordon hm f l r
example (hm : 0 < m) :
    (Fock.data m).W (l ++ (T i j,f)::r) = (Fock.data m).W (l ++ (T j i,f)::r) :=
  Locality.symmetric hm _ _ _ _ _
example (hm : 0 < m) :
    ∑ i, (Polarization.sign i : ℂ) * (Fock.data m).W (l ++ (T i j,partialLast i f)::r) = 0 :=
  Locality.conserved hm _ _ _ _
example (hm : 0 < m) {D : ℝ} (P : Criterion.Probes D) :
    Reeh.Normalized (Fock.data m) labels T generators ↔ charges m P :=
  Locality.normalization_iff hm P

#print axioms SpinGap.Pilot.Locality.part_rapid
#print axioms SpinGap.Pilot.Locality.parts
#print axioms SpinGap.Pilot.Locality.bracket_rapid
#print axioms SpinGap.Pilot.Locality.head_pair
#print axioms SpinGap.Pilot.Locality.bracket_integral
#print axioms SpinGap.Pilot.Locality.bracket_emit
#print axioms SpinGap.Pilot.Locality.bracket_absorb
#print axioms SpinGap.Pilot.Locality.bracket_create
#print axioms SpinGap.Pilot.Locality.bracket_destroy
#print axioms SpinGap.Pilot.Locality.produce_rapid
#print axioms SpinGap.Pilot.Locality.remove_rapid
#print axioms SpinGap.Pilot.Locality.interchange_rapid
#print axioms SpinGap.Pilot.Locality.produce_swap
#print axioms SpinGap.Pilot.Locality.remove_swap
#print axioms SpinGap.Pilot.Locality.weigh_eq
#print axioms SpinGap.Pilot.Locality.weigh_swap
#print axioms SpinGap.Pilot.Locality.weigh_add
#print axioms SpinGap.Pilot.Locality.weigh_sub
#print axioms SpinGap.Pilot.Locality.row_growth
#print axioms SpinGap.Pilot.Locality.scatter_growth
#print axioms SpinGap.Pilot.Locality.bracket_out
#print axioms SpinGap.Pilot.Locality.bracket_in
#print axioms SpinGap.Pilot.Locality.bracket_mixed
#print axioms SpinGap.Pilot.Locality.bracket_tensor
#print axioms SpinGap.Pilot.Locality.read_cc
#print axioms SpinGap.Pilot.Locality.read_dd
#print axioms SpinGap.Pilot.Locality.read_cd
#print axioms SpinGap.Pilot.Locality.normal_good
#print axioms SpinGap.Pilot.Locality.read_normal
#print axioms SpinGap.Pilot.Locality.branch_sum
#print axioms SpinGap.Pilot.Locality.weight_rapid
#print axioms SpinGap.Pilot.Locality.normal_symbol
#print axioms SpinGap.Pilot.Locality.vertex_bounded
#print axioms SpinGap.Pilot.Locality.multiply_branches
#print axioms SpinGap.Pilot.Locality.tensor_symbol
#print axioms SpinGap.Pilot.Locality.evaluate_add
#print axioms SpinGap.Pilot.Locality.evaluate_sub
#print axioms SpinGap.Pilot.Locality.evaluate_scale
#print axioms SpinGap.Pilot.Locality.Valid.add
#print axioms SpinGap.Pilot.Locality.Valid.sub
#print axioms SpinGap.Pilot.Locality.Valid.scale
#print axioms SpinGap.Pilot.Locality.spike_response
#print axioms SpinGap.Pilot.Locality.center_bound
#print axioms SpinGap.Pilot.Locality.lower_negative
#print axioms SpinGap.Pilot.Locality.poly_growth
#print axioms SpinGap.Pilot.Locality.product_bounded
#print axioms SpinGap.Pilot.Locality.phase_bounded
#print axioms SpinGap.Pilot.Locality.cutoff_bound
#print axioms SpinGap.Pilot.Locality.cutoff_limit
#print axioms SpinGap.Pilot.Locality.cutoff_symbol
#print axioms SpinGap.Pilot.Locality.weigh_limit
#print axioms SpinGap.Pilot.Locality.normal_limit
#print axioms SpinGap.Pilot.Locality.canonical_valid
#print axioms SpinGap.Pilot.Locality.product_deriv
#print axioms SpinGap.Pilot.Locality.canonical_vertex
#print axioms SpinGap.Pilot.Locality.canonical_phase
#print axioms SpinGap.Pilot.Locality.raw_integrable
#print axioms SpinGap.Pilot.Locality.weigh_smear
#print axioms SpinGap.Pilot.Locality.evaluate_smear
#print axioms SpinGap.Pilot.Locality.separate_symm
#print axioms SpinGap.Pilot.Locality.spike_compact
#print axioms SpinGap.Pilot.Locality.spike_support
#print axioms SpinGap.Pilot.Locality.apart_nhds
#print axioms SpinGap.Pilot.Locality.spike_apart
#print axioms SpinGap.Pilot.Locality.point_agrees
#print axioms SpinGap.Pilot.Locality.vertex_agrees
#print axioms SpinGap.Pilot.Locality.stress_agrees
#print axioms SpinGap.Pilot.Locality.scalar_commutes
#print axioms SpinGap.Pilot.Locality.normal_bracket
#print axioms SpinGap.Pilot.Locality.commute_products
#print axioms SpinGap.Pilot.Locality.commute_stress
#print axioms SpinGap.Pilot.Locality.stress_scalar
#print axioms SpinGap.Pilot.Locality.all_commute
#print axioms SpinGap.Pilot.Locality.stress_stress
#print axioms SpinGap.Pilot.Locality.channel_local
#print axioms SpinGap.Pilot.Locality.act_local
#print axioms SpinGap.Pilot.Locality.locality
#print axioms SpinGap.Pilot.Locality.conditions
#print axioms SpinGap.Pilot.Locality.basic
#print axioms SpinGap.Pilot.Locality.klein_gordon
#print axioms SpinGap.Pilot.Locality.symmetric
#print axioms SpinGap.Pilot.Locality.conserved
#print axioms SpinGap.Pilot.Locality.normalization_iff
#print axioms SpinGap.Pilot.Locality.realization
