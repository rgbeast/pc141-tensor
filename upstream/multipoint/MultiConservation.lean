module

public import MultiRim

@[expose] public section

/-! Conservation and symmetry in an open spatial half-space, with all signs calculated. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

lemma symbol_divergence (D : Direction) (z : ℂ) (p : Polarization.Momentum)
    (T : Polarization.Tensor) (ht : Polarization.Physical p T) (j : Ix) :
    (∑ i, jetSymbol D z p T i j i) = 0 := by
  have h : (∑ i, jetSymbol D z p T i j i) =
      -(z * gamma D j) * Polarization.trans p T (exchange D j) := by
    unfold Polarization.trans
    rw [← Equiv.sum_comp (exchange D)
      (fun i => ((Polarization.sign i : ℂ) * ↑(p i)) * T i (exchange D j)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [jetSymbol,ht.symmetry (exchange D j) (exchange D i)]
    have he := gamma_sq D i
    linear_combination z * gamma D j * (p (exchange D i) : ℂ) * T (exchange D i) (exchange D j) * he
  rw [h,ht.conservation,mul_zero]

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.StressTensor
open TensorWightman.QFT.Wightman.System (vec)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    (A : StressTensor W)

open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

lemma rotated_divergence (D : Direction) (q : Four) (j : Ix) :
    (∑ i, A.rotatedJet D q i j i) = 0 := by
  let F := Null.F d.spectral
  have h : ∀ᵐ x ∂F.measure, ∀ i, F.ψ (A.rotatedJet D q i j i) x =
      jetSymbol D (phasePacket q (F.momentum x)) (KL.lower (F.momentum x))
        (Null.A A.operators x) i j i :=
    ae_all_iff.mpr (fun i => A.jet_diagonal D q i j i)
  have hP : ∀ᵐ x ∂F.measure, Polarization.Physical (KL.lower (F.momentum x))
      (Null.A A.operators x) := A.input.R.physical
  apply F.inject
  filter_upwards [Source.psi_sum F Finset.univ (fun i => A.rotatedJet D q i j i),
    F.psi_zero,h,hP] with x ht hz he hp
  rw [ht,hz]
  simp only [he]
  exact symbol_divergence D _ _ _ hp j

theorem rotated_symmetric (D : Direction) (q : Four) (i j : Ix) :
    A.state (Corr.toTime (normal D) (stressArg i j)) q =
    A.state (Corr.toTime (normal D) (stressArg j i)) q := by
  rw [state,state,A.quarter_label,A.quarter_label,W.one,W.one,vec,vec]
  simp only [_root_.map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower]
  rw [A.symmetry,mul_comm]

end SpinGap.Pilot.Wightman.StressTensor

namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)

def component (F : Config r) (i j : Ix) (q : Four) :=
  M.evaluate (F + single (J.put (stressArg i j)) q)

variable {F : Config r} {q : Four} {R : ℝ}

lemma component_far (hw : W.Fixed) (h : Simple F) (hr : Inside R F)
    (D : Direction) (hq : R < Pairing.dot (normal D).e q.2) (i j : Ix) :
    J.component F i j q =
      ⟪M.axisState (normal D) (rho (normal D) (Multi.translate (offset D R) F)),
        A.state (Corr.toTime (normal D) (stressArg i j))
          (Corr.quarter (normal D) (q + offset D R))⟫_ℂ := by
  rw [component,M.one_beyond hw D h hr _ hq,J.rotate hw _ _ (face_strict D hq)]

lemma symmetric_far (hw : W.Fixed) (h : Simple F) (hr : Inside R F)
    (D : Direction) (hq : R < Pairing.dot (normal D).e q.2) (i j : Ix) :
    J.component F i j q = J.component F j i q := by
  rw [J.component_far hw h hr D hq,J.component_far hw h hr D hq,A.rotated_symmetric]

lemma conservation_far (hw : W.Fixed) (h : Simple F) (hr : Inside R F)
    (D : Direction) (hq : R < Pairing.dot (normal D).e q.2) (j : Ix) :
    (∑ i, Flux.dg i (J.component F j i) q) = 0 := by
  let B := Corr.quarter (normal D)
  let b := offset D R
  let w := M.axisState (normal D) (rho (normal D) (Multi.translate b F))
  have hd (i : Ix) : Flux.dg i (J.component F j i) q =
      ⟪w,A.rotatedJet D (B (q+b)) i j i⟫_ℂ := by
    apply jet_germ (W := W) B b w _ (face_strict D hq)
    filter_upwards [(face_open D R).eventually_mem hq] with x hx
    exact J.component_far hw h hr D hx j i
  simp only [hd,← inner_sum,A.rotated_divergence,inner_zero_right]

end SpinGap.Pilot.Wightman.Multiplet.Contains

namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
variable {Tag : Type} {r : Tag → ℕ} {F : Config r} {q : Four}

def Off (F : Config r) := {q : Four | ∀ z ∈ F, z.2 ≠ q}

lemma Off.simple (hq : q ∈ Off F) (h : Simple F) (u : Args r) :
    Simple (F + single u q) := by
  refine h.add (simple_single _ _) ?_
  intro z hz e he
  obtain rfl := Multiset.mem_singleton.mp he
  exact hq z hz

lemma finite_radius (F : Config r) : ∃ R, Inside R F := by
  classical
  obtain ⟨C,hC⟩ := (F.map (fun z => ‖z.2.2‖)).toFinset.finite_toSet.bddAbove
  exact ⟨C+1,fun z hz => lt_of_le_of_lt
    (hC (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z,hz,rfl⟩))) (lt_add_one C)⟩

/-- A full real line through a point in the complement. A single slope
avoids the finitely many forbidden spacetime events. -/
lemma avoid_line (hq : q ∈ Off F) :
    ∃ v : Four, v.2.1 = 1 ∧ ∀ t : ℝ, q + t • v ∈ Off F := by
  classical
  let slope (z : Args r × Four) := (z.2.1 - q.1) / (z.2.2.1 - q.2.1)
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (F.map slope).toFinset
  let v : Four := (a,1,0,0)
  refine ⟨v,rfl,fun t z hz he => ?_⟩
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,zero_smul,add_zero] at he
    exact hq _ hz he
  apply ha
  refine Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z,hz,?_⟩)
  change (z.2.1 - q.1) / (z.2.2.1 - q.2.1) = a
  rw [he]
  change (q.1 + t*a - q.1) / (q.2.1 + t*1 - q.2.1) = a
  rw [add_sub_cancel_left,mul_one,add_sub_cancel_left,mul_div_cancel_left₀ _ ht]

lemma propagation {f g : Four → ℂ} (hf : AnalyticOnNhd ℝ f (Off F))
    (hg : AnalyticOnNhd ℝ g (Off F)) (hq : q ∈ Off F) (R : ℝ)
    (he : ∀ x : Four, R < x.2.1 → f x = g x) :
    f q = g q := by
  obtain ⟨v,hv,ha⟩ := avoid_line hq
  let L (t : ℝ) := q + t • v
  have hl (t : ℝ) : AnalyticAt ℝ L t :=
    analyticAt_const.add ((ContinuousLinearMap.toSpanSingleton ℝ v).analyticAt t)
  have hf' : AnalyticOnNhd ℝ (f ∘ L) Set.univ :=
    fun t _ => (hf _ (ha t)).comp (f := L) (hl t)
  have hg' : AnalyticOnNhd ℝ (g ∘ L) Set.univ :=
    fun t _ => (hg _ (ha t)).comp (f := L) (hl t)
  have hs : f ∘ L =ᶠ[𝓝 (R-q.2.1+1)] g ∘ L := by
    filter_upwards [lt_mem_nhds (lt_add_one (R-q.2.1))] with t ht
    apply he
    change R < q.2.1 + t*v.2.1
    rw [hv,mul_one]
    linarith
  have e := hf'.eqOn_of_preconnected_of_eventuallyEq hg' isPreconnected_univ
    (mem_univ _) hs (mem_univ 0)
  simpa only [comp_apply,L,zero_smul,add_zero] using! e

end SpinGap.Pilot.Multi
namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)

def packed (u : Fin n → Args r) (i j : Ix) (p : Points n × Four) :=
  J.component (pack u p.1) i j p.2

lemma packed_analytic (hw : W.Fixed) (u : Fin n → Args r) (i j : Ix)
    (x : Points n) (q : Four) (h : Simple (pack u x)) (hq : q ∈ Off (pack u x)) :
    AnalyticAt ℝ (J.packed u i j) (x,q) := by
  let v := J.put (stressArg i j)
  let w := fun _ : Fin 1 => v
  let D := Lists.Cut.atLength n 1
  let B := D.split.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (Points n) Four).prod
      (Pair.singletonCLM.comp (ContinuousLinearMap.snd ℝ (Points n) Four)))
  have he : J.packed u i j = M.schwinger (D.join u w) ∘ B := by
    funext p
    rw [packed,component,single,← pack_one,M.evaluate_add hw]
    rfl
  have hi := Off.simple hq h v
  rw [single,← pack_one,← pack_join D,simple_pack] at hi
  rw [he]
  exact (M.schwinger_analytic hw _ _ hi).comp (f := B) (B.analyticAt _)

lemma component_analytic (hw : W.Fixed) {F : Config r} (h : Simple F) (i j : Ix) :
    AnalyticOnNhd ℝ (J.component F i j) (Off F) := by
  intro q hq
  obtain ⟨n,u,x,rfl⟩ := represent F
  exact (J.packed_analytic hw u i j x q h hq).comp (f := fun z => (x,z))
    (analyticAt_const.prod analyticAt_id)

lemma deriv_analytic (hw : W.Fixed) {F : Config r} (h : Simple F) (i j k : Ix) :
    AnalyticOnNhd ℝ (Flux.dg i (J.component F j k)) (Off F) := by
  intro q hq
  let L := ContinuousLinearMap.apply ℝ ℂ (Flux.axis i)
  exact (L.analyticAt _).comp ((J.component_analytic hw h j k).fderiv q hq)

theorem symmetric (hw : W.Fixed) {F : Config r} (h : Simple F)
    {q : Four} (hq : q ∈ Off F) (i j : Ix) :
    J.component F i j q = J.component F j i q := by
  obtain ⟨R,hR⟩ := finite_radius F
  apply propagation (J.component_analytic hw h i j) (J.component_analytic hw h j i) hq R
  intro x hx
  apply J.symmetric_far hw h hR initial _ i j
  simpa [normal,initial,position,Pairing.dot] using! hx

theorem conserved (hw : W.Fixed) {F : Config r} (h : Simple F)
    {q : Four} (hq : q ∈ Off F) (j : Ix) :
    (∑ i, Flux.dg i (J.component F j i) q) = 0 := by
  let f (x : Four) := ∑ i, Flux.dg i (J.component F j i) x
  have ha : AnalyticOnNhd ℝ f (Off F) := by
    intro x hx
    have he (i : Ix) := J.deriv_analytic hw h i j i x hx
    simp only [f,Fin.sum_univ_four]
    exact (((he 0).add (he 1)).add (he 2)).add (he 3)
  obtain ⟨R,hR⟩ := finite_radius F
  apply propagation ha (g := fun _ => 0) (fun _ _ => analyticAt_const) hq R
  intro x hx
  apply J.conservation_far hw h hR initial _ j
  simpa [normal,initial,position,Pairing.dot] using! hx

end SpinGap.Pilot.Wightman.Multiplet.Contains
