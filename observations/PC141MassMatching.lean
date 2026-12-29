module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.Abel

/-!
# Exact matching of finitely many additive analytic readings

An extension of Denis Titov's mass-matching argument in Physics Commons
issue 6396, Part 3. The observations may have arbitrary linear dependencies.
This independent lemma says nothing about which readings a particular field
theory realizes. See paper/obstructions.tex for the separate free-field argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology

namespace PC141.Observations.MassMatching

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℝ → E} {J : Set ℝ}

def direction (v : ℝ → E) : Submodule ℝ E :=
  Submodule.span ℝ ((fun x => v x - v 0) '' Ici (0:ℝ))

def coordinates (v : ℝ → E) (x : ℝ) : direction v :=
  (direction v).orthogonalProjectionOnto (v x - v 0)

lemma from_coordinates {x : ℝ} (hx : 0 ≤ x) :
    (coordinates v x : E) = v x - v 0 := by
  have hy : v x - v 0 ∈ direction v := Submodule.subset_span ⟨x,hx,rfl⟩
  exact congrArg Subtype.val ((direction v).orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨v x - v 0,hy⟩ : direction v))

lemma analytic_coordinates (ha : AnalyticOnNhd ℝ v (Ioi 0)) :
    AnalyticOnNhd ℝ (coordinates v) (Ioi 0) := by
  exact fun x hx => ((direction v).orthogonalProjectionOnto.analyticAt _).comp
    ((ha x hx).sub analyticAt_const)

lemma continuous_coordinates (hc : ContinuousAt v 0) :
    ContinuousAt (coordinates v) 0 :=
  (direction v).orthogonalProjectionOnto.continuous.continuousAt.comp
    (hc.sub continuousAt_const)

/-- Any open positive mass interval already detects the entire affine span.
Taking the orthogonal component avoids assumptions of coordinate independence. -/
lemma span_derivatives (ha : AnalyticOnNhd ℝ v (Ioi 0)) (hc : ContinuousAt v 0)
    (ho : IsOpen J) (hn : J.Nonempty) (hi : IsPreconnected J) (hj : J ⊆ Ioi 0) :
    Submodule.span ℝ (deriv (coordinates v) '' J) = ⊤ := by
  let K := Submodule.span ℝ (deriv (coordinates v) '' J)
  let P : direction v →L[ℝ] direction v :=
    ContinuousLinearMap.id ℝ _ - K.subtypeL.comp K.orthogonalProjectionOnto
  let F : ℝ → direction v := P ∘ coordinates v
  have hF : AnalyticOnNhd ℝ F (Ioi 0) := fun x hx =>
    (P.analyticAt _).comp (analytic_coordinates ha x hx)
  have hder : J.EqOn (deriv F) 0 := by
    intro x hx
    have hd := (analytic_coordinates ha x (hj hx)).hasStrictDerivAt.hasDerivAt
    have he := (P.hasFDerivAt.comp_hasDerivAt x hd).deriv
    have hm : deriv (coordinates v) x ∈ K := Submodule.subset_span ⟨x,hx,rfl⟩
    have hp := K.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨deriv (coordinates v) x,hm⟩ : K)
    change deriv (P ∘ coordinates v) x = 0
    rw [he]
    exact sub_eq_zero.mpr (congrArg Subtype.val hp).symm
  obtain ⟨a,haJ⟩ := hn
  have he : F =ᶠ[𝓝 a] (fun _ => F a) := by
    filter_upwards [ho.mem_nhds haJ] with x hx
    exact ho.is_const_of_deriv_eq_zero hi
      (fun y hy => (hF y (hj hy)).differentiableAt.differentiableWithinAt) hder hx haJ
  have hall := hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioi (hj haJ) he
  have hz : F 0 = F a := by
    have hfc : ContinuousAt F 0 := P.continuous.continuousAt.comp (continuous_coordinates hc)
    exact tendsto_nhds_unique (hfc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        (fun _ hx => (hall hx).symm)))
  have hzero : F 0 = 0 := by simp [F,coordinates]
  have allK {x : ℝ} (hx : 0 ≤ x) : coordinates v x ∈ K := by
    have hz' : F x = 0 := by
      rcases hx.eq_or_lt with h|h
      · exact h ▸ hzero
      · exact (hall h).trans (hz.symm.trans hzero)
    have hp : coordinates v x = K.subtypeL (K.orthogonalProjectionOnto (coordinates v x)) :=
      sub_eq_zero.mp hz'
    rw [hp]
    exact Subtype.property _
  have hsub : direction v ≤ K.map (direction v).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨coordinates v x,allK hx,from_coordinates hx⟩
  apply top_unique
  intro u _
  obtain ⟨w,hw,hwu⟩ := hsub u.property
  exact (show w = u from Subtype.ext hwu) ▸ hw

/-- A family of pairwise distinct inputs in a chosen heavy interval. -/
def Allowed {ι : Type} (J : Set ℝ) (a : ι → ℝ) : Prop :=
  (∀ i, a i ∈ J) ∧ Function.Injective a

lemma allowed_near {ι : Type} [Fintype ι] (ho : IsOpen J)
    {a : ι → ℝ} (ha : Allowed J a) :
    ∀ᶠ b in 𝓝 a, Allowed J b := by
  apply Filter.Eventually.and
  · exact eventually_all.mpr fun i => (continuous_apply i).continuousAt
      (ho.mem_nhds (ha.1 i))
  · change ∀ᶠ b in 𝓝 a, ∀ ⦃i j : ι⦄, b i = b j → i = j
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hne : ∀ᶠ b in 𝓝 a, b i ≠ b j :=
        (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl.mem_nhds
          (show a ∈ {b : ι → ℝ | b i = b j}ᶜ from fun he => hij (ha.2 he))
      exact hne.mono fun _ hn he => (hn he).elim

/-- For independent derivative vectors, the image of the sum of the
readings contains an open neighborhood in the reduced observation space. -/
lemma open_sum (ha : AnalyticOnNhd ℝ v (Ioi 0)) (ho : IsOpen J) (hj : J ⊆ Ioi 0)
    (hspan : Submodule.span ℝ (deriv v '' J) = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ), Allowed J a ∧
      ∀ᶠ z in 𝓝 (∑ i, v (a i)), ∃ b : ι → ℝ, Allowed J b ∧ (∑ i, v (b i)) = z := by
  classical
  obtain ⟨s,hs,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (deriv v '' J)
  have hex (i : s) : ∃ x ∈ J, deriv v x = i.val := hs i.property
  choose a hJ hd using hex
  have hai : Allowed J a := ⟨hJ,fun i j hij =>
    Subtype.ext (by rw [← hd i,← hd j,hij])⟩
  refine ⟨s,inferInstance,a,hai,?_⟩
  let F (b : s → ℝ) := ∑ i, v (b i)
  let D (i : s) : (s → ℝ) →L[ℝ] E :=
    (fderiv ℝ v (a i)).comp (ContinuousLinearMap.proj i)
  have hD : HasStrictFDerivAt F (∑ i, D i) a := by
    exact HasStrictFDerivAt.fun_sum (A := fun i (b : s → ℝ) => v (b i))
      (fun i _ => (ha _ (hj (hJ i))).hasStrictFDerivAt.comp a
        (hasStrictFDerivAt_apply i a))
  have hr : (∑ i, D i).range = ⊤ := by
    apply top_unique
    rw [← hspan,← he]
    apply Submodule.span_le.mpr
    intro y hy
    let i : s := ⟨y,hy⟩
    refine ⟨Pi.single i 1,?_⟩
    change (∑ j, D j) (Pi.single i 1) = y
    rw [sum_apply,Fintype.sum_eq_single i]
    · change (fderiv ℝ v (a i)) ((Pi.single i (1 : ℝ) : s → ℝ) i) = i.val
      rw [Pi.single_eq_same]
      exact hd i
    · intro j hj
      change (fderiv ℝ v (a j)) ((Pi.single i (1 : ℝ) : s → ℝ) j) = 0
      rw [Pi.single_eq_of_ne hj,map_zero]
  have hopen : F '' {b | Allowed J b} ∈ 𝓝 (F a) := by
    rw [← hD.map_nhds_eq_of_surj hr]
    exact image_mem_map (allowed_near ho hai)
  exact hopen

/-- Repeated heavy masses can compensate an arbitrarily large finite
change, using a sufficiently small equal share in each copy. -/
lemma with_repetitions (ha : AnalyticOnNhd ℝ v (Ioi 0)) (ho : IsOpen J) (hj : J ⊆ Ioi 0)
    (hs : Submodule.span ℝ (deriv v '' J) = ⊤) (h : E) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℝ),
      (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ J) ∧
        (∑ i, v (b i)) = (∑ i, v (a i)) + h := by
  obtain ⟨ι,fi,a,haJ,hu⟩ := open_sum ha ho hj hs
  let z := ∑ i, v (a i)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • h) atTop (𝓝 (0:E)) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).smul
        (tendsto_const_nhds (x := h)))
  have hp : Tendsto (fun n : ℕ => z + (n : ℝ)⁻¹ • h) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (a := z) ht
  obtain ⟨n,hn,b,hb,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (hp.eventually hu)).exists
  refine ⟨Fin n × ι, inferInstance, a ∘ Prod.snd, b ∘ Prod.snd,
    fun i => haJ.1 i.2, fun i => hb.1 i.2,?_⟩
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Fintype.sum_prod_type,Function.comp_apply,he,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_inv_smul₀ hn0]
  rfl

/-- Arbitrarily small perturbations make a finite list of masses simple.
The same parameter may be used for several such lists. -/
def vary {ι : Type} [Fintype ι] (a : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  a i + t * ((Fintype.equivFin ι i).val : ℝ)

variable {ι : Type} [Fintype ι]

lemma vary_limit (a : ι → ℝ) (i : ι) :
    Tendsto (fun t => vary a t i) (𝓝[>] 0) (𝓝 (a i)) := by
  have hc : Continuous (fun t => vary a t i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  simpa only [vary,zero_mul,add_zero] using hc.continuousWithinAt
    (x := (0:ℝ)) (s := Ioi 0) |>.tendsto

lemma vary_allowed (ho : IsOpen J) {a : ι → ℝ} (ha : ∀ i, a i ∈ J) :
    ∀ᶠ t in 𝓝[>] 0, Allowed J (vary a t) := by
  apply Filter.Eventually.and
  · exact eventually_all.mpr fun i => (vary_limit a i).eventually (ho.eventually_mem (ha i))
  · change ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ⦃i j : ι⦄, vary a t i = vary a t j → i = j
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : a i = a j
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro hij
      unfold vary at hij
      rw [he] at hij
      have hcast := mul_left_cancel₀ (show t ≠ (0:ℝ) from (mem_Ioi.mp ht).ne')
        (add_left_cancel hij)
      exact (Fintype.equivFin ι).injective
        (Fin.ext (Nat.cast_injective (R := ℝ) hcast))
    · have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), vary a t i - vary a t j ≠ 0 :=
        ((vary_limit a i).sub (vary_limit a j)).eventually
          (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem (sub_ne_zero.mpr he))
      exact hne.mono fun _ hn h => (hn (sub_eq_zero.mpr h)).elim

omit [FiniteDimensional ℝ E] in
lemma vary_sum (ha : AnalyticOnNhd ℝ v (Ioi 0)) (hj : J ⊆ Ioi 0)
    {a : ι → ℝ} (h : ∀ i, a i ∈ J) :
    Tendsto (fun t => ∑ i, v (vary a t i)) (𝓝[>] 0) (𝓝 (∑ i, v (a i))) := by
  exact tendsto_finsetSum Finset.univ fun i _ =>
    (ha _ (hj (h i))).continuousAt.tendsto.comp (vary_limit a i)

omit [Fintype ι] in
lemma combine {κ : Type} {a : ι → ℝ} {b : κ → ℝ} {K I : Set ℝ}
    (ha : Allowed J a) (hb : Allowed K b) (hj : J ⊆ I) (hk : K ⊆ I) (hd : Disjoint J K) :
    Allowed I (Sum.elim a b) := by
  constructor
  · rintro (i|j)
    · exact hj (ha.1 i)
    · exact hk (hb.1 j)
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (ha.2 he)
    · exact (Set.disjoint_iff_forall_ne.mp hd (ha.1 i) (hb.1 j) he).elim
    · exact (Set.disjoint_iff_forall_ne.mp hd (ha.1 j) (hb.1 i) he.symm).elim
    · exact congrArg Sum.inr (hb.2 he)

/-- The two lists may both be simple. Use a separate open interval of
masses to correct the small error introduced by splitting repeated entries. -/
lemma simple_lists (ha : AnalyticOnNhd ℝ v (Ioi 0)) {K I : Set ℝ}
    (hj : J ⊆ I) (hk : K ⊆ I) (hd : Disjoint J K) (hi : I ⊆ Ioi 0)
    (ho : IsOpen J) (ho' : IsOpen K)
    (hs : Submodule.span ℝ (deriv v '' J) = ⊤)
    (hs' : Submodule.span ℝ (deriv v '' K) = ⊤) (h : E) :
    ∃ (α : Type) (_ : Fintype α) (a b : α → ℝ), Allowed I a ∧ Allowed I b ∧
      (∑ i, v (b i)) = (∑ i, v (a i)) + h := by
  obtain ⟨ι,fi,a,b,haJ,hbJ,he⟩ := with_repetitions ha ho (hj.trans hi) hs h
  obtain ⟨κ,fk,c,hcK,hopen⟩ := open_sum ha ho' (hk.trans hi) hs'
  let S := ∑ i, v (c i)
  have hp : Tendsto (fun t => S + ((∑ i, v (vary a t i)) + h - (∑ i, v (vary b t i))))
      (𝓝[>] (0:ℝ)) (𝓝 S) := by
    simpa only [he,sub_self,add_zero] using
      (((vary_sum ha (hj.trans hi) haJ).add_const h).sub
        (vary_sum ha (hj.trans hi) hbJ)).const_add S
  obtain ⟨t,hx,hy,d,hdK,hz⟩ := ((vary_allowed ho haJ).and
    ((vary_allowed ho hbJ).and (hp.eventually hopen))).exists
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim (vary a t) c, Sum.elim (vary b t) d,
    combine hx hcK hj hk hd, combine hy hdK hj hk hd, ?_⟩
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hz]
  unfold S
  abel

/-- Same cardinality and the desired affine difference. The light masses
are accounted for separately from the finite sets of heavy masses. -/
theorem heavy_lists (ha : AnalyticOnNhd ℝ v (Ioi 0)) (hc : ContinuousAt v 0)
    {l u μ ν : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    ∃ A B : Finset ℝ, (↑A : Set ℝ) ⊆ Ioo l u ∧ (↑B : Set ℝ) ⊆ Ioo l u ∧
      A.card = B.card ∧ v μ + ∑ m ∈ A, v m = v ν + ∑ m ∈ B, v m := by
  classical
  obtain ⟨p,hp,hp'⟩ := exists_between hlu
  have hi : Ioo l u ⊆ Ioi 0 := fun _ h => lt_of_le_of_lt hl h.1
  have hj : Ioo l p ⊆ Ioo l u := fun _ h => ⟨h.1,h.2.trans hp'⟩
  have hk : Ioo p u ⊆ Ioo l u := fun _ h => ⟨hp.trans h.1,h.2⟩
  have hd : Disjoint (Ioo l p) (Ioo p u) :=
    Set.disjoint_left.mpr fun _ h g => (lt_asymm h.2 g.1)
  obtain ⟨α,f,a,b,hA,hB,he⟩ := simple_lists (analytic_coordinates ha)
    hj hk hd hi isOpen_Ioo isOpen_Ioo
    (span_derivatives ha hc isOpen_Ioo (nonempty_Ioo.mpr hp) isPreconnected_Ioo (hj.trans hi))
    (span_derivatives ha hc isOpen_Ioo (nonempty_Ioo.mpr hp') isPreconnected_Ioo (hk.trans hi))
    (coordinates v μ - coordinates v ν)
  refine ⟨Finset.univ.image a,Finset.univ.image b,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hA.1 i
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hB.1 i
  · rw [Finset.card_image_of_injective _ hA.2,Finset.card_image_of_injective _ hB.2]
  · rw [Finset.sum_image hA.2.injOn,Finset.sum_image hB.2.injOn]
    have eqn := congrArg (direction v).subtype he
    have ea (i : α) : (direction v).subtype (coordinates v (a i)) = v (a i) - v 0 :=
      from_coordinates (hi (hA.1 i)).le
    have eb (i : α) : (direction v).subtype (coordinates v (b i)) = v (b i) - v 0 :=
      from_coordinates (hi (hB.1 i)).le
    have em : (direction v).subtype (coordinates v μ) = v μ - v 0 := from_coordinates hμ
    have en : (direction v).subtype (coordinates v ν) = v ν - v 0 := from_coordinates hν
    simp only [map_sum,map_add,map_sub,ea,eb,em,en,Finset.sum_sub_distrib] at eqn
    rw [sub_eq_iff_eq_add.mp eqn]
    abel

/-- One specified lowest mass, no degeneracies, and all remaining masses
strictly inside the chosen upper interval. -/
def Profile (μ l u : ℝ) (N : ℕ) (A : Finset ℝ) : Prop :=
  A.card = N ∧ IsLeast (↑A : Set ℝ) μ ∧ ∀ x ∈ A, x ≠ μ → x ∈ Ioo l u

lemma profile_insert {μ l u : ℝ} {A : Finset ℝ} (hμ : μ ≤ l)
    (ha : (↑A : Set ℝ) ⊆ Ioo l u) :
    μ ∉ A ∧ Profile μ l u (A.card + 1) (insert μ A) := by
  have hne : μ ∉ A := fun hm => (ha hm).1.not_ge hμ
  refine ⟨hne, Finset.card_insert_of_notMem hne,
    ⟨Finset.mem_insert_self _ _,?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact le_rfl
    · exact hμ.trans (ha h).1.le
  · intro x hx h
    exact ha ((Finset.mem_insert.mp hx).resolve_left h)

lemma profile_pad {μ l u : ℝ} {A C : Finset ℝ} {N : ℕ} (hμ : μ ≤ l)
    (ha : Profile μ l u N A) (hc : (↑C : Set ℝ) ⊆ Ioo l u) (hd : Disjoint A C) :
    Profile μ l u (N + C.card) (A ∪ C) := by
  refine ⟨by rw [Finset.card_union_of_disjoint hd,ha.1],
    ⟨Finset.mem_union.mpr (.inl ha.2.1.1),?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ha.2.1.2 h
    · exact hμ.trans (hc h).1.le
  · intro x hx h
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ha.2.2 x hx h
    · exact hc hx

/-- For every sufficiently large common number of species, two simple
mass lists with the prescribed lower edges have exactly equal totals.
No rank condition on the finite vector of analytic readings is required. -/
theorem matching (ha : AnalyticOnNhd ℝ v (Ioi 0)) (hc : ContinuousAt v 0)
    {l u μ ν : ℝ} (hμ : 0 ≤ μ) (hμl : μ ≤ l) (hν : 0 ≤ ν) (hνl : ν ≤ l) (hlu : l < u) :
    ∀ᶠ N : ℕ in atTop, ∃ A B : Finset ℝ, Profile μ l u N A ∧ Profile ν l u N B ∧
      ∑ m ∈ A, v m = ∑ m ∈ B, v m := by
  classical
  obtain ⟨A,B,hA,hB,hs,he⟩ := heavy_lists ha hc (hμ.trans hμl) hlu hμ hν
  obtain ⟨hne,ha'⟩ := profile_insert hμl hA
  obtain ⟨hne',hb'⟩ := profile_insert hνl hB
  rw [← hs] at hb'
  filter_upwards [eventually_ge_atTop (A.card + 1)] with N hN
  obtain ⟨C,hC,hc'⟩ := ((Ioo_infinite hlu).sdiff
    (Finset.finite_toSet (insert μ A ∪ insert ν B))).exists_subset_card_eq (N - (A.card + 1))
  have hsC : (↑C : Set ℝ) ⊆ Ioo l u := fun _ hx => (hC hx).1
  have hd : Disjoint (insert μ A) C :=
    Finset.disjoint_left.mpr fun _ hx hy => (hC hy).2 (Finset.mem_union.mpr (.inl hx))
  have hd' : Disjoint (insert ν B) C :=
    Finset.disjoint_left.mpr fun _ hx hy => (hC hy).2 (Finset.mem_union.mpr (.inr hx))
  have he' : A.card + 1 + C.card = N := by rw [hc',Nat.add_sub_of_le hN]
  exact ⟨insert μ A ∪ C,insert ν B ∪ C,he' ▸ profile_pad hμl ha' hsC hd,
    he' ▸ profile_pad hνl hb' hsC hd', by
      rw [Finset.sum_union hd,Finset.sum_union hd',Finset.sum_insert hne,
        Finset.sum_insert hne',he]⟩

end PC141.Observations.MassMatching
