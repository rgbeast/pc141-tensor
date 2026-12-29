module

public import WardOneTest

@[expose] public section

open scoped ContDiff

/-! The local translation generators form a linear subspace even when
the given time and spatial tests vary with the field component. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary Multi
open Fields (Args)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {M : Multiplet F.system rank} {i : Fin n} {u : Fin n → Args rank} {q : Points n}
    {a : Four} {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

open Corr (SpaceTest)
variable {α : ℝ → ℝ} {B D : L} {ρ s : ℝ} {c : Space3 → ℝ}

lemma CompactStress.ImplementsNear.move
    (hα : ContDiff ℝ ∞ α) (hαk : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : Plateau b ρ)
    (hc : ContDiff ℝ ∞ c) (hl : HasCompactSupport c) (hq : Plateau c ρ)
    (hs : s < ρ) (ha : tsupport α ⊆ Ioo (-s) s)
    (h : A.ImplementsNear B (stressTest α c hα hαk hc hl)) :
    A.ImplementsNear B (stressTest α b hα hαk hb hk) := by
  obtain ⟨U,hU,hv⟩ := h
  refine ⟨U ∩ NearZero ((ρ-s)/3),inter_mem hU (near_mem (by linarith)),?_⟩
  intro ψ hψ hr hu v
  exact (A.space_independent B hα hαk ha hb hk hp hc hl hq hψ
    (fun _ hx => (hu hx).2)).replace (hv ψ hψ hr (fun _ hx => (hu hx).1) v)

lemma CompactStress.Charged.commutator (h : A.Charged B) : A.Commutator B := by
  obtain ⟨c,hc,hl,ho,R,hR,ht⟩ := h
  obtain ⟨σ,hσ,hq⟩ := flat_plateau ho
  intro ρ hρ b hb hk hp
  let a := min ρ σ
  have ha : 0 < a := lt_min hρ hσ
  let s := min R (a/2)
  have hs : 0 < s := lt_min hR (half_pos ha)
  have hsa : s < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  refine ⟨s,hs,?_⟩
  intro α hα hαk hu hm
  have h₁ : tsupport α ⊆ Ioo (-R) R :=
    hu.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hp' : Plateau b a := fun x hx => hp x (hx.trans (min_le_left _ _))
  have hq' : Plateau c a := fun x hx => hq x (hx.trans (min_le_right _ _))
  obtain ⟨U,hU,he⟩ := (ht.original_test hα hαk h₁ hm).move hα hαk hb hk hp' hc hl hq' hsa hu
  exact ⟨U,hU,fun ψ hψ hr hv _ => he ψ hψ hr hv⟩

theorem CompactStress.one_test_iff (A : F.CompactStress) (B : L) :
    A.OneTest B ↔ A.Commutator B :=
  ⟨fun h => h.charged.commutator,fun h => h.charged.one_test⟩

lemma CompactStress.LocalTime.shrink (h : A.LocalTime B b hb hk R) (hs : s ≤ R) :
    A.LocalTime B b hb hk s := by
  intro α hα hαk hu hm
  exact h α hα hαk (hu.trans (Ioo_subset_Ioo (neg_le_neg hs) hs)) hm

lemma CompactStress.LocalTime.add (h : A.LocalTime B b hb hk R) (g : A.LocalTime D b hb hk R) :
    A.LocalTime (B+D) b hb hk R := by
  intro α hα hαk hu hm
  obtain ⟨U,hU,he⟩ := h α hα hαk hu hm
  obtain ⟨V,hV,hf⟩ := g α hα hαk hu hm
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro ψ hψ hr hv v
  have h₁ := he ψ hψ hr (fun _ hx => (hv hx).1) v
  have h₂ := hf ψ hψ hr (fun _ hx => (hv hx).2) v
  simp only [map_add,LinearMap.add_apply]
  rw [add_sub_add_comm,smul_add,h₁,h₂]

lemma CompactStress.Charged.add (h : A.Charged B) (g : A.Charged D) : A.Charged (B+D) := by
  obtain ⟨b,hb,hk,hp⟩ := exists_plateau zero_lt_one
  obtain ⟨a,ha,_,hu⟩ := h.commutator.local_time zero_lt_one hb hk hp
  obtain ⟨c,hc,_,hv⟩ := g.commutator.local_time zero_lt_one hb hk hp
  exact ⟨b,hb,hk,hp.flat zero_lt_one,min a c,lt_min ha hc,
    (hu.shrink (min_le_left _ _)).add (hv.shrink (min_le_right _ _))⟩

lemma CompactStress.charged_zero (A : F.CompactStress) : A.Charged 0 := by
  obtain ⟨b,hb,hk,hp⟩ := exists_plateau zero_lt_one
  refine ⟨b,hb,hk,hp.flat zero_lt_one,1,zero_lt_one,?_⟩
  intro α hα hαk _ _
  refine ⟨Set.univ,univ_mem,?_⟩
  intro ψ _ _ _ v
  simp

def CompactStress.chargedSpace (A : F.CompactStress) : Submodule ℂ L where
  carrier := {B | A.Charged B}
  zero_mem' := A.charged_zero
  add_mem' := fun h g => CompactStress.Charged.add h g
  smul_mem' := fun z _ h => CompactStress.Charged.scale h z

theorem CompactStress.all_charged (C : F.Components r)
    (h : ∀ i, A.OneTest (C.C i)) (B : L) : A.Charged B := by
  have ht : Submodule.span ℂ (range C.C) ≤ A.chargedSpace := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (h i).charged
  rw [C.span] at ht
  exact ht (Submodule.mem_top : B ∈ (⊤ : Submodule ℂ L))

end SpinGap.Pilot.Wightman.FieldsOn
