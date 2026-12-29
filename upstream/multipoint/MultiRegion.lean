module

public import MultiClassical

@[expose] public section

/-! The support region for the two separated words, with independent vacuum projections. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {s R : ℝ}
variable {Y : Type} {P : Y → Config r}

abbrev Copies (Y : Type) := (Y × Bool) × (Y × Bool)
abbrev doubles [MeasurableSpace Y] (μ : Measure Y) := (WithVacuum μ).prod (WithVacuum μ)
def pairs (P : Y → Config r) (s : ℝ) (p : Copies Y) :=
  pair s (choices P p.1) (choices P p.2)

def locus (P : Y → Config r) := {q : Four | ∃ y, ∃ z ∈ P y, z.2 = q}
lemma off_locus (q : Four) (hq : q ∉ locus P) (y : Y) : q ∈ Off (P y) :=
  fun z hz he => hq ⟨y,z,hz,he⟩

lemma Moving.pairs [TopologicalSpace Y] (h : Moving P) (s : ℝ) :
    Moving (Multi.pairs P s) :=
  (h.choices.comp continuous_fst).pair (h.choices.comp continuous_snd) s

lemma simple_pairs (hp : ∀ y, Upper (P y)) (hs : 0 ≤ s) (p : Copies Y) :
    Simple (pairs P s p) := by
  have hd (t : Y × Bool) : Upper (delay s (choices P t)) :=
    (Upper.slot (hp t.1) t.2).translate (v := (s/2,0)) (div_nonneg hs (by norm_num))
  exact (hd p.1).separate (hd p.2)

lemma Enclosed.slot (h : Enclosed R F) (b : Bool) : Enclosed R (Multi.slot b F) := by
  cases b
  · exact h
  · simp [Multi.slot,Enclosed]

lemma word_enclosed (φ : Smear n) (u : Fin n → Args r) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, Enclosed R (gapWord φ u y) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (events_cont φ).continuousOn
  refine ⟨max 0 C + 1,by positivity,fun y z hz => ?_⟩
  obtain ⟨i,rfl⟩ := mem_pack.mp hz
  have h := (norm_le_pi_norm (events φ y) i).trans (hC y (mem_univ _))
  exact lt_of_le_of_lt (h.trans (le_max_right 0 C)) (lt_add_one _)

lemma Enclosed.delay (h : Enclosed R F) (hs : 0 ≤ s) :
    Enclosed (R+s/2) (Multi.delay s F) := by
  have he : ‖((s/2,0) : Four)‖ = s/2 := by
    have hh : 0 ≤ s/2 := by positivity
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hh,norm_zero,max_eq_left hh]
  intro z hz
  obtain ⟨e,he',rfl⟩ := mem_change.mp hz
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (h _ he') he.le)

lemma Enclosed.theta (h : Enclosed R F) : Enclosed R (Multi.theta F) := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change ‖Corr.rt e.2‖ < R
  simpa only [Corr.rt,Prod.norm_def,norm_neg] using! h e he

lemma enclosed_pairs (hr : ∀ y, Enclosed R (P y)) (hs : 0 ≤ s) (p : Copies Y) :
    Enclosed (R+s/2) (pairs P s p) := by
  intro z hz
  rcases Multiset.mem_add.mp hz with h | h
  · exact (((hr p.1.1).slot p.1.2).delay hs).theta z h
  · exact ((hr p.2.1).slot p.2.2).delay hs z h

lemma delay_time (h : Upper F) {z : Args r × Four} (hz : z ∈ delay s F) :
    s/2 < z.2.1 := by
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  exact lt_add_of_pos_left _ (h.2 _ he)

lemma apart_pairs (hp : ∀ y, Upper (P y)) {q : Four} (hq : q ∈ locus (pairs P s)) :
    s/2 < q.1 ∨ q.1 < -(s/2) := by
  obtain ⟨p,z,hz,rfl⟩ := hq
  rcases Multiset.mem_add.mp hz with h | h
  · obtain ⟨e,he,rfl⟩ := mem_change.mp h
    exact Or.inr (neg_lt_neg (delay_time (Upper.slot (hp p.1.1) p.1.2) he))
  · exact Or.inl (delay_time (Upper.slot (hp p.2.1) p.2.2) h)

def region (hp : ∀ y, Upper (P y)) (hr : ∀ y, Enclosed R (P y)) (hs : 2 ≤ s) :
    Flux.Region where
  F := locus (pairs P s)
  L := R + s/2 + 1
  size := by
    rintro q ⟨p,z,hz,rfl⟩
    exact ((enclosed_pairs hr (by linarith : 0 ≤ s) p z hz).trans (lt_add_one _)).le
  apart := by
    intro q hq
    rcases apart_pairs hp hq with h|h
    · left
      linarith
    · right
      linarith

lemma Moving.closed_locus [TopologicalSpace Y] [CompactSpace Y] (h : Moving P) :
    IsClosed (locus P) := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun q hq => ?_))
  let S := {p : Four × Y | p.1 ∈ Off (P p.2)}
  have ht : ({q} : Set Four) ×ˢ (univ : Set Y) ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    obtain rfl : x = q := hx
    exact mem_interior_iff_mem_nhds.mpr (h.off (off_locus _ hq y))
  obtain ⟨u,v,hu,_,hx,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior ht
  refine mem_of_superset (hu.mem_nhds (hx (mem_singleton _))) ?_
  rintro z hz ⟨y,e,ha,hb⟩
  exact (he.trans interior_subset) (a := (z,y)) ⟨hz,hv (mem_univ _)⟩ e ha hb

lemma compact_region [TopologicalSpace Y] [CompactSpace Y] (h : Moving P)
    (hp : ∀ y, Upper (P y)) (hr : ∀ y, Enclosed R (P y)) (hs : 2 ≤ s) :
    IsCompact (region hp hr hs).F := by
  let S := region hp hr hs
  exact (isCompact_closedBall (0 : Four) S.L).of_isClosed_subset (h.pairs s).closed_locus
    (fun q hq => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact S.size q hq))

end SpinGap.Pilot.Multi
