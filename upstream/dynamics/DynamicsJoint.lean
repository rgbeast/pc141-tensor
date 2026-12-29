module

public import DynamicsSplit
public import DynamicsActive

@[expose] public section

/-! Full energy-momentum support on arbitrary open sets. All words are
detected by the vacuum and five fixed single-letter heat smears. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

open Wightman.FieldsOn
variable {p : H4} {S : Set H4}

def region (m : ℝ) := {p : H4 | p = 0 ∨
  (0 ≤ p 3 ∧ (Last.square p = m^2 ∨ (2*m)^2 ≤ Last.square p))}

lemma region_closed (m : ℝ) : IsClosed (region m) :=
  isClosed_singleton.union ((isClosed_le continuous_const
    (show Continuous (fun p : H4 => p 3) by fun_prop)).inter
      ((isClosed_eq square_continuous continuous_const).union
        (isClosed_le continuous_const square_continuous)))

lemma in_region (hm : 0 < m) (z : Tuple n) : total m n z ∈ region m := by
  rcases n with _|_|n
  · exact Or.inl (total_nil _ _)
  · refine Or.inr ⟨((mem_future _).mp (total_future hm z)).1,Or.inl ?_⟩
    have he : total m 1 z = point m (z 0) := by simp [total,momentum,List.ofFn_succ]
    rw [he,square_point]
  · refine Or.inr ⟨((mem_future _).mp (total_future hm z)).1,Or.inr ?_⟩
    apply le_trans _ (total_bounds hm z).2
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]) hm.le

def Six (m : ℝ) (S : Set H4) :=
  SpectralZero ((Fock.data m).coefficient [] []) S ∧
  SpectralZero ((Fock.data m).coefficient [(φ,pulse)] [(φ,pulse)]) S ∧
  ∀ i : Ix, SpectralZero ((Fock.data m).coefficient [(T i i,pulse)] [(T i i,pulse)]) S

theorem detects (hm : 0 < m) (hs : IsOpen S) (h : Six m S) : Disjoint S (region m) := by
  rw [Set.disjoint_left]
  rintro p hp (h₀ | ⟨ht,he | he⟩)
  · exact active_vacuum m hs (h₀ ▸ hp) h.1
  · exact active_one hm hs (xyz p) (by rw [one_split ht he]; exact hp) h.2.1
  · obtain ⟨x,hx⟩ := two_split ht he
    obtain ⟨i,hi⟩ := active_two hm hs x (by rwa [hx])
    exact hi (h.2.2 i)

theorem joint (hm : 0 < m) (hs : IsOpen S) :
    (∀ l, SpectralZero ((Fock.data m).coefficient l l) S) ↔ Disjoint S (region m) := by
  refine ⟨fun h => detects hm hs ⟨h _,h _,fun _ => h _⟩,fun h => ?_⟩
  exact avoids (fun _ z hz => Set.disjoint_left.mp h hz (in_region hm z))

theorem six_iff (hm : 0 < m) (hs : IsOpen S) :
    Six m S ↔ ∀ l, SpectralZero ((Fock.data m).coefficient l l) S :=
  ⟨fun h => (joint hm hs).mpr (detects hm hs h),fun h => ⟨h _,h _,fun _ => h _⟩⟩

theorem joint_support (hm : 0 < m) :
    {p : H4 | ∀ U, IsOpen U → p ∈ U → ∃ l, ¬SpectralZero ((Fock.data m).coefficient l l) U}
      = region m := by
  ext p
  constructor
  · intro h
    by_contra hn
    obtain ⟨l,hl⟩ := h _ (region_closed m).isOpen_compl hn
    exact hl ((joint hm (region_closed m).isOpen_compl).mpr disjoint_compl_left l)
  intro hp U hu h
  exact not_forall.mp (fun hz => Set.disjoint_left.mp ((joint hm hu).mp hz) h hp)

end SpinGap.Pilot.Dynamics
