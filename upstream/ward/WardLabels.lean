module

public import WardSuperpose
public import MultiSigned

@[expose] public section

open scoped ContDiff

/-! Only the original Hermitian generating components need a charge
equation. Reflection and the Wick phases require scalar multiples. -/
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

open Fields (Index)
open Multiplet (polarizations)

lemma CompactStress.LocalTime.scale {B : L} (h : A.LocalTime B b hb hk R) (c : ℂ) :
    A.LocalTime (c • B) b hb hk R := by
  intro α hα hαk hu he
  obtain ⟨V,hV,hv⟩ := h α hα hαk hu he
  refine ⟨V,hV,?_⟩
  intro ψ hψ hψr hψv v
  simp only [_root_.map_smul,LinearMap.smul_apply,← smul_sub,smul_comm Complex.I c]
  rw [hv ψ hψ hψr hψv v]

lemma CompactStress.Charged.scale {B : L} (h : A.Charged B) (c : ℂ) :
    A.Charged (c • B) := by
  obtain ⟨b,hb,hk,ho,R,hR,he⟩ := h
  exact ⟨b,hb,hk,ho,R,hR,he.scale c⟩

lemma charged_labels (C : F.Components r) (h : ∀ j, A.Charged (C.C j)) (l : Fin n → Index r)
    (j : Fin n) :
    A.Charged ((C.family.adjoin A.tensor).label (polarizations l j)) ∧
    A.Charged (F.system.adjointLabel ((C.family.adjoin A.tensor).label (polarizations l j))) := by
  have he : (C.family.adjoin A.tensor).label (polarizations l j) =
      TensorWightman.QFT.Wightman.Multiplet.phase (l j) • C.family.C (l j) := C.family.label_basis _
  rw [he,map_smulₛₗ,C.family.hermitian]
  exact ⟨(h _).scale _,(h _).scale _⟩

lemma charged_choices {Y : Type} {P : Y → Config rank}
    (h : ∀ y, ∀ e ∈ P y, A.Charged (M.label e.1) ∧
      A.Charged (F.system.adjointLabel (M.label e.1))) (p : Y × Bool) (s : ℝ) :
    ∀ e ∈ delay s (choices P p), A.Charged (M.label e.1) ∧
      A.Charged (F.system.adjointLabel (M.label e.1)) := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_change.mp he
  apply h p.1 z
  simp only [choices,Multi.slot] at hz
  split_ifs at hz <;> simp_all only [Multiset.notMem_zero]

lemma charged_pairs {Y : Type} {P : Y → Config rank}
    (h : ∀ y, ∀ e ∈ P y, A.Charged (M.label e.1) ∧
      A.Charged (F.system.adjointLabel (M.label e.1))) (s : ℝ) (p : Copies Y) :
    ∀ e ∈ pairs P s p, A.Charged (M.label e.1) := by
  intro e he
  rcases Multiset.mem_add.mp he with hl|hr
  · obtain ⟨z,hz,rfl⟩ := mem_change.mp hl
    change A.Charged (M.label (Fields.T (Fields.adj z.1)))
    rw [← M.adj_label]
    exact (charged_choices h p.1 s z hz).2
  exact (charged_choices h p.2 s e hr).1

theorem signed_derivative (C : F.Components r) (h : ∀ j, A.Charged (C.C j))
    (l : Fin n → Index r) (v : Multiplet.RealTest n)
    {s : ℝ} (hs : 2 < s) {χ : Four → ℝ} (hc : ContDiff ℝ ∞ χ) (hkχ : HasCompactSupport χ)
    (he : Multiplet.separates v.f s χ) :
    HasDerivAt (fun t => (C.family.adjoin A.tensor).smearedAt (polarizations l) v.f t 0)
      (∑ c, ∫ x, v.summand (polarizations l) (C.family.contains A.tensor) χ s c x) s := by
  let w := polarizations l
  apply profile_ward v.μ C (C.family.contains A.tensor) (v.moving w) v.cont (v.upper w)
    (show 0 < s by linarith) _ (v.cut w hs χ hc hkχ he)
  apply charged_pairs
  intro y e hy
  obtain ⟨j,rfl⟩ := mem_pack.mp hy
  exact charged_labels C h l j

/-- Proposition 1b with only one local plateau per original generator.
The normalization is fixed by the real commutator and the two Wick signs. -/
theorem equation_from_charges (C : F.Components r) (h : ∀ j, A.Charged (C.C j)) :
    C.family.EquationOne A.tensor (-1) := by
  intro m l f hf hk ho s hs χ hc hχ he
  let v : Multiplet.RealTest (m+1) := ⟨f,hf,hk,ho⟩
  rw [neg_one_mul]
  exact congrArg Neg.neg (signed_derivative C h l v hs hc hχ he).deriv

end SpinGap.Pilot.Wightman.FieldsOn
