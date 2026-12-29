module

public import TensorWightman.Spectators
public import PC141Boost

@[expose] public section

/-!
# Stress and charge hypotheses on the original components

Every condition is on the supplied scalar distributions. In particular
the lists of spectators contain single component labels. The extension
to arbitrary linear combinations is a theorem.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (component)
open SpinGap.Pilot.Wightman.FieldsOn (ScalarCharge ScalarThreshold LocalVacuumLaw)

namespace PC141.Tensor
open Corr (SpaceTest)
open Fields (Index)
open Wightman (partialLast)

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r}
variable (ht : r t = 2)

/-- Distributional stress equations tested with compact single-slot
smearings and arbitrary products in the other slots. -/
structure Equations (ht : r t = 2) (D : Kernels r) : Prop where
  symmetry : ∀ i j (f : SpaceTest), HasCompactSupport ⇑f → ∀ a b : ComponentList r,
    read D (a ++ (index ht i j,f)::b) = read D (a ++ (index ht j i,f)::b)
  conservation : ∀ j (f : SpaceTest), HasCompactSupport ⇑f → ∀ a b : ComponentList r,
    (∑ i, (SpinGap.Polarization.sign i : ℂ) *
      read D (a ++ (index ht i j,partialLast i f)::b)) = 0

/-- Exactly the PC-141 local commutator normalization, on component lists. -/
def Charge (ht : r t = 2) (D : Kernels r) : Prop :=
  ∀ i : Index r, ScalarCharge (read D) (index ht 0 0) i

/-- The scalar probe uses only the two-point distributions of the chosen species. -/
def Threshold (ht : r t = 2) (D : Kernels r) (δ : ℝ) : Prop :=
  ScalarThreshold (read D) shiftTest (index ht) δ

variable {ht} (h : WightmanAxioms D)

lemma exchange (q : Equations ht D) (i j : Fin 4) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) (a b : Words (Space r)) :
    (theory h).W (a ++ (stress ht i j,f)::b) = (theory h).W (a ++ (stress ht j i,f)::b) := by
  obtain ⟨I,fI,c,l,w,hw⟩ := expand_spectators h a b
  let : Fintype I := fI
  have he := hw [(index ht i j,f)]
  have he' := hw [(index ht j i,f)]
  simp only [List.append_assoc,List.singleton_append,q.symmetry i j f hf] at he
  simp only [List.append_assoc,List.singleton_append] at he'
  exact he.trans he'.symm

lemma divergence (q : Equations ht D) (j : Fin 4) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) (a b : Words (Space r)) :
    (∑ i, (SpinGap.Polarization.sign i : ℂ) *
      (theory h).W (a ++ (stress ht i j,partialLast i f)::b)) = 0 := by
  have he := relation h (fun i => (SpinGap.Polarization.sign i : ℂ))
    (fun i => [(index ht i j,partialLast i f)]) (by
      intro l m
      simpa only [List.append_assoc,List.singleton_append] using! q.conservation j f hf l m) a b
  simp only [List.append_assoc,liftList,List.map_cons,List.map_nil,List.singleton_append] at he
  exact he

def tensorData (q : Equations ht D) :
    SpinGap.Pilot.Reconstruction.TensorData (theory h) (action r) where
  T := stress ht
  real := real ht h
  boostLaw := boost ht
  symmetry := exchange h q
  divergence := divergence h q

lemma local_law {i j : Index r} {φ : SpaceTest} (q : LocalVacuumLaw (read D) i j φ) :
    LocalVacuumLaw (theory h).W (component i) (component j) φ := by
  obtain ⟨U,hU,he⟩ := q
  refine ⟨U,hU,?_⟩
  intro ψ hc hr hs a b
  let v : Fin 3 → ComponentList r :=
    ![[(i,φ),(j,ψ)],[(j,ψ),(i,φ)],[(j,-partialLast 0 ψ)]]
  let c : Fin 3 → ℂ := ![Complex.I,-Complex.I,-1]
  have hv (l m : ComponentList r) : ∑ k, c k * read D (l ++ v k ++ m) = 0 := by
    have hh := he ψ hc hr hs l m
    simp only [Fin.sum_univ_three,c,v,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,comp_apply,Matrix.cons_val_succ,
      List.append_assoc,List.cons_append,List.nil_append]
    change Complex.I * (_ - _) = read D (l ++ (j,-partialLast 0 ψ)::m) at hh
    linear_combination hh
  have hg := relation h c v hv a b
  simp only [Fin.sum_univ_three,c,v,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,comp_apply,Matrix.cons_val_succ,liftList,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
    List.nil_append] at hg
  change Complex.I * (h.data.distributions.words.W _ - h.data.distributions.words.W _) =
    h.data.distributions.words.W (a ++ (component j,-partialLast 0 ψ)::b)
  linear_combination hg

lemma charge (q : Charge ht D) :
    ∀ u ∈ range (component (r := r)), ScalarCharge (theory h).W (stress ht 0 0) u := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,hl⟩ := q i
  exact ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,local_law h hl⟩

open SpinGap.Pilot.Wightman.FieldsOn (probeCoefficient probeSupport)

lemma probe_eq (ht : r t = 2) :
    probeCoefficient (read D) shiftTest (index ht) =
      probeCoefficient (theory h).W SpinGap.Pilot.Reconstruction.shiftTest (stress ht) := by
  funext x
  open SpinGap.Pilot.Wightman.FieldsOn in
    simp only [probeCoefficient,pairRead,← read_lift h]
    rfl

lemma threshold_iff (ht : r t = 2) (δ : ℝ) :
    ScalarThreshold (theory h).W SpinGap.Pilot.Reconstruction.shiftTest (stress ht) δ ↔
    Threshold ht D δ := by
  unfold Threshold ScalarThreshold
  rw [probe_eq h ht]

lemma threshold {δ : ℝ} (q : Threshold ht D δ) :
    ScalarThreshold (theory h).W SpinGap.Pilot.Reconstruction.shiftTest (stress ht) δ :=
  (threshold_iff h ht δ).mpr q

lemma support_eq (ht : r t = 2) :
    probeSupport (read D) shiftTest (index ht) =
      probeSupport (theory h).W SpinGap.Pilot.Reconstruction.shiftTest (stress ht) := by
  unfold probeSupport
  rw [probe_eq h ht]

end PC141.Tensor
