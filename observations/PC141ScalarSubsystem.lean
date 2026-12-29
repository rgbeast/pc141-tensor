module

public import PC141EnergyRay
public import TensorWightman.Species
public import PC141FreeFinite

/-!
# A scalar subsector with a nonzero excitation and sharp energy bottom

The proof retains only the scalar species of the constructed joint free
hierarchy. The lower bound descends to the subtheory. The converse uses
the scalar two-point function. There is no claim that a general subsector
contains the full spectrum, or that a translation charge is a scalar field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open PC141.Tensor
open SpinGap.Pilot.Fock (scalar_form)
open SpinGap.Pilot.Shell (energy_cut)
open SpinGap.Pilot.Dynamics (char_zero_iff)
open SpinGap.Pilot.Wightman.FieldsOn (energyWindow_open)

namespace PC141.Observations.ScalarModel

open Species
set_option maxHeartbeats 800000
variable {S U : Type} {r : S → ℕ} {D : Kernels r} {M : Model (Space r)} {m : ℝ}

theorem subsystem_bounds (f : U → S) (h : Represents D M)
    {N : Model (Space (r ∘ f))} (k : Represents (select D f) N) :
    bounds M ⊆ bounds N := by
  intro b hb
  exact (N.data.energy_gap_iff b).mp (subsystem_zero f h k (Last.energy_open b).measurableSet
    ((M.data.energy_gap_iff b).mpr hb))

theorem finite_bounds (h : Represents D M) (b : ℝ) :
    b ∈ bounds M ↔ ∀ s : Finset S, b ∈ bounds
      (pullback h.axioms (Subtype.val : s → S)).reconstruct := by
  simp only [bounds,mem_ofPred,← Last.Data.energy_gap_iff]
  exact null_iff h (Last.energy_open b).measurableSet

def tag : Unit → Bool := fun _ => false

def scalar (hm : 0 < m) : Kernels Scalar.rank := select (Free.distributions hm) tag

theorem axioms (hm : 0 < m) : WightmanAxioms (scalar hm) :=
  pullback (Free.axioms hm) tag

def word : ComponentList Scalar.rank := [(Scalar.label,Free.scalarTest)]

lemma letter : index (r := SpinGap.Pilot.Covariance.ranks) tag Scalar.label =
    Free.scalarIndex := by
  apply congrArg (Sigma.mk false)
  exact @Subsingleton.elim (Fin 0 → Fin 4) _ _ _

lemma map_word : words (r := SpinGap.Pilot.Covariance.ranks) tag word = Free.scalarWord :=
  congrArg (fun i => [(i,Free.scalarTest)]) letter

lemma variance (D : Kernels r) (f : U → S) (a : ComponentList (r ∘ f))
    (hv : read D (adjointList (words f a) ++ words f a) ≠
      conj (read D (words f a)) * read D (words f a)) :
    HasExcitation (select D f) := by
  refine ⟨a,?_⟩
  rw [read_select,read_select]
  simpa only [Species.words,adjointList,List.map_append,← List.map_reverse,List.map_map,comp_def] using! hv

theorem excited (hm : 0 < m) : HasExcitation (scalar hm) := by
  refine variance (Free.distributions hm) tag word ?_
  rw [map_word]
  exact Free.scalar_variance hm

/-- Every cyclic reconstruction of this scalar record has a nonzero
vacuum complement and the same sharp form lower bound. -/
theorem energy (hm : 0 < m) {N : Model (Space Scalar.rank)}
    (k : Represents (scalar hm) N) : bounds N = Iic m := by
  have hd := (Free.axioms hm).represents
  refine Subset.antisymm ?_ ?_
  swap
  · rw [← Free.energy hd]
    exact subsystem_bounds tag hd k
  intro b hb
  have hz := (N.data.energy_gap_iff b).mpr hb
  have hv := (k.projection_iff (Last.energy_open b)).mp hz word
  have eq : ComponentData.coefficient (scalar hm) word word =
      ComponentData.coefficient (Free.distributions hm) Free.scalarWord Free.scalarWord := by
    exact (coefficient_select (Free.distributions hm) tag word word).trans (by rw [map_word])
  rw [eq,Free.scalar_coefficient (hm := hm) (fun _ _ => rfl)] at hv
  obtain ⟨μ,hμ,hr,heq⟩ := (scalar_form m).heat hm
  rw [Free.scalarTest,heq] at hv
  exact (energy_cut hm hr b).mp ((char_zero_iff (energyWindow_open b)).mp hv)

theorem physical_ray (M : Model (Space r))
    {u : M.Space} (hu : ⟪M.data.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ bounds M = Iic b ∧
      physicalSpectrum M = {z | z.im = 0 ∧ b ≤ z.re} := by
  obtain ⟨b,hb,he,hs⟩ := Energy.physical_ray M.data hu hn
  refine ⟨b,hb,?_,hs⟩
  ext c
  exact (M.data.energy_gap_iff c).symm.trans (he c)

theorem exact_ray (hm : 0 < m) {N : Model (Space Scalar.rank)}
    (k : Represents (scalar hm) N) :
    physicalSpectrum N = {z | z.im = 0 ∧ m ≤ z.re} := by
  obtain ⟨u,hu,hn⟩ := (OperatorTheory.onCore_matches k).excited_iff.mp (excited hm)
  obtain ⟨b,_,hb,he⟩ := physical_ray N hu hn
  have eq : b = m := Iic_injective (hb.symm.trans (energy hm k))
  exact eq ▸ he

end PC141.Observations.ScalarModel
