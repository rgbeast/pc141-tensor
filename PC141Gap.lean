module

public import TensorWightman.MassBand
public import TensorWightman.SpectralTests
public import PC141Stress

@[expose] public section

/-!
# PC-141 from the distribution axioms

The only extra conditions on the component distributions concern
symmetry, conservation, the local charge and the spin-two cut. The
exclusion holds in every representing model and in particular in the
Hilbert space constructed from the distributions.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (component)

namespace PC141.Tensor
open Last.Bochner (SpectralZero)

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D : Kernels r} {ht : r t = 2} {δ : ℝ}

/-- A spin-two cut at δ tests both library bands at the physical bound δ/2. -/
def massWindow (δ : ℝ) : Set H4 := Last.massBand (δ/2)
def energyWindow (δ : ℝ) : Set H4 := Last.energyBand (δ/2)

lemma mass_open (δ : ℝ) : IsOpen (massWindow δ) :=
  Last.mass_open (δ/2)

lemma energy_open (δ : ℝ) : IsOpen (energyWindow δ) :=
  Last.energy_open (δ/2)

variable (h : WightmanAxioms D) (q : Equations ht D) (hc : Charge ht D)
    (hd : 0 < δ) (hs : Threshold ht D δ)

include q hc hd hs in
theorem word_gap (l m : Words (Space r)) :
    SpectralZero (h.data.distributions.words.coefficient l m) (massWindow δ) ∧
    SpectralZero (h.data.distributions.words.coefficient l m) (energyWindow δ) :=
  SpinGap.Pilot.Reconstruction.Functionals.theorem_one (axioms h) (fields h)
    (tensorData h q) (TensorLabels.span r) (charge h hc) hd (threshold h hs) l m

include h q hc hd hs in
theorem component_gap (l m : ComponentList r) :
    SpectralZero (ComponentData.coefficient D l m) (massWindow δ) ∧
    SpectralZero (ComponentData.coefficient D l m) (energyWindow δ) := by
  rw [← coefficient_lift h]
  exact word_gap h q hc hd hs _ _

include q hc hd hs in
theorem all_models {M : Model (Space r)} (hm : Represents D M) :
    M.data.J.projection (massWindow δ) = 0 ∧
    M.data.J.projection (energyWindow δ) = 0 := by
  rw [hm.projection_iff (mass_open δ),hm.projection_iff (energy_open δ)]
  exact ⟨fun l => (component_gap hm.axioms q hc hd hs l l).1,
    fun l => (component_gap hm.axioms q hc hd hs l l).2⟩

include q hc hd hs in
theorem gap :
    h.reconstruct.data.J.projection {p | p ≠ 0 ∧ Last.square p < (δ/2)^2} = 0 ∧
    h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 (δ/2)} = 0 :=
  all_models q hc hd hs h.represents

end PC141.Tensor
