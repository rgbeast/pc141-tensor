module

public import TensorWightman.TensorSchwinger
public import ReconCanonical

@[expose] public section

/-!
# PC-141 adapter for the tensor Wightman library

This consumer imports the two packages in their own namespaces.
It applies the earlier word criterion to the same vacuum functional.
The independent tensor library does not depend on PC-141.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData

namespace PC141.Tensor

variable {L : Type} [AddCommGroup L] [Module ℂ L]
variable {W : Functionals L} {R : Labels L}
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

/-- Both criteria use the same ordered words, including the empty word. -/
abbrev words (W : Functionals L) : SpinGap.Pilot.Reconstruction.Functionals L := W

/-- The earlier stress criterion and the library share the same label action. -/
abbrev labels (R : Labels L) : SpinGap.Pilot.Reconstruction.Labels L := R

/-- Compatibility name for the common Poincaré frame. -/
abbrev frame (g : SpinGap.Pilot.Reconstruction.Frame) : Frame := g

/-- Compatibility name for the common spatial direction. -/
abbrev axis (a : SpinGap.Pilot.Axis) : Axis := a

theorem conditions (h : Conditions W R) :
    SpinGap.Pilot.Reconstruction.Conditions (words W) (labels R) := h

def components (C : Components W R r) :
    SpinGap.Pilot.Reconstruction.Components (words W) (labels R) r := C

abbrev Space (r : Tag → ℕ) := TensorLabels.Space r

def theory (h : WightmanAxioms D) := h.data.distributions.words

def action (r : Tag → ℕ) := TensorLabels.labels r

theorem axioms (h : WightmanAxioms D) :
    SpinGap.Pilot.Reconstruction.Conditions (theory h) (action r) :=
  conditions h.words

def fields (h : WightmanAxioms D) :
    SpinGap.Pilot.Reconstruction.Components (theory h) (action r) r :=
  h.components

theorem original_value (h : WightmanAxioms D) {n : ℕ} (i : Fin n → Fields.Index r)
    (f : Fin n → Corr.SpaceTest) :
    (theory h).W (JointVacuum.wordAt (TensorLabels.component ∘ i) f) =
      D i (JointVacuum.product f) := by
  change h.data.distributions.words.W _ = _
  rw [JointVacuum.Distributions.on_product,Data.recovers]
  rfl

end PC141.Tensor
