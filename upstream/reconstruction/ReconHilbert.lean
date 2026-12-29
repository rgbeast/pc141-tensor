module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import ReconGram
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! Take the separated completion of the seminorm on formal finite
linear combinations. Distinct null representatives are identified
before any unbounded field is defined. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner
open UniformSpace

variable {I : Type} {K : I → I → ℂ}

abbrev Cyclic (K : I → I → ℂ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  TensorWightman.QFT.Reconstruction.Cyclic K E

namespace Cyclic
export TensorWightman.QFT.Reconstruction.Cyclic (mk)
end Cyclic

abbrev Realization (K : I → I → ℂ) :=
  TensorWightman.QFT.Reconstruction.Realization K

namespace Realization
export TensorWightman.QFT.Reconstruction.Realization (mk)

/-- Keep field and stress methods available on the common cyclic vectors. -/
abbrev vectors (Y : Realization K) : Cyclic K Y.Space :=
  TensorWightman.QFT.Reconstruction.Realization.vectors Y
end Realization

lemma singles_total {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : (I →₀ ℂ) →ₗ[ℂ] E) (hd : DenseRange q) :
    Last.Total (fun i => q (Finsupp.single i 1)) :=
  TensorWightman.QFT.Reconstruction.singles_total q hd

/-- Existence without any countability assumption on the indexing set. -/
abbrev KernelPositive.realize (h : KernelPositive K) : Realization K :=
  TensorWightman.QFT.Reconstruction.KernelPositive.realize h

theorem KernelPositive.exists_cyclic (h : KernelPositive K) :
    Nonempty (Realization K) :=
  TensorWightman.QFT.Reconstruction.KernelPositive.exists_cyclic h

end SpinGap.Pilot.Reconstruction
