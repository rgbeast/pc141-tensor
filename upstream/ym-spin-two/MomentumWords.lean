module

public import ConeWords
public import LocalCriterion
public import TensorWightman.Tubes

@[expose] public section

/-! Totality directly from momentum distributions. The Euclidean
vectors are defined by applying these distributions to cut-off
exponentials. There is no tube, boundary value, or analyticity
assumption in this interface. -/
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace SpinGap.Cone
open Tube Profile Diagonal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}
  {n : ℕ}

export TensorWightman.Cone (Distribution scalar Spectral)

/-- For each gap, applying any smooth frequency filter to a dense set
of product tests yields finite sums of translation matrix elements.
The left vector may be restricted to a dense domain. -/
def MatrixElements (A : Resolution E) (D : Distribution E n) :=
  Dense {v : E | ∀ i : Fin n, Dense (Insertion.Products A
    (ContinuousLinearMap.proj i) (fun _ => scalar D v) (fun _ w => w))}

theorem MatrixElements.spectral {D : Distribution E n} (h : MatrixElements A D) :
    Spectral D := by
  intro v f hf hz
  have hc : IsClosed {w : E | ⟪w,D f⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal ?_ hc (h v)
  intro w hw
  let G := fun i : Fin n => {p : Points n | Intervals.forward (p i)}
  have hg (i) : IsClosed (G i) := isClosed_le
    (continuous_snd.comp (continuous_apply i)).norm (continuous_fst.comp (continuous_apply i))
  have hh (i) : Carriers.OnCompact (G i) (scalar D w) := Insertion.internal_carrier (hw i)
  apply Insertion.all_inter Finset.univ hg hh f hf
  exact fun p hp => hz p (fun i => hp i (Finset.mem_univ _))

export TensorWightman.Cone (atPoint atPoint_cont)

variable [CompleteSpace E]

export TensorWightman.Cone (smeared sample_annihilator Family)

namespace Family
export TensorWightman.Cone.Family (sample sample_total)
end Family
end
end SpinGap.Cone

namespace SpinGap
open Diagonal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E}

structure MomentumData (A : Resolution E) where
  vacuum : Vacuum.State E
  simple : A.SimpleVacuum vacuum
  covariance : A.LawCovariance
  κ : ℂ
  nonzero : κ ≠ 0
  family : Cone.Family E
  patch : ∀ i, Tube.Patch (family.length i)
  samples : ∀ i, Tube.Samples (patch i)
  words : ∀ i k, Nonempty (SampledWord A vacuum κ
    (Cone.smeared (family.fields i) ((samples i).test k)))

def MomentumData.theory (C : MomentumData A) : Theory A where
  vacuum := C.vacuum
  unique := C.simple.unique
  boost := C.covariance.boosts
  κ := C.κ
  nonzero := C.nonzero
  ι := C.family.I × ℕ
  F := C.family.sample C.samples
  total := C.family.sample_total C.samples
  words := fun p => (C.words p.1 p.2).map SampledWord.word

def MomentumData.of_patches (o : Vacuum.State E) (h : A.SimpleVacuum o) (hc : A.LawCovariance)
    (κ : ℂ) (hk : κ ≠ 0) (F : Cone.Family E) (U : ∀ i, Tube.Patch (F.length i))
    (w : ∀ i, ∀ φ : Tube.Smear (F.length i), tsupport φ.f ⊆ (U i).U →
      Nonempty (SampledWord A o κ (Cone.smeared (F.fields i) φ))) : MomentumData A where
  vacuum := o
  simple := h
  covariance := hc
  κ := κ
  nonzero := hk
  family := F
  patch := U
  samples := fun i => (Tube.Patch.samples (U i)).some
  words := fun i k => w i _ ((Tube.Patch.samples (U i)).some.inside k)

end
end SpinGap

#print axioms SpinGap.Cone.MatrixElements.spectral
#print axioms SpinGap.Cone.atPoint_cont
#print axioms SpinGap.Cone.sample_annihilator
#print axioms SpinGap.Cone.Family.sample_total
#print axioms SpinGap.MomentumData.theory
#print axioms SpinGap.MomentumData.of_patches
