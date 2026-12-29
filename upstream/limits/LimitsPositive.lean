module

public import LimitsSlots

@[expose] public section

/-! Positivity and reconstruction of the limiting vacuum functional. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}

theorem form_limit {I : Type} {K : ℕ → I → I → ℂ} {k : I → I → ℂ}
    (h : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (k i j))) (p q : I →₀ ℂ) :
    Tendsto (fun n => form (K n) p q) atTop (𝓝 (form k p q)) := by
  simp only [form,Finsupp.sum]
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  exact (h i j).const_mul _

theorem positive_limit {I : Type} {K : ℕ → I → I → ℂ} {k : I → I → ℂ}
    (h : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (k i j)))
    (hp : ∀ n, KernelPositive (K n)) : KernelPositive k := by
  intro p
  have ht := form_limit h p p
  refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
    (Eventually.of_forall fun n => (hp n p).1),?_⟩
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hp n p).2.symm))

namespace Approaches
variable (h : Approaches X A w)
include h

theorem kernel_limit (p q : Words L) :
    Tendsto (fun n => (X n).kernel p q) atTop (𝓝 (w (dagger A p ++ q))) := by
  simp only [TensorWightman.QFT.Reconstruction.Functionals.kernel,h.adjoint]
  exact h.words _

theorem positive : KernelPositive (fun p q => w (dagger A p ++ q)) :=
  positive_limit (K := fun n => (X n).kernel) h.kernel_limit (fun n => (X n).positive)

theorem unit : w [] = 1 :=
  tendsto_nhds_unique (h.words []) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (X n).normalized.symm))

theorem involution : Function.Involutive A := by
  rw [← h.adjoint 0]
  exact (X 0).involution

def limit : Functionals L where
  W := w
  A := A
  involution := h.involution
  normalized := h.unit
  positive := h.positive
  slots := fun l r => ⟨h.slots l r,fun _ _ => rfl⟩

lemma coefficient (p q : Words L) (x : H4) :
    Tendsto (fun n => (X n).coefficient p q x) atTop (𝓝 (h.limit.coefficient p q x)) :=
  h.kernel_limit p (shiftWord x q)

end Approaches

end SpinGap.Pilot.Limits
