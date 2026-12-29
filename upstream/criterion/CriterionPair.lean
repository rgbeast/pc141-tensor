module

public import CriterionWords

@[expose] public section

/-! The four ordinary two-point values of the windowed spin probe.
Convolution on the right pulse absorbs the entire translation integral. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}
open Reconstruction Wightman Wightman.FieldsOn
open Flux (Ix)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {V : Cyclic W.kernel E} {T : Ix → Ix → L}
    {B C : L} {i j : Ix} {D : ℝ}

variable (W)
def entry (g : SpaceTest) (B C : L) (i j : Ix) :=
  W.W [(B,Corr.adj (pulse i)),(C,convolution g (pulse j))]

lemma entry_eq (g : SpaceTest) (B C : L) (i j : Ix) :
    entry W g B C i j = ∫ x, g x * pairRead W.W shiftTest x B C i j := by
  let l := [(B,Corr.adj (pulse i))]
  change W.W (l ++ (C,convolution g (pulse j))::[]) =
    ∫ x, g x * W.W (l ++ (C,shiftTest x (pulse j))::[])
  simp_rw [W.at_slot,convolution_apply]

def spinValue (T : Ix → Ix → L) (g : SpaceTest) : ℂ :=
  (entry W g (T 1 2) (T 1 2) 0 0 - entry W g (T 1 2) (T 0 2) 0 1) -
  (entry W g (T 0 2) (T 1 2) 1 0 - entry W g (T 0 2) (T 0 2) 1 1)

variable {W}
def probeVector (V : Cyclic W.kernel E) (T : Ix → Ix → L) :=
  V.ket [(T 1 2,pulse 0)] - V.ket [(T 0 2,pulse 1)]

variable (V) (h : W.Covariant R) (ht : ∀ i j, W.A (T i j) = T i j)
include h ht

lemma as_pair :
    probeCoefficient W.W shiftTest T = pair (V.motion h) (probeVector V T) (probeVector V T) := by
  funext x
  simp only [probeCoefficient,pair_eq V h (ht _ _),pair,probeVector,map_sub,
    inner_sub_right,inner_sub_left]
  ring

theorem spin_integral (g : SpaceTest) :
    spinValue W T g = ∫ x, g x * probeCoefficient W.W shiftTest T x := by
  have h₁ := pair_integrable h (ht 1 2) (T 1 2) 0 0 g
  have h₂ := pair_integrable h (ht 1 2) (T 0 2) 0 1 g
  have h₃ := pair_integrable h (ht 0 2) (T 1 2) 1 0 g
  have h₄ := pair_integrable h (ht 0 2) (T 0 2) 1 1 g
  simp only [spinValue,entry_eq,probeCoefficient,mul_sub]
  rw [← integral_sub h₁ h₂,← integral_sub h₃ h₄]
  exact (integral_sub (h₁.sub h₂) (h₃.sub h₄)).symm

lemma spin_reading (g : SpaceTest) :
    (spinValue W T g).re = reading g (pair (V.motion h) (probeVector V T) (probeVector V T)) := by
  rw [spin_integral h ht,as_pair V h ht]
  rfl

end SpinGap.Pilot.Criterion
