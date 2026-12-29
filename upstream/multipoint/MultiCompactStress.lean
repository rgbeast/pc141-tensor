module

public import MultiWeak
public import TensorWightman.Reconstruction

@[expose] public section

/-! Extend the stress equations from compact tests on the given domain. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open TensorWightman.QFT.Wightman.System (smear)
open TensorWightman.QFT.Wightman.FieldsOn (truncate_limit)
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
variable (F : FieldsOn d L)

open Null (U entry)

/-- The divergence and symmetry need testing only against compact
smooth functions. No charge normalization is part of this record. -/
structure CompactStress where
  T : Ix → Ix → L
  real : ∀ i j, F.adjointLabel (T i j) = T i j
  translation : ∀ x i j, F.onLabels (d.M.pureTranslation x) (T i j) = T i j
  boostLaw : ∀ b i j, F.onLabels (d.M.action.pureBoost b) (T i j) =
    ∑ k, ∑ l, (↑(entry (boost b (U i)) k * entry (boost b (U j)) l) : ℂ) • T k l
  symmetry : ∀ i j (f : SpaceTest), HasCompactSupport ⇑f → ∀ u,
    F.field (T i j) f u = F.field (T j i) f u
  divergence : ∀ j (f : SpaceTest), HasCompactSupport ⇑f → ∀ u,
    (∑ i, (Polarization.sign i : ℂ) • F.field (T i j) (partialLast i f) u) = 0

variable {F}

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma extend_test {f g : SpaceTest → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : SpaceTest, HasCompactSupport ⇑a → f a = g a) (a : SpaceTest) :
    f a = g a :=
  tendsto_nhds_unique ((hf.tendsto a).comp (truncate_limit a))
    (((hg.tendsto a).comp (truncate_limit a)).congr'
      (Eventually.of_forall (fun R => (h _ (Carriers.compact a R)).symm)))

namespace CompactStress
variable (A : CompactStress F)

lemma symmetric (i j : Ix) (f : SpaceTest) (u : F.core) :
    F.restricted (A.T i j) f u = F.restricted (A.T j i) f u := by
  apply Subtype.ext
  refine extend_test (F.strong (A.T i j) u) (F.strong (A.T j i) u) ?_ f
  intro a ha
  exact congrArg (fun z : F.domain => (z : E)) (A.symmetry i j a ha (F.insert u))

def div (j : Ix) (u : F.core) (f : SpaceTest) : E :=
  ∑ i, (Polarization.sign i : ℂ) • (F.restricted (A.T i j) (partialLast i f) u : E)

lemma div_cont (j : Ix) (u : F.core) : Continuous (A.div j u) :=
  continuous_finsetSum _ (fun i _ => continuous_const.smul
    ((F.strong (A.T i j) u).comp (partialLast i).continuous))

lemma div_zero (j : Ix) (u : F.core) (f : SpaceTest) : A.div j u f = 0 := by
  refine extend_test (A.div_cont j u) (continuous_const (y := 0)) ?_ f
  intro a ha
  have h := congrArg F.domain.subtype (A.divergence j a ha (F.insert u))
  rw [map_sum,map_zero] at h
  simp only [_root_.map_smul] at h
  exact h

def tensor : StressTensor F.system where
  T := A.T
  real := A.real
  translation := A.translation
  boostLaw := A.boostLaw
  symmetry := A.symmetric
  divergence j f u := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact A.div_zero j u f

end CompactStress

open Fields (Index basis realBoost)

abbrev Components (F : FieldsOn d L) {Tag : Type} (r : Tag → ℕ) :=
  TensorWightman.QFT.Wightman.FieldsOn.Components F r

namespace Components
export TensorWightman.QFT.Wightman.FieldsOn.Components (mk)
end Components

variable {Tag : Type} {r : Tag → ℕ}

abbrev Components.family (C : F.Components r) : Multiplet F.system r :=
  TensorWightman.QFT.Wightman.FieldsOn.Components.family C

/-- This vector uses the given fields on their original common domain. -/
def CompactStress.probe (A : F.CompactStress) : E :=
  (F.field (A.T 1 2) (smear (Source.times 0 Pilot.heat)) ⟨d.o.Ω,F.vacuum⟩ : E) -
  (F.field (A.T 0 2) (smear (Source.times 1 Pilot.heat)) ⟨d.o.Ω,F.vacuum⟩ : E)

theorem CompactStress.same_probe (A : F.CompactStress) : A.tensor.shear = A.probe := rfl

end SpinGap.Pilot.Wightman.FieldsOn
