module

public import PilotSupport
public import TensorWightman.Support

@[expose] public section

/-! Euclidean ordered vectors from the common domain. The spatial
sign is changed once, because Cone.exponent pairs with lower indices. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (Labels causal_support flip lower ordered tests)
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

theorem support (hw : W.Fixed) (i : Fin n → L) (u : E) :
    Carriers.OnCompact (causal n) (Cone.scalar (W.distribution i) u) :=
  TensorWightman.QFT.Wightman.System.support hw i u

abbrev Generators (W : System d L) :=
  TensorWightman.QFT.Wightman.System.Generators W

namespace Generators
export TensorWightman.QFT.Wightman.System.Generators (mk)

variable (G : W.Generators)

theorem patch_total (U : ∀ j : Labels G.J, Patch j.1) (tests : ∀ j, Samples (U j)) :
    Dense (Submodule.span ℂ (Set.range (fun p : Labels G.J × ℕ =>
      Cone.smeared (W.distribution (G.label ∘ p.1.2)) ((tests p.1).test p.2))) : Set E) :=
  TensorWightman.QFT.Wightman.System.Generators.patch_total G U tests

end Generators

end SpinGap.Pilot.Wightman.System
