module

public import MultiLocal
public import MultiContinuation
public import PilotWordBoost
public import TensorWightman.Boundary

@[expose] public section

/-! Integration by parts for the successive momenta and the Wightman boundary of a word. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Pairing
open Corr (SpaceTest forward)
open TensorWightman.QFT.Wightman.System (lower smear)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

export TensorWightman.QFT.Multi
  (minkMap mink_sum mink_diff tail_jump summation sum_by_parts transformed physical_smear)

theorem weak_word (hw : W.Fixed) (i : Fin n → L)
    (φ : SchwartzMap (Events n) ℂ) (f : Fin n → SpaceTest)
    (he : ∀ v, φ v = ∏ j, f j (v j)) :
    Tendsto (fun s => ∫ v, φ v * damped (W.scalar i) s (toPoints n v))
      (𝓝[>] (0:ℝ)) (𝓝 ⟪d.o.Ω,(W.letters i (Wightman.adapt ∘ f) : E)⟫_ℂ) :=
  TensorWightman.QFT.Multi.weak_word hw i φ f he

export TensorWightman.QFT.Multi (weak_original point_original point_reorder common_edge)

theorem free_overlap (hw : W.Fixed) (i : Fin n → L) {A B : Tilt} {G H : Dist n}
    (p q : Perm n) (hg : A.Matches (W.scalar (i ∘ p)) G)
    (hh : B.Matches (W.scalar (i ∘ q)) H) (hab : Free A.axis B.axis)
    {y : Points n} (hp' : A.chamber (y ∘ p)) (hq' : B.chamber (y ∘ q)) :
    value G (A.sheet (y ∘ p)) = value H (B.sheet (y ∘ q)) :=
  TensorWightman.QFT.Multi.free_overlap hw i p q hg hh hab hp' hq'

end SpinGap.Pilot.Multi
