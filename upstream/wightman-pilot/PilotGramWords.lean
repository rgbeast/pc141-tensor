module

public import PilotSeam
public import TensorWightman.Reflection

@[expose] public section

/-! The OS Gram identity on both open half-spaces for arbitrary
strictly ordered finite words. The same Wick factors apply in every rank. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (ordered positionTest reflected slice_eq stitch_germ tests)
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Lists (Cut)
open Tests (tensor)
variable {m l : ℕ} (D : Cut n m l)

theorem gram (hw : W.Fixed) (i : Fin n → L) (j : Fin m → L)
    {x : Points n} {y : Points m} (hx : x ∈ positive n) (hy : y ∈ positive m) :
    ⟪W.point i x,W.point j y⟫_ℂ =
      ⟪d.o.Ω,W.point (W.stitch D i j) (D.fuse x y)⟫_ℂ :=
  TensorWightman.QFT.Wightman.System.gram D hw i j hx hy

end SpinGap.Pilot.Wightman.System

namespace SpinGap.Pilot.Lists.Cut
export TensorWightman.QFT.Lists.Cut (join_map)
end SpinGap.Pilot.Lists.Cut

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (beyond reflected reorient spaceReading spaceReflected)
open Profile Tube
open Lists (Cut)
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n m l : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Multiplet W r)
    (D : Cut n m l)

/-- The spatial ordering is another chart of the same function wherever
both orderings are strict and agree. -/
theorem overlap (hw : W.Fixed) (a : Axis) (u : Fin n → Args r)
    {x : Points n} (hx : x ∈ positive n) (ha : beyond a x) :
    M.spaceReading a u x = M.reading u x :=
  TensorWightman.QFT.Wightman.Multiplet.overlap M hw a u hx ha

variable {I : Type} {N : I → ℕ}

/-- Arbitrary finite Gram tests. The words need not have equal length. -/
theorem time_positive (hw : W.Fixed)
    (u : ∀ i, Fin (N i) → Args r) {x : ∀ i, Points (N i)} (hx : ∀ i, x i ∈ positive (N i)) :
    Corr.Positive (fun i j =>
      let C := Cut.atLength (N i) (N j)
      M.reading (reflected C (u i) (u j)) (C.fuse (x i) (x j))) :=
  TensorWightman.QFT.Wightman.Multiplet.time_positive M hw u hx

theorem space_positive (hw : W.Fixed) (a : Axis)
    (u : ∀ i, Fin (N i) → Args r) {x : ∀ i, Points (N i)} (hx : ∀ i, beyond a (x i)) :
    Corr.Positive (fun i j =>
      let C := Cut.atLength (N i) (N j)
      M.reading (reorient a (spaceReflected C a (u i) (u j)))
        (C.fuse (a.rotate (x i) (π/2)) (a.rotate (x j) (π/2)))) :=
  TensorWightman.QFT.Wightman.Multiplet.space_positive M hw a u hx

end SpinGap.Pilot.Wightman.Multiplet
