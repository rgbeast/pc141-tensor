module

public import PilotPoincare
public import TensorWightman.Tests

@[expose] public section

/-! Reflection positivity in the original Hilbert space, for arbitrary
finite sets of one-insertion states, every covariant rank and every
spatial direction. This is a degree-one OS form. -/

open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}
open Tensor (transform Spacelike)

open Pairing
export TensorWightman.QFT.Corr (rt rx oneTest one_value)

lemma time_order {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1) : 0 < (y - rt x).1 := by
  change 0 < y.1 - -x.1
  rw [sub_neg_eq_add]
  exact add_pos hy hx

export TensorWightman.QFT.Corr (rt_exp)

lemma rt_product {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1)
    (p : Four) (hp : p ∈ cone) : oneTest (y - rt x) (down p) =
      conj (onMom (oneTest x) p) * onMom (oneTest y) p := by
  rw [onMom_apply,onMom_apply,one_value hx hp,one_value hy hp,one_value (time_order hx hy) hp,
    rt_exp,Complex.exp_add,Complex.exp_conj]

namespace Vectors
variable (V : Vectors s (Index r))

def atTime (x : Four) (i : Args r) := V.pol (Fields.wick i) (onMom (oneTest x))

/-- An explicit Gram realization with the Wick and conjugation factors
in the correct order. This order needs no locality or Lorentz input. -/
theorem time {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1) (i j : Args r) :
    Fields.euclid V.kernel (y - rt x) (Fields.T (Fields.adj i)) j =
      ⟪V.atTime x i,V.atTime y j⟫_ℂ := by
  have he := Pair.E_time (Fields.polar V.kernel) Fields.boost (time_order hx hy)
    (Fields.wick (Fields.T (Fields.adj i))) (Fields.wick j)
  apply he.trans
  rw [← (Fields.reflected alongX i).1]
  exact V.product _ _ _ _ _ (rt_product hx hy)

end Vectors

export TensorWightman.QFT.Corr (quarter quarter_time rx_dot quarter_rx)

lemma rx_ne (d : Axis) {x y : Four} (hx : 0 < dot d.e x.2) (hy : 0 < dot d.e y.2) :
    y - rx d x ≠ 0 := by
  intro e
  have he : y = rx d x := sub_eq_zero.mp e
  rw [he,rx_dot] at hy
  linarith

export TensorWightman.QFT.Corr (toTime toTime_inv)

namespace Vectors
variable (V : Vectors s (Index r))

def atAxis (d : Axis) (x : Four) (i : Args r) := V.atTime (quarter d x) (toTime d i)

theorem spatial (h : Fields.Inputs V.kernel) (d : Axis)
    {x y : Four} (hx : 0 < dot d.e x.2) (hy : 0 < dot d.e y.2) (i j : Args r) :
    Fields.euclid V.kernel (y - rx d x) (Fields.X d (Fields.adj i)) j =
      ⟪V.atAxis d x i,V.atAxis d y j⟫_ℂ := by
  have he := h.rotate d (π/2) (rx_ne d hx hy)
    (Fields.T (Fields.adj (toTime d i))) (toTime d j)
  rw [(Fields.reflected d (toTime d i)).2.1,toTime_inv,toTime_inv] at he
  change Fields.euclid _ (quarter d _) _ _ = _ at he
  rw [map_sub,quarter_rx] at he
  have h₁ : 0 < (quarter d x).1 := by rw [quarter_time]; exact hx
  have h₂ : 0 < (quarter d y).1 := by rw [quarter_time]; exact hy
  exact he.symm.trans (V.time h₁ h₂ _ _)

end Vectors

export TensorWightman.QFT.Corr (Positive gram)

namespace Operators
variable (C : Operators s (Index r))

/-- Reflection positivity for all finite sums of separated positive
time one-insertion states, without requiring a discrete spectrum. -/
theorem time_positive (x : I → Four) (u : I → Args r) (hx : ∀ i, 0 < (x i).1) :
    Positive (fun i j => Fields.euclid C.vectors.kernel (x j - rt (x i))
      (Fields.T (Fields.adj (u i))) (u j)) :=
  gram (fun i => C.vectors.atTime (x i) (u i))
    (fun i j => C.vectors.time (hx i) (hx j) (u i) (u j))

theorem spatial_positive (h : C.Tensorial) (d : Axis) (x : I → Four) (u : I → Args r)
    (hx : ∀ i, 0 < dot d.e (x i).2) :
    Positive (fun i j => Fields.euclid C.vectors.kernel (x j - rx d (x i))
      (Fields.X d (Fields.adj (u i))) (u j)) :=
  gram (fun i => C.vectors.atAxis d (x i) (u i))
    (fun i j => C.vectors.spatial (C.inputs h) d (hx i) (hx j) (u i) (u j))

end Operators
end SpinGap.Pilot.Corr
