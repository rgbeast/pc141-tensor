module

public import LimitsBaire

@[expose] public section

/-! A common adjoint and pointwise convergence of vacuum words
give a separately tempered complex multilinear limit. -/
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

structure Approaches (X : ℕ → Functionals L) (A : L →ₛₗ[starRingEnd ℂ] L)
    (w : Words L → ℂ) : Prop where
  adjoint : ∀ n, (X n).A = A
  words : ∀ p, Tendsto (fun n => (X n).W p) atTop (𝓝 (w p))

namespace Approaches
variable (h : Approaches X A w)
include h

theorem insertion (l r : Words L) (i : L) (g : SpaceTest) :
    Tendsto (fun n => (X n).slot l r i g) atTop (𝓝 (w (l ++ (i,g)::r))) := by
  simpa only [Functionals.at_slot] using! h.words (l ++ (i,g)::r)

def slice (l r : Words L) (i : L) : SpaceTest →L[ℂ] ℂ where
  toFun g := w (l ++ (i,g)::r)
  map_add' f g := by
    apply tendsto_nhds_unique (h.insertion l r i (f+g))
    simpa only [map_add] using! (h.insertion l r i f).add (h.insertion l r i g)
  map_smul' c f := by
    change w (l ++ (i,c • f)::r) = c * _
    apply tendsto_nhds_unique (h.insertion l r i (c • f))
    simpa only [_root_.map_smul,smul_eq_mul] using!
      (tendsto_const_nhds (x := c)).mul (h.insertion l r i f)
  cont := continuous_limit (h.insertion l r i)

def slots (l r : Words L) : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ where
  toFun := h.slice l r
  map_add' i j := by
    apply ContinuousLinearMap.ext
    intro f
    change w (l ++ (i+j,f)::r) = w (l ++ (i,f)::r) + w (l ++ (j,f)::r)
    apply tendsto_nhds_unique (h.insertion l r (i+j) f)
    simpa only [map_add,add_apply] using!
      (h.insertion l r i f).add (h.insertion l r j f)
  map_smul' c i := by
    apply ContinuousLinearMap.ext
    intro f
    change w (l ++ (c • i,f)::r) = c * w (l ++ (i,f)::r)
    apply tendsto_nhds_unique (h.insertion l r (c • i) f)
    simpa only [_root_.map_smul,smul_apply,smul_eq_mul] using!
      (tendsto_const_nhds (x := c)).mul (h.insertion l r i f)

end Approaches

end SpinGap.Pilot.Limits
