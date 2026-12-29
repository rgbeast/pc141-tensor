module

public import PilotFamily
public import TensorWightman.Support

@[expose] public section

/-! The ordered input to the published criterion is constructed
from fields. A common insertion for the specified word, with the
same spatial and temporal readings, remains an assumption. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman
open Diagonal Profile Tube
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {W : System d L}
    {n : ℕ}

namespace System
open TensorWightman.QFT.Wightman.System (distribution ordered point spectral)

theorem holomorphic (W : System d L) (i : Fin n → L) (v : E) :
    AnalyticOnNhd ℂ (fun z => ⟪v,W.distribution i (Residual.packet (Cone.cone n) z)⟫_ℂ)
      (Residual.interior (Cone.cone n)) :=
  TensorWightman.QFT.Wightman.System.holomorphic W i v

end System

/-- Positive-energy moment of the original time-last joint distribution.
The integrand kills the vacuum atom, so centering does not alter it. -/
def response (d : Last.Data E) (u : E) (s : ℝ) : ℂ :=
  ↑(∫ p : H4, p 3 * Real.exp (-(s*p 3)) ∂(d.J.diagonal u))

namespace StressTensor
variable (A : StressTensor W)

theorem original_energy (u : E) :
    A.input.R.law u = (d.J.diagonal u).map (fun p => p 3) := by
  have he : A.input.R.law u = (joint A.input.R u).map Prod.fst := by
    rw [joint,Measure.map_map measurable_fst (meas_momentum _)]
    rfl
  rw [he,A.input.original]
  change ((d.J.diagonal u).map Last.mom).map Prod.fst = _
  rw [Measure.map_map measurable_fst Last.mom.continuous.measurable]
  rfl

theorem original_response (u : E) {s : ℝ} (hs : 2 ≤ s) :
    HasDerivAt (fun t => ⟪u,A.input.R.U 0 t u⟫_ℂ) (-response d u s) s := by
  have h := Resolution.time_derivative (A.input.R.momentum_meas 0) u hs
  rw [A.original_energy,integral_map (show Continuous (fun p : H4 => p 3) from
      (EuclideanSpace.proj (𝕜 := ℝ) (3:Fin 4)).continuous).measurable.aemeasurable
    (show Continuous (kernelE s) by unfold kernelE; fun_prop).aestronglyMeasurable] at h
  exact h

/-- Three requirements on one and the same profile. The common
higher-point extension and these readings are still to be constructed. -/
structure InsertionData (u : E) (κ : ℂ) where
  v : Fin 3 → ℝ → Space3 → ℂ
  reflected : Reflection.Data A.input.R v
  temporal : ∀ j, Vacuum.FourierData A.input.R d.o (v j)
  compact : ∀ᶠ s in atTop, Nonempty
    (Flux.ClassicalWard A.input.R (fun j => v j s) κ (response d u s))

variable {A}
def InsertionData.sample {u : E} {κ : ℂ} (I : A.InsertionData u κ) :
    SampledWord A.input.R d.o κ u :=
  SampledWord.of_exact I.v I.reflected I.temporal (by
    filter_upwards [I.compact,eventually_ge_atTop (2:ℝ)] with s hs ht
    exact ⟨response d u s,A.original_response u ht,hs⟩)

variable (A) (G : W.Generators)

/-- No auxiliary cyclic family, multiplier representation, spectral
support, sampling sequence or assumed charge derivative in this input. -/
def Insertions (κ : ℂ) : Prop := ∀ (n : ℕ) (i : Fin n → G.J),
    ∃ P : Patch n, ∀ φ : Smear n, tsupport φ.f ⊆ P.U →
      Nonempty (A.InsertionData (W.average (G.label ∘ i) φ) κ)

variable {A G} {κ : ℂ}

def Insertions.remaining (I : A.Insertions G κ) (hk : κ ≠ 0) :
    A.input.Remaining where
  κ := κ
  nonzero := hk
  fields := G.family
  patch i := (I i.1 i.2).choose
  words i φ hφ := ((I i.1 i.2).choose_spec φ hφ).map InsertionData.sample

theorem Insertions.gap (I : A.Insertions G κ) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H) {D : ℝ} (hD : 0 < D)
    (hs : Exponential A.signal D) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  A.gap (I.remaining hk) hh hD ((A.criterion hD).mp hs)

theorem Insertions.two_sided (I : A.Insertions G κ) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H)
    {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport (A.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.shear ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.signal r) / r) atTop (𝓝 Δ) :=
  A.two_sided (I.remaining hk) hh hu hn

end StressTensor
end SpinGap.Pilot.Wightman
