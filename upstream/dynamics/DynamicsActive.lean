module

public import DynamicsEdges

@[expose] public section

/-! Detection of points of the one-particle and two-particle spectra
by heat-smeared single-letter words. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

variable {S : Set H4}
abbrev pulse := TensorWightman.QFT.Wightman.System.smear Pilot.heat

lemma active_weight {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {a : X → ℂ} (ha : Continuous a)
    {q : X → H4} (hq : Continuous q) (hs : IsOpen S) {x : X} (hx : q x ∈ S)
    (hn : a x ≠ 0) : (Shell.weighted μ a).map q S ≠ 0 := by
  have hu := hs.preimage hq
  rw [ne_eq,Measure.map_apply hq.measurable hs.measurableSet,Shell.weighted,
    withDensity_apply _ hu.measurableSet,
    setLIntegral_eq_zero_iff hu.measurableSet (ha.norm.fun_pow 2).measurable.ennreal_ofReal,ae_iff]
  intro hz
  apply (hu.inter (isOpen_ne_fun ha continuous_const)).measure_ne_zero μ ⟨x,hx,hn⟩
  apply measure_mono_null _ hz
  intro k hk h
  exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hk.2) 2)).ne' (h hk.1)

lemma heat_ne {p : H4} (hp : p ∈ futureSet) : Reeh.response p pulse ≠ 0 := by
  rw [pulse,response_heat hp]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem active_one (hm : 0 < m) (hs : IsOpen S) (k : Space3) (hk : point m k ∈ S) :
    ¬ SpectralZero ((Fock.data m).coefficient [(φ,pulse)] [(φ,pulse)]) S := by
  have : (σ m).IsOpenPosMeasure := ⟨fun _ => shell_open hm⟩
  have := (scalar_rapid m pulse).finite (σ m)
  have he : (Fock.data m).coefficient [(φ,pulse)] [(φ,pulse)] =
      charFun ((Shell.weighted (σ m) (scalar m pulse)).map (point m)) := by
    funext x
    change (Fock.data m).kernel [(φ,pulse)] [(φ,shiftTest x pulse)] = _
    rw [scalar_form,weighted_char (scalar_rapid m pulse).cont (point_cont m)]
    exact congrArg (gram _ (scalar m pulse)) (funext (scalar_shift _ _ _))
  rw [he,char_zero_iff hs]
  exact active_weight (scalar_rapid m pulse).cont (point_cont m) hs hk (heat_ne (point_future m k))

lemma trace_identity (m : ℝ) (x : FreeScalar.Pair) :
    Polarization.trace (FreeScalar.vertex m x.1 x.2) = ↑(4*m^2 + 2*FreeScalar.product m x.1 x.2 : ℝ) := by
  simp [Polarization.trace,FreeScalar.vertex,Polarization.sign,Polarization.metric,
    FreeScalar.product,Pairing.dot,FreeScalar.line,Fin.sum_univ_four]
  ring

lemma active_vertex (hm : 0 < m) (x : FreeScalar.Pair) :
    ∃ i : Ix, FreeScalar.vertex m x.1 x.2 i i ≠ 0 := by
  by_contra! hz
  have he := trace_identity m x
  simp only [Polarization.trace,hz,mul_zero,Finset.sum_const_zero,
    eq_comm (a := (0:ℂ)),Complex.ofReal_eq_zero] at he
  have hp := pair_floor hm x
  rw [square_two,FreeScalar.rest] at hp
  nlinarith

theorem active_two (hm : 0 < m) (hs : IsOpen S) (x : FreeScalar.Pair) (hx : two m x ∈ S) :
    ∃ i : Ix, ¬ SpectralZero ((Fock.data m).coefficient [(T i i,pulse)] [(T i i,pulse)]) S := by
  obtain ⟨i,hi⟩ := active_vertex hm x
  refine ⟨i,?_⟩
  have : (σ m).IsOpenPosMeasure := ⟨fun _ => shell_open hm⟩
  have := (mode_rapid m i i pulse).finite ((σ m).prod (σ m))
  have he : (Fock.data m).coefficient [(T i i,pulse)] [(T i i,pulse)] =
      charFun ((Shell.weighted ((σ m).prod (σ m)) (vertexMode m i i pulse)).map (two m)) := by
    funext a
    change (Fock.data m).kernel [(T i i,pulse)] [(T i i,shiftTest a pulse)] = _
    rw [tensor_form,weighted_char (mode_rapid m i i pulse).cont (two_cont m)]
    exact congrArg (gram _ (vertexMode m i i pulse)) (funext (mode_shift _ _ _ _ _))
  rw [he,char_zero_iff hs]
  exact active_weight (mode_rapid m i i pulse).cont (two_cont m) hs hx
    (mul_ne_zero (mul_ne_zero (heat_ne (two_future hm x)) hi)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))))

theorem active_vacuum (m : ℝ) (hs : IsOpen S) (h : (0:H4) ∈ S) :
    ¬ SpectralZero ((Fock.data m).coefficient [] []) S := by
  have he : (Fock.data m).coefficient [] [] = charFun (Measure.dirac 0) := by
    funext x
    change (1:ℂ) = ∫ p, wave x p ∂Measure.dirac 0
    rw [integral_dirac,wave_origin]
  rw [he,char_zero_iff hs,Measure.dirac_apply' _ hs.measurableSet,indicator_of_mem h]
  exact one_ne_zero

end SpinGap.Pilot.Dynamics
