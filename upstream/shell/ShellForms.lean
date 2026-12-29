module

public import ShellGram
public import ShellEdge

@[expose] public section

/-! The two separate Gram kernels of a massive scalar and its Wick
stress tensor. The two-particle sector has the symmetric normalization. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}

def scalar (m : ℝ) (f : SpaceTest) (k : Space3) := response (point m k) f

def vertexMode (m : ℝ) (i j : Ix) (f : SpaceTest) (x : Pair) :=
  response (two m x) f * vertex m x.1 x.2 i j * (↑(Real.sqrt 2) : ℂ)⁻¹

def ScalarForm (W : Functionals L) (m : ℝ) (B : L) :=
  ∀ f g : SpaceTest, W.kernel [(B,f)] [(B,g)] =
    gram (shell m) (scalar m f) (scalar m g)

def TensorForm (W : Functionals L) (m : ℝ) (T : Ix → Ix → L) :=
  ∀ i j k l : Ix, ∀ f g : SpaceTest, W.kernel [(T i j,f)] [(T k l,g)] =
    gram ((shell m).prod (shell m)) (vertexMode m i j f) (vertexMode m k l g)

lemma scalar_rapid (m : ℝ) (f : SpaceTest) : Rapid (scalar m f) := point_rapid m f

lemma mode_rapid (m : ℝ) (i j : Ix) (f : SpaceTest) : Rapid (vertexMode m i j f) :=
  ((two_rapid m f).times (vertex_growth m i j)).times (Growth.const _)

lemma scalar_shift (m : ℝ) (f : SpaceTest) (a : H4) (k : Space3) :
    scalar m (shiftTest a f) k = Last.wave a (point m k) * scalar m f k := response_shift _ _ _

lemma mode_shift (m : ℝ) (i j : Ix) (f : SpaceTest) (a : H4) (x : Pair) :
    vertexMode m i j (shiftTest a f) x =
      Last.wave a (two m x) * vertexMode m i j f x := by
  simp only [vertexMode,response_shift,mul_assoc]

lemma scalar_at_rest (hm : 0 < m) (hf : scalar m f 0 ≠ 0) :
    AtRest (weighted (shell m) (scalar m f)) := by
  intro U hu h0
  have hc := (scalar_rapid m f).cont
  rw [ne_eq,weighted,withDensity_apply _ hu.measurableSet,
    setLIntegral_eq_zero_iff hu.measurableSet (hc.norm.fun_pow 2).measurable.ennreal_ofReal,ae_iff]
  intro hz
  apply shell_open hm (hu.inter (isOpen_ne_fun hc continuous_const)) ⟨0,h0,hf⟩
  apply measure_mono_null _ hz
  intro k hk h
  exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hk.2) 2)).ne' (h hk.1)

theorem ScalarForm.particle (s : ScalarForm W m B) (hm : 0 < m) (hf : scalar m f 0 ≠ 0) :
    Particle W m [(B,f)] := by
  refine ⟨_,(scalar_rapid m f).finite (shell m),scalar_at_rest hm hf,?_⟩
  funext a
  change W.kernel [(B,f)] [(B,shiftTest a f)] = _
  rw [s,weighted_char (scalar_rapid m f).cont (point_cont m)]
  simp only [show scalar m (shiftTest a f) =
    fun k => Last.wave a (point m k) * scalar m f k from funext (scalar_shift _ _ _)]

theorem ScalarForm.heat (s : ScalarForm W m B) (hm : 0 < m) :
    Particle W m [(B,TensorWightman.QFT.Wightman.System.smear Pilot.heat)] := by
  apply s.particle hm
  rw [scalar,response_heat (point_future m _)]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem ScalarForm.local_test (s : ScalarForm W m B) (hm : 0 < m)
    {U : Set H4} (hf : WaveTest U f) : Particle W m [(B,f)] := by
  apply s.particle hm
  intro hz
  have h := hf.positive (point m 0)
  change response (point m 0) f = 0 at hz
  rw [hz,Complex.zero_re] at h
  exact (lt_irrefl _ h)

end SpinGap.Pilot.Shell
