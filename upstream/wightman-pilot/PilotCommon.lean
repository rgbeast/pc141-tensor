module

public import PilotReflect

@[expose] public section

/-! Both tests use one set of operator components and one translation
representation. The exact spin probes use the same amplitudes as the
Schwinger function, without an identification up to normalization. -/

open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate Matrix
noncomputable section
namespace SpinGap.Pilot.Stress
open Profile Flux Polarization
open Modulation (Test)
open Corr (Operators)
open Fields (Index Args basis)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E}
abbrev System (s : Spectral E) := Operators s (Index rank)
def label (a b : Ix) : Index rank := ⟨(),![a,b]⟩
variable (O : System s)
def D : Source.Stress E := fun a b => O.momentum (label a b)

def symmetric := ∀ a b, D O a b = D O b a
def conserved := ∀ b f, (∑ a, (sign a : ℂ) • D O a b (Source.times a f)) = 0

def kernel := O.vectors.kernel

lemma laws (hs : symmetric O) (hc : conserved O) : Source.Laws s.A (D O) :=
  ⟨fun a b => O.momentum_cov (label a b),hs,hc⟩

def source (hs : symmetric O) (hc : conserved O) (hl : Source.NullRelation s.P (D O)) :
    StressInput s := ⟨D O,laws O hs hc,hl⟩

theorem common (hs : symmetric O) (hc : conserved O) (hl : Source.NullRelation s.P (D O))
    (a b i j : Ix) (f : Tube.RawTest 1) :
    let R := (source O hs hc hl).R
    kernel O (label a b) (label i j) f =
      ∫ x, f (Corr.down (R.momentum x)) * ⟪R.t x a b,R.t x i j⟫_ℂ ∂R.μ := by
  dsimp only
  simp only [StressInput.R]
  apply integral_congr_ae
  filter_upwards with x
  erw [Source.momentum]
  rfl

theorem euclidean (h : O.Tensorial) (i j : Args rank) :
    AnalyticOnNhd ℝ (fun q => Fields.euclid (kernel O) q i j) {q : Four | q ≠ 0} :=
  (O.inputs h).joint i j

theorem holomorphic (h : O.Tensorial) (v : Space3) (i j : Args rank) :
    AnalyticOnNhd ℂ (fun z => Fields.S (kernel O) v z i j) (Pair.slit v) :=
  (O.inputs h).analytic v i j

theorem axis_change (h : O.Tensorial) {q : Four} (hq : q ≠ 0) :
    block (kernel O) (Pair.rotate alongX (π/2) q) =
      !![block (kernel O) q 1 1, -block (kernel O) q 1 0;
        -block (kernel O) q 0 1, block (kernel O) q 0 0] ∧
    Tensor.timeSign * block (kernel O) (Pair.rotate alongX (π/2) q) =
      Tensor.act Tensor.J (Tensor.spaceSign * block (kernel O) q) :=
  ⟨quarter (O.inputs h) hq,reflected_quarter (O.inputs h) hq⟩

open Tensor (I2 Block)
lemma t_arg (i : I2) : Fields.T (Fields.adj (comp i)) = arg (Tensor.timeSign i) := by
  unfold Fields.T Fields.adj Fields.act comp arg
  congr 1
  funext k l
  change Fin 2 at k
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [embed,un,Fields.unitVec,Pol.T,Pol.E0,Pol.adj,Tensor.timeSign]
  ring

lemma x_arg (i : I2) :
    Fields.X alongX (Fields.adj (comp i)) = arg (Tensor.spaceSign i) := by
  unfold Fields.X Fields.adj Fields.act comp arg
  congr 1
  funext k l
  change Fin 2 at k
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [embed,un,Fields.unitVec,Pol.X,Pol.proj,Pol.E,Pol.adj,alongX,Tensor.spaceSign]
  ring

lemma row (W : Kernel) (q : Four) (M : Block) (i j : I2) :
    Fields.euclid W q (arg (M i)) (comp j) = (M * block W q) i j := by
  obtain ⟨U,g,f,hg,he⟩ := branch W q.2 q.1
  have hh : Fields.euclid W q =
      fun u v => Fields.polar U (Fields.act g u) (Fields.act g v) f :=
    funext fun u => funext (he u)
  simp only [block,hh,Matrix.mul_apply,Fin.sum_univ_two,matrix,Matrix.of_apply,Fields.polar_apply,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  erw [sum_weight hg (M i) a]
  ring

theorem time_gram {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1) (i j : I2) :
    (Tensor.timeSign * block (kernel O) (y - Corr.rt x)) i j =
      ⟪O.vectors.atTime x (comp i),O.vectors.atTime y (comp j)⟫_ℂ := by
  rw [← row,← t_arg]
  exact O.vectors.time hx hy _ _

theorem space_gram (h : O.Tensorial) {x y : Four} (hx : 0 < x.2.1) (hy : 0 < y.2.1)
    (i j : I2) :
    (Tensor.spaceSign * block (kernel O) (y - Corr.rx alongX x)) i j =
      ⟪O.vectors.atAxis alongX x (comp i),O.vectors.atAxis alongX y (comp j)⟫_ℂ := by
  rw [← row,← x_arg]
  apply O.vectors.spatial (O.inputs h) alongX
  · simpa [alongX,Pairing.dot] using! hx
  · simpa [alongX,Pairing.dot] using! hy

end SpinGap.Pilot.Stress
