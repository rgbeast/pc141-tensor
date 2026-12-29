module

public import ReehOne

@[expose] public section

/-! A finite constant-coefficient field equation can be checked
on the vacuum using one scalar two-point test. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
def equation (a : I → L) (D : I → SpaceTest →L[ℂ] SpaceTest) (g : SpaceTest) (i : I) :
    Words L := [(a i,D i g)]

def output (V : Cyclic W.kernel E) (a : I → L) (D : I → SpaceTest →L[ℂ] SpaceTest)
    (c : I → ℂ) : SpaceTest →L[ℂ] E :=
  ∑ i, c i • (vectorSlot V [] [] (a i)).comp (D i)

variable (a : I → L) (D : I → SpaceTest →L[ℂ] SpaceTest)

omit [CompleteSpace E] in
lemma output_apply (V : Cyclic W.kernel E) (c : I → ℂ) (g : SpaceTest) :
    output V a D c g = vector V (equation a D g) c := by
  rw [output,sum_apply]
  rfl

omit [CompleteSpace E] in
lemma equation_shift (s : WordSystem M V) (c : I → ℂ)
    (h : ∀ i x g, D i (shiftTest x g) = shiftTest x (D i g)) (x : H4) (g : SpaceTest) :
    output V a D c (shiftTest x g) = M.shift x (output V a D c g) := by
  simp only [output_apply,vector,map_sum,_root_.map_smul,s.translate]
  simp [equation,h,shiftWord]

omit [CompleteSpace E] in
lemma as_spectrum (s : WordSystem M V) : Spectrum M V := ⟨s.translate,s.forward⟩

theorem field_equation (s : WordSystem M V) (hf : WaveTest U f)
    (h : ∀ i x g, D i (shiftTest x g) = shiftTest x (D i g))
    (hc : ∀ i (g : SpaceTest), HasCompactSupport ⇑g → HasCompactSupport ⇑(D i g)) :
    squareTest W (equation a D f) c = 0 ↔
      ∀ g : SpaceTest, HasCompactSupport ⇑g → ∀ l r : Words L,
        (∑ i, c i * W.W (l ++ (a i,D i g)::r)) = 0 := by
  have hp (g : SpaceTest) (hg : HasCompactSupport ⇑g) (i : I) :
      Compact (equation a D g i) := by
    rw [equation,compact_cons]
    exact ⟨hc i g hg,by simp [Compact]⟩
  constructor
  · intro he g hg l r
    have hv : output V a D c f = 0 := (output_apply a D V c f).trans ((square_iff V).mp he)
    have hu := one_global s hf _ (equation_shift a D s c h) hv g
    rw [output_apply] at hu
    simpa only [matrix,equation,List.append_assoc,List.cons_append,List.nil_append] using!
      (as_spectrum s).separating s.locality (hp g hg) hu l r
  · intro he
    apply ((as_spectrum s).square_test s.locality (hp f hf.inside.1)).mpr
    intro l r
    simpa only [matrix,equation,List.append_assoc,List.cons_append,List.nil_append] using!
      he f hf.inside.1 l r

end SpinGap.Pilot.Reeh
