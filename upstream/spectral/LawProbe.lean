module

public import LawSpectrum
public import WardResult
public import TensorWightman.Reconstruction

@[expose] public section

/-! The spin-two input can be stated using only four terms of the
stress two-point functions. No analytic continuation is used to form
this test. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open TensorWightman.QFT.Wightman.System (smear)
open Profile Tube
open Last Last.Bochner
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag : Type} {r : Tag → ℕ}

def pulse (i : Ix) : SpaceTest := smear (Source.times i Pilot.heat)

def pairRead (W : List (L × SpaceTest) → ℂ) (shift : H4 → SpaceTest → SpaceTest)
    (x : H4) (B C : L) (i j : Ix) :=
  W [(B,Corr.adj (pulse i)),(C,shift x (pulse j))]

/-- The diagonal translation coefficient of the stress probe,
written in terms of the scalar input before reconstruction. -/
def probeCoefficient (W : List (L × SpaceTest) → ℂ) (shift : H4 → SpaceTest → SpaceTest)
    (T : Ix → Ix → L) (x : H4) :=
  (pairRead W shift x (T 1 2) (T 1 2) 0 0 - pairRead W shift x (T 1 2) (T 0 2) 0 1) -
  (pairRead W shift x (T 0 2) (T 1 2) 1 0 - pairRead W shift x (T 0 2) (T 0 2) 1 1)

lemma CompactStress.pair_read (A : F.CompactStress) (x : H4) (i j k l m n : Ix) :
    ⟪(F.field (A.T i j) (pulse m) ⟨d.o.Ω,F.vacuum⟩ : E),
      d.M.shift x (F.field (A.T k l) (pulse n) ⟨d.o.Ω,F.vacuum⟩ : E)⟫_ℂ =
    pairRead F.vacuumWord F.translated x (A.T i j) (A.T k l) m n := by
  have hv : (⟨d.M.onStates (d.M.pureTranslation x) d.o.Ω,F.invariant _ F.vacuum⟩ : F.domain) =
      ⟨d.o.Ω,F.vacuum⟩ := Subtype.ext (F.fixes _)
  rw [TensorWightman.QFT.Last.Motion.shift,F.covariance,A.translation]
  simp only [hv]
  rw [F.adjoint,A.real]
  rfl

theorem CompactStress.probe_coefficient (A : F.CompactStress) :
    probeCoefficient F.vacuumWord F.translated A.T =
      (fun x => ⟪A.probe,d.M.shift x A.probe⟫_ℂ) := by
  funext x
  simp only [probe,← show ∀ i, pulse i = smear (Source.times i Pilot.heat) from
    fun _ => rfl,map_sub,inner_sub_left,inner_sub_right,A.pair_read]
  unfold probeCoefficient
  ring

end SpinGap.Pilot.Wightman.FieldsOn
