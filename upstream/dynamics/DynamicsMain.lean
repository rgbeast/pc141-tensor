module

public import DynamicsMotion

@[expose] public section

/-! A single positive tempered functional with a prescribed full
spectrum, spin continuum and exact comparison coefficient. -/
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

open Wightman.FieldsOn

theorem realization (hm : 0 < m) :
    (Fock.data m).Excited ∧ ScalarForm (Fock.data m) m φ ∧ TensorForm (Fock.data m) m T ∧
    (∀ x l, (Fock.data m).W (shiftWord x l) = (Fock.data m).W l) ∧
    (∀ l, SpectralZero ((Fock.data m).coefficient l l) futureSetᶜ) ∧
    Cluster.SomeSequence (Fock.data m) ∧
    (∀ S : Set H4, IsOpen S →
      ((∀ l, SpectralZero ((Fock.data m).coefficient l l) S) ↔ Disjoint S (region m))) ∧
    Limits.Edges (Fock.data m) T m (2*m) ∧
    probeSupport (Fock.data m).W shiftTest T = Ici (2*m) ∧
    IsGreatest {r : ℝ | ∀ b : ℝ, 0 < b → ScalarThreshold (Fock.data m).W shiftTest T b →
      r*b ∈ Limits.cuts (Fock.data m)} (1/2) :=
  ⟨excited hm,scalar_form m,tensor_form m,invariant m,forward hm,sequence hm,
    fun _ => joint hm,edges hm,continuum hm,optimal hm⟩

end SpinGap.Pilot.Dynamics
