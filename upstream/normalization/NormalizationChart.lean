module

public import NormalizationDelta

@[expose] public section

/-! Resolve the spatial momentum in each branch by a translation or a
reflection. The second shell momentum is an affine function of the transfer. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
variable {C : ℝ} {F : Space3 → ℂ} {B : Pair → ℂ} {L : Pair → H4}

structure Chart (L : Pair → H4) where
  cont : Continuous L
  solve : Space3 → Space3 → Space3
  regular : Continuous (uncurry solve)
  cancels : ∀ k z, xyz (L (k,solve k z)) = z
  change : ∀ k (F : Space3 → ℂ), (∫ z, F (solve k z) ∂dx) = ∫ p, F p ∂dx

def outgoing (m : ℝ) : Chart (Shell.two m) where
  cont := two_cont m
  solve k z := z-k
  regular := continuous_snd.sub continuous_fst
  cancels k z := by
    change k + (z-k) = z
    abel
  change k F := integral_sub_right_eq_self F k

def incoming (m : ℝ) : Chart (fun z => -Shell.two m z) where
  cont := (two_cont m).neg
  solve k z := -k-z
  regular := continuous_fst.neg.sub continuous_snd
  cancels k z := by
    change -(k + (-k-z)) = z
    abel
  change k F := integral_sub_left_eq_self F dx (-k)

def mixed (m : ℝ) : Chart (Fock.transfer m) where
  cont := transfer_cont m
  solve k z := k-z
  regular := continuous_fst.sub continuous_snd
  cancels k z := by
    change k - (k-z) = z
    abel
  change k F := integral_sub_left_eq_self F dx k

variable (c : Chart L)

def slice (m : ℝ) (q : Window) (L : Pair → H4) (B : Pair → ℂ) (k p : Space3) :=
  (Shell.weight m p : ℂ) * B (k,p) * time q (L (k,p) 3)

def average (m : ℝ) (q : Window) (L : Pair → H4) (B : Pair → ℂ) (k : Space3) :=
  ∫ p, B (k,p) * response (L (k,p)) q.test ∂σ m

lemma Chart.average_eq (hm : 0 < m) (q : Window) (n : ℕ) (B : Pair → ℂ) (k : Space3) :
    average m (expand q n) L B k =
      sample q n (fun z => slice m q L B k (c.solve k z)) := by
  rw [average,Dynamics.shell_integral hm,← c.change k,sample]
  apply integral_congr_ae
  filter_upwards with z
  rw [response_window,c.cancels,slice]
  have he (x : ℝ) : time (expand q n) x = time q x := rfl
  rw [he]
  ring

end SpinGap.Pilot.Normalization
