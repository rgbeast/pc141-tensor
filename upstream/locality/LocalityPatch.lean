module

public import LocalitySmear

@[expose] public section

/-! Every derivative of the shrinking smears stays inside the same
patch. Compactness of the second support gives a common open neighborhood. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Locality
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
open Wightman Causal
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Reeh (response response_apply response_bound response_continuous response_shift)
variable {B C : Pair → ℂ}
variable {c : Bool × Bool} {w y : Fock.State} {P Q : (Bool × Bool) → Pair → ℂ}
open ChargeBoundary (center center_small center_compact localBump)
variable {a b : Option Ix}

def Apart (x : H4) (g : SpaceTest) := ∀ y ∈ tsupport g, Last.square (x-y) < 0

lemma separate_symm (h : Separate f g) : Separate g f := by
  intro y hy x hx
  have he := h _ hx _ hy
  rw [← neg_sub]
  simpa only [Last.square_mom,map_neg,mink,Prod.fst_neg,Prod.snd_neg,neg_mul_neg,
    dot_neg'',Pairing.dot,neg_neg] using! he

lemma spike_compact (x : H4) (n : ℕ) (a : Option Ix) : HasCompactSupport ⇑(spike x n a) := by
  cases a with
  | none => exact Cluster.shift_compact x (center_compact n)
  | some i => exact Reeh.compact_partial i (Cluster.shift_compact x (center_compact n))

lemma spike_support (x : H4) (n : ℕ) (a : Option Ix) :
    tsupport (spike x n a) ⊆ tsupport (shiftTest x (center n)) := by
  cases a with
  | none => exact Subset.rfl
  | some i =>
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    apply support_fderiv_subset ℝ
    intro h
    apply hz
    change fderiv ℝ (shiftTest x (center n)) z (pos (Null.U i)) = 0
    rw [h]
    rfl

lemma apart_nhds (hg : HasCompactSupport ⇑g) (h : Apart x g) :
    {z : H4 | Apart (z+x) g} ∈ 𝓝 0 := by
  let U := {p : H4 × H4 | Last.square (p.1+x-p.2) < 0}
  have hc : Continuous (fun p : H4 × H4 => p.1+x-p.2) := by fun_prop
  have hh := FieldsOn.square_continuous.comp hc
  have ho : IsOpen U := isOpen_lt hh (continuous_const (y := (0:ℝ)))
  refine (show IsCompact (tsupport g) from hg).eventually_forall_of_forall_eventually
    (x₀ := (0 : H4)) (P := fun z y => Last.square (z + x - y) < 0) ?_
  intro y hy
  apply ho.mem_nhds
  change Last.square (0 + x - y) < 0
  rw [zero_add]
  exact h y hy

theorem spike_apart (hg : HasCompactSupport ⇑g) (h : Apart x g) :
    ∀ᶠ n in atTop, ∀ a, Separate (spike x n a) g := by
  filter_upwards [center_small (apart_nhds hg h)] with n hn
  intro a z hz
  have e : Apart (z-x+x) g := hn (Cluster.shift_support _ _ (spike_support x n a hz))
  rwa [sub_add_cancel] at e

end SpinGap.Pilot.Locality
