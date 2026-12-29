module

public import MultiFlagValue
public import MultiWord

@[expose] public section

/-! The time-channel curl acts on each block by the Fourier derivative and trace subtraction. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)


variable (u : Fin (n+1) → Args r)
def raw (j k : Ix) : Multi.Blocks (n+1) (n+1) :=
  W.flagged (M.label ∘ u) (M.label (J.put (stressArg j k))) (M.label ∘ u)

def timeJet : Jet (Multi.Blocks (n+1) (n+1)) :=
  fun i j k => Multi.pre (multMiddle _ _ (freq (Flux.axis i))) (J.raw u j k)

def curlBlocks : Jet (Multi.Blocks (n+1) (n+1)) := adjust (J.timeJet u)

lemma raw_admits (hw : W.Fixed) (j k : Ix) : Admits A.input.R d.o (J.raw u j k) :=
  System.flagged_admits A hw _ _ _

lemma curl_admits (hw : W.Fixed) (i j k : Ix) : Admits A.input.R d.o (J.curlBlocks u i j k) :=
  admits_adjust (J.timeJet u) (fun _ j k => (J.raw_admits u hw j k).pre _) i j k

variable (φ : Smear (n+1)) (y z : Window φ) (b c : Bool) {s : ℝ} {q : Four}

def projectionWeight (M : Multiplet W r) (u : Fin (n+1) → Args r) :=
  conj (pick b (M.evaluate (gapWord φ u y))) * pick c (M.evaluate (gapWord φ u z))

lemma slab_off {Y : Type} {P : Y → Config r} (hp : ∀ y, Upper (P y))
    (hs : 2 ≤ s) (hq : |q.1| < 1) : q ∉ locus (pairs P s) := by
  intro h
  rw [abs_lt] at hq
  rcases apart_pairs hp h with ha | ha <;> linarith

lemma raw_reading (hw : W.Fixed) (hs : 2 ≤ s) (hq : |q.1| < 1) (j k : Ix) :
    J.raw u j k b c (atOrigin s y.val z.val q) =
    projectionWeight φ y z b c M u *
      J.component (pairs (gapWord φ u) s ((y,b),(z,c))) j k q := by
  have h := M.flag_moved hw u (J.put (stressArg j k)) u
    (word_delta φ y) (word_delta φ z) b c hs hq
  simp only [events,delta_inv] at h
  exact h

lemma scaled_dg {f : Four → ℂ} (hf : DifferentiableAt ℝ f q) (a : ℂ) (i : Ix) :
    Flux.dg i (fun x => a * f x) q = a * Flux.dg i f q := by
  rw [Flux.dg,(hf.hasFDerivAt.const_mul a).fderiv]
  rfl

lemma time_derivative (hw : W.Fixed) (hs : 2 ≤ s) (hq : |q.1| < 1) (i j k : Ix) :
    J.timeJet u i j k b c (atOrigin s y.val z.val q) =
    projectionWeight φ y z b c M u *
      Flux.dg i (J.component (pairs (gapWord φ u) s ((y,b),(z,c))) j k) q := by
  let F := pairs (gapWord φ u) s ((y,b),(z,c))
  let a := projectionWeight φ y z b c M u
  have hd : DifferentiableAt ℝ (J.component F j k) q :=
    (J.component_analytic hw (simple_pairs (word_upper φ u) (by linarith : 0 ≤ s) _)
      j k q (off_locus _ (slab_off (word_upper φ u) hs hq) _)).differentiableAt
  have he : (fun x => J.raw u j k b c (atOrigin s y.val z.val x)) =ᶠ[𝓝 q]
      fun x => a * J.component F j k x := by
    have ho : IsOpen {x : Four | |x.1| < 1} := isOpen_lt continuous_fst.abs continuous_const
    filter_upwards [ho.eventually_mem hq] with x hx
    exact J.raw_reading u φ y z b c hw hs hx j k
  have h := on_wick ((J.raw_admits u hw j k).support b c) (φ.inside y.property)
    (φ.inside z.property) hs hq (Flux.axis i)
  rw [Curl.local_dir _ he,axis_U,← frame_diff (hd.const_mul a),scaled_dg hd] at h
  rw [← axis_U] at h
  exact h.symm

def blockValue {l m : ℕ} (b c : Bool) (f : Multi.Joint l m) :
    Multi.Blocks l m →ₗ[ℂ] ℂ where
  toFun K := K b c f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem curl_reading (hw : W.Fixed) (hs : 2 ≤ s) (hq : |q.1| < 1) (i j k : Ix) :
    J.curlBlocks u i j k b c (atOrigin s y.val z.val q) =
    projectionWeight φ y z b c M u *
      stressCurl (J.component (pairs (gapWord φ u) s ((y,b),(z,c)))) i j k q := by
  let e := blockValue b c (atOrigin s y.val z.val q)
  let m := LinearMap.mul ℂ ℂ (projectionWeight φ y z b c M u)
  let F := pairs (gapWord φ u) s ((y,b),(z,c))
  change e (adjust (J.timeJet u) i j k) = m (adjust (stressJet (J.component F) q) i j k)
  rw [map_adjust,map_adjust]
  refine congrArg (fun t => adjust t i j k) ?_
  funext i j k
  exact J.time_derivative u φ y z b c hw hs hq i j k

end SpinGap.Pilot.Wightman.Multiplet.Contains
