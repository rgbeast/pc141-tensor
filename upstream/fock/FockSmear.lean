module

public import FockFields
public import FockBaire

@[expose] public section

/-! Each value of a smeared field on a finite-particle input is a
distribution. This holds for arbitrary fixed incoming wave functions. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

open FreeScalar
open Reeh (response)
open Corr (SpaceTest)
open Flux (Ix)
variable {f g : SpaceTest} {i j : Ix}

lemma emit_slot {P : SpaceTest → Kernel}
    (h : ∀ k l, Slot (fun f => P f k l)) (l : Momenta) :
    Slot (fun f => emit (P f) l) := by
  induction l generalizing P with
  | nil => exact Slot.zero
  | cons k l ih =>
    simp only [emit_cons]
    exact (h k l).plus (ih (P := fun f j r => P f j (k::r)) (fun j r => h j (k::r)))

lemma absorb_slot {P : SpaceTest → Kernel} (m : ℝ)
    (h : ∀ k l, Slot (fun f => P f k l)) (hp : ∀ f, Fast (P f)) (l : Momenta) :
    Slot (fun f => absorb m (P f) l) :=
  Slot.integral (F := fun f k => P f k l) (fun k => h k l)
    (fun f => ((hp f).fixed l).integrable _)

lemma field_slot (m : ℝ) (hu : Good u) (l : Momenta) :
    Slot (fun f => field m f u l) := by
  unfold field create destroy
  apply Slot.plus
  · exact emit_slot (P := fun f k r => scalar m f k * u r)
      (fun k r => (Slot.of_map (response (point m k))).right _) l
  · exact absorb_slot m (P := fun f k r => negative m f k * u (k::r))
      (fun k r => (Slot.of_map (response (-(point m k)))).right _)
      (fun f => destroy_fast (negative_rapid m f).growth hu.quick) l

lemma pair_slot (m : ℝ) (i j : Ix) (u : State) (l : Momenta) :
    Slot (fun f => createPair (outgoing m i j f) u l) := by
  unfold createPair
  apply emit_slot
  intro k r
  unfold create
  apply emit_slot
  intro p s
  exact ((Slot.of_map (response (two m (k,p)))).right _).right _

lemma in_slot (m : ℝ) (i j : Ix) (hu : Good u) (l : Momenta) :
    Slot (fun f => destroyPair m (incoming m i j f) u l) := by
  unfold destroyPair
  apply absorb_slot
  · intro k r
    unfold destroy
    apply absorb_slot
    · intro p s
      exact ((Slot.of_map (response (-(two m (k,p))))).right _).right _
    · exact fun f => destroy_fast (row_rapid (incoming_rapid m i j f) k).growth (hu.head k).quick
  · exact fun f => pair_in_fast m (incoming_rapid m i j f).growth hu.quick

lemma scatter_slot (m : ℝ) (i j : Ix) (hu : Good u) (l : Momenta) :
    Slot (fun f => exchange m (scatter m i j f) u l) := by
  unfold exchange
  apply emit_slot
  intro k r
  exact Slot.integral (μ := σ m) (F := fun f p => scatter m i j f (k,p) * u (p::r))
    (fun p => ((Slot.of_map (response (transfer m (k,p)))).right _).right _)
    (fun f => (scatter_mixed m i j f).integrable m hu.quick r k)

theorem tensor_slot (m : ℝ) (i j : Ix) (hu : Good u) (l : Momenta) :
    Slot (fun f => tensor m i j f u l) :=
  (((pair_slot m i j u l).left _).plus ((in_slot m i j hu l).left _)).plus
    (scatter_slot m i j hu l)

theorem bracket_slot (m : ℝ) (hu : Good u) {z : SpaceTest → State}
    (hz : ∀ f, Quick (z f)) (hs : ∀ l, Slot (fun f => z f l)) :
    Slot (fun f => bracket m u (z f)) := by
  obtain ⟨N,hN⟩ := hu.short
  have he (f) : bracket m u (z f) = ∑ n ∈ Finset.range (N+1), part m u (z f) n := by
    apply tsum_eq_sum
    intro n hn
    rw [Finset.mem_range] at hn
    exact part_null _ _ fun l hl => hN l (by omega)
  simp_rw [he]
  apply Slot.sum
  intro n
  simp only [part,div_eq_mul_inv]
  apply Slot.right
  exact Slot.integral (F := fun f x => conj (u (List.ofFn x)) * z f (List.ofFn x))
    (fun x => (hs _).left _) (fun f => (hu.quick n).cross (hz f n) (sector m n))

end SpinGap.Pilot.Fock
