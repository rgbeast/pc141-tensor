module

public import FockTransfer

@[expose] public section

/-! The mixed Wick vertex uses opposite signs on the two momenta.
On the diagonal its energy component is twice the squared energy. -/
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

def crossing (m : ℝ) (i j : Ix) (z : Pair) : ℂ :=
  ↑(Polarization.metric i j * (m^2 - FreeScalar.product m z.1 z.2) +
    line m z.1 i * line m z.2 j + line m z.2 i * line m z.1 j : ℝ)

lemma crossing_growth (m : ℝ) (i j : Ix) : Growth (crossing m i j) := by
  let l (a : Ix) := (line_growth m a).comp (continuous_fst (Y := Space3)) norm_fst_le
  let r (a : Ix) := (line_growth m a).comp (continuous_snd (X := Space3)) norm_snd_le
  have d := ((l 1).mul (r 1)).add ((l 2).mul (r 2))
  have h := ((l 0).mul (r 0)).sub (d.add ((l 3).mul (r 3)))
  unfold crossing
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  apply Growth.add _ ((r i).mul (l j))
  apply Growth.add _ ((l i).mul (r j))
  apply Growth.mul (Growth.const _)
  apply Growth.sub (Growth.const _) _
  simp only [FreeScalar.product,Pairing.dot,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  exact h

lemma crossing_diag (m : ℝ) (k : Space3) (i j : Ix) :
    crossing m i j (k,k) = 2 * ↑(line m k i) * ↑(line m k j) := by
  have he : FreeScalar.product m k k = m^2 := by
    unfold FreeScalar.product
    rw [← pow_two,energy_sq]
    exact add_sub_cancel_right _ _
  simp [crossing,he]
  ring

lemma crossing_swap (m : ℝ) (i j : Ix) (k l : Space3) :
    crossing m i j (k,l) = crossing m i j (l,k) := by
  simp [crossing,FreeScalar.product,Pairing.dot]
  ring

lemma vertex_swap (m : ℝ) (i j : Ix) (k l : Space3) :
    vertex m k l i j = vertex m l k i j := by
  simp [vertex,FreeScalar.product,Pairing.dot]
  ring

def outgoing (m : ℝ) (i j : Ix) (f : SpaceTest) (x : Pair) :=
  response (two m x) f * vertex m x.1 x.2 i j
def incoming (m : ℝ) (i j : Ix) (f : SpaceTest) (x : Pair) :=
  response (-(two m x)) f * vertex m x.1 x.2 i j
def scatter (m : ℝ) (i j : Ix) (f : SpaceTest) (x : Pair) :=
  response (transfer m x) f * crossing m i j x

lemma outgoing_rapid (m : ℝ) (i j : Ix) (f : SpaceTest) : Rapid (outgoing m i j f) :=
  (two_rapid m f).times (vertex_growth m i j)

lemma scatter_mixed (m : ℝ) (i j : Ix) (f : SpaceTest) : Mixed (scatter m i j f) :=
  Mixed.times (pulse_mixed m f) (crossing_growth m i j)

lemma outgoing_star (m : ℝ) (i j : Ix) (f : SpaceTest) :
    starPair (outgoing m i j f) = incoming m i j (Corr.adj f) := by
  funext x
  simp [starPair,outgoing,incoming,response_adj,vertex]

lemma incoming_star (m : ℝ) (i j : Ix) (f : SpaceTest) :
    starPair (incoming m i j f) = outgoing m i j (Corr.adj f) := by
  funext x
  simp [starPair,outgoing,incoming,response_adj,vertex]

lemma incoming_rapid (m : ℝ) (i j : Ix) (f : SpaceTest) : Rapid (incoming m i j f) := by
  have he := (outgoing_rapid m i j (Corr.adj f)).conjugate
  simpa only [outgoing,response_adj,map_mul,starRingEnd_self_apply,incoming,vertex,Complex.conj_ofReal]
    using! he

lemma scatter_star (m : ℝ) (i j : Ix) (f : SpaceTest) :
    reflected (scatter m i j f) = scatter m i j (Corr.adj f) := by
  funext x
  have he : conj (crossing m i j (x.2,x.1)) = crossing m i j x := by
    rw [crossing_swap]
    simp [crossing]
  simp only [reflected,scatter,response_adj,map_mul,he,transfer,neg_sub]

lemma outgoing_symm (m : ℝ) (i j : Ix) (f : SpaceTest) (k l : Space3) :
    outgoing m i j f (k,l) = outgoing m i j f (l,k) := by
  simp only [outgoing,two,vertex_swap m i j k l,add_comm (point m k)]

end SpinGap.Pilot.Fock
