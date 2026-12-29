module

public import DynamicsTerms

@[expose] public section

/-! Translation invariance of the entire joint functional and the
sector formula for mixed translation coefficients. -/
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

lemma channel_move (m : ℝ) (x : H4) (c : Channel) (f : SpaceTest) (u : Fock.State) :
    channel m c (shiftTest x f) (move m x u) = move m x (channel m c f u) := by
  rcases c with _|⟨i,j⟩
  · funext l
    simp only [channel,field,creation,annihilation,move,mul_add]
  · funext l
    simp only [channel,tensor,create_both,destroy_both,exchange_line,move]
    ring

lemma act_move (m : ℝ) (x : H4) (c : Label) (f : SpaceTest) (u : Fock.State) :
    act m c (shiftTest x f) (move m x u) = move m x (act m c f u) := by
  funext l
  simp only [act,channel_move,move,Finset.mul_sum,mul_left_comm]

theorem word_move (m : ℝ) (x : H4) (l : Words Label) :
    Fock.vector m (shiftWord x l) = move m x (Fock.vector m l) := by
  induction l with
  | nil => exact (vacuum_move m x).symm
  | cons p l ih =>
    obtain ⟨c,f⟩ := p
    rw [shift_cons,Fock.vector,Fock.vector,ih,act_move]

theorem invariant (m : ℝ) (x : H4) (l : Words Label) :
    (Fock.data m).W (shiftWord x l) = (Fock.data m).W l := by
  change Fock.vector m _ [] = Fock.vector m _ []
  rw [word_move,move,phase_nil,one_mul]

lemma bracket_move (m : ℝ) (x : H4) (u v : Fock.State) :
    bracket m (move m x u) (move m x v) = bracket m u v := by
  have h (l : Fock.Momenta) : conj (move m x u l) * move m x v l = conj (u l) * v l := by
    rw [move,move,map_mul,mul_mul_mul_comm,phase_product,one_mul]
  simp only [bracket,part,overlap,h]

theorem stationary (m : ℝ) : Limits.Stationary (Fock.data m) := by
  intro x p
  rw [gram_value,gram_value,word_move,bracket_move]

theorem coefficient_eq (m : ℝ) (l r : Words Label) (x : H4) :
    (Fock.data m).coefficient l r x = bracket m (Fock.vector m l) (move m x (Fock.vector m r)) := by
  rw [TensorWightman.QFT.Reconstruction.Functionals.coefficient,gram_value,word_move]

lemma bracket_finite (m : ℝ) (hu : Short u) :
    ∃ N : ℕ, ∀ v, bracket m u v = ∑ n ∈ Finset.range (N+1), part m u v n := by
  obtain ⟨N,hN⟩ := hu
  refine ⟨N,fun v => tsum_eq_sum fun n hn => part_null m v (fun l hl => hN l ?_)⟩
  rw [hl]
  exact Nat.lt_of_succ_le (not_lt.mp (fun hc => hn (Finset.mem_range.mpr hc)))

end SpinGap.Pilot.Dynamics
