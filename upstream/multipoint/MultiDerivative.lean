module

public import MultiDamping

@[expose] public section

/-! Moving the middle event differentiates by the physical momentum transfer. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Wightman.System (wickPair)
open TensorWightman.QFT.Wightman.System (prepend)
open Residual (Form packet)
variable {n m : ℕ}

def headEnergy (s : ℝ) (u v q p r : Four) :=
  conj (freq (fromLeftGap s q u) p) + freq (fromRightGap s q v) r

def moved (s : ℝ) (x : Points (n+1)) (y : Points (m+1)) (q : Four) :=
  energyPair (leftList s x q) (rightList s y q)

lemma moved_split (s : ℝ) (x : Points (n+1)) (y : Points (m+1)) (q : Four)
    (p : Sides (n+1) (m+1)) :
    moved s x y q p = headEnergy s (x 0) (y 0) q (p.1 0) (p.2 0) +
      energyPair (Fin.tail x) (Fin.tail y) (Fin.tail p.1,Fin.tail p.2) := by
  rw [moved,pair_eval,energy_split (leftList _ _ _),energy_split (rightList _ _ _)]
  simp only [pair_eval,headEnergy,map_add,leftList,rightList,prepend,Fin.cons_zero,Fin.tail_cons]
  ring

lemma head_move (s : ℝ) (u v q p r w : Four) (t : ℝ) :
    headEnergy s u v (q + t • w) p r = headEnergy s u v q p r + (t : ℂ) * freq w (p-r) := by
  simp [headEnergy,fromLeftGap,fromRightGap,freq_formula,Pairing.dot]
  ring

lemma moved_line (s : ℝ) (x : Points (n+1)) (y : Points (m+1)) (q w : Four) (t : ℝ) :
    moved s x y (q + t • w) =
      Residual.line (moved s x y q) ((freq w).comp (transfer _ _)) t := by
  apply ContinuousLinearMap.ext
  intro p
  have ht : transfer (n+1) (m+1) p = p.1 0 - p.2 0 := by
    change total _ _ - total _ _ = _
    rw [total_first,total_first]
    rfl
  rw [moved_split,head_move,Residual.line,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,ht,moved_split,smul_eq_mul]
  ring

def atOrigin (s : ℝ) (x : Points (n+1)) (y : Points (m+1)) (q : Four) :=
  wickPair (leftList s x q) (rightList s y q)

def joinedPacket (s : ℝ) (x : Points (n+1)) (y : Points (m+1)) (q : Four) :=
  packet (chamberMom (n+1) (m+1)) (moved s x y q)

variable {x : Points (n+1)} {y : Points (m+1)} {s : ℝ} {q : Four}

lemma on_packet (T : Kernel (n+1) (m+1))
    (hx : x ∈ positive (n+1)) (hy : y ∈ positive (m+1))
    (hs : 2 ≤ s) (hq : |q.1| < 1) (w : Four) :
    Curl.dir w (fun r => T (joinedPacket s x y r)) q =
      T ((multMiddle _ _ (freq w)).L (joinedPacket s x y q)) := by
  obtain ⟨hl,hr⟩ := positive_lists hx hy hs hq
  have hz : (↑(0 : ℝ) : ℂ) ∈ Residual.domain (chamberMom (n+1) (m+1))
      (moved s x y q) ((freq w).comp (transfer _ _)) := by
    rw [Residual.domain,mem_preimage,← moved_line,zero_smul,add_zero]
    exact pair_damping hl hr
  have hd := (Residual.line_analytic T _ hz).differentiableAt.hasDerivAt.comp_ofReal.deriv
  rw [Pilot.Joint.line_deriv T hz] at hd
  simp only [Curl.dir,joinedPacket,moved_line]
  rw [hd,← moved_line,zero_smul,add_zero]
  rfl

lemma on_wick {T : Kernel (n+1) (m+1)} (hT : Carriers.OnCompact (chamberMom (n+1) (m+1)) T)
    (hx : x ∈ positive (n+1)) (hy : y ∈ positive (m+1))
    (hs : 2 ≤ s) (hq : |q.1| < 1) (w : Four) :
    Curl.dir w (fun r => T (atOrigin s x y r)) q =
      T ((multMiddle _ _ (freq w)).L (atOrigin s x y q)) := by
  have he : (fun r => T (atOrigin s x y r)) =ᶠ[𝓝 q] fun r => T (joinedPacket s x y r) := by
    have ho : IsOpen {z : Four | |z.1| < 1} := isOpen_lt continuous_fst.abs continuous_const
    filter_upwards [ho.eventually_mem hq] with z hz
    obtain ⟨hl,hr⟩ := positive_lists hx hy hs hz
    exact wick_kernel hT hl hr
  rw [Curl.local_dir _ he,on_packet T hx hy hs hq]
  obtain ⟨hl,hr⟩ := positive_lists hx hy hs hq
  apply germ_eq hT (chamber_closed _ _)
  intro p hp
  filter_upwards [Residual.packet_near (pair_damping hl hr) hp,pair_germ hl hr hp] with z hz hz'
  exact congrArg (· * _) (hz.trans hz'.symm)

end SpinGap.Pilot.Multi
