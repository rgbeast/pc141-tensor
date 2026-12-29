module

public import CovarianceLabels

@[expose] public section

/-! The label map respects the conjugation and the prescribed real
boost law for the stress tensor. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g h : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}
open Null (U entry U_entry entry_smul entry_add)

lemma adj_generator (g : Last.Proper) (i : Channel) : Fock.adj (generator g i) = generator g i := by
  rcases i with _|⟨i,j⟩
  · exact adj_basis none
  simp only [generator,complex_blend,map_sum,map_smulₛₗ,Complex.conj_ofReal,T,adj_basis]

lemma transform_adj (g : Last.Proper) (c : Label) :
    transform g (Fock.adj c) = Fock.adj (transform g c) := by
  change (∑ i, Fock.adj c i • generator g i) = Fock.adj (∑ i, c i • generator g i)
  simp only [map_sum,map_smulₛₗ,adj_at,adj_generator]

lemma linear_boost (b : Space3) (p : Four) :
    linear (Frame.boostAt b).lin p = Pilot.boost b p :=
  DFunLike.congr_fun (Frame.linear_boost b) p

lemma boost_tensor (b : Space3) (i j : Ix) :
    labels.onLabel (Frame.boostAt b) (T i j) =
      ∑ k, ∑ l, (↑(entry (Pilot.boost b (U i)) k * entry (Pilot.boost b (U j)) l) : ℂ) • T k l := by
  change transform (Frame.boostAt b).lin (T i j) = _
  rw [transform_tensor,linear_boost,linear_boost,complex_blend]

def current (m : ℝ) : Reeh.Current (Fock.data m) labels where
  T := T
  real := fun _ _ => adj_basis _
  boostLaw := boost_tensor

end SpinGap.Pilot.Covariance
