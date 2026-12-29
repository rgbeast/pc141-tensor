module

public import CovarianceVertex
public import CovarianceTest

@[expose] public section

/-! Transformation formulas for the three two-line kernels. The tests
and the shell momenta transform in dual coordinates. -/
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

abbrev Slots := Ix × Ix
def coeff (g : Last.Proper) (i j : Ix) (d : Slots) : ℂ :=
  ↑(entry (linear g (U i)) d.1 * entry (linear g (U j)) d.2)

lemma blend_symbol (m s : ℝ) (g : Last.Proper) (k p : Space3) (i j : Ix) :
    (∑ d, coeff g i j d *
      symbol m s (four m (rotate m g k)) (four m (rotate m g p)) (U d.1) (U d.2)) =
        symbol m s (four m k) (four m p) (U i) (U j) := by
  rw [← symbol_frame m s g k p (U i) (U j)]
  let P := symbol m s (four m (rotate m g k)) (four m (rotate m g p))
  have he := bilinear_of_axes P (linear g (U i)) (linear g (U j))
  rw [complex_blend] at he
  rw [Fintype.sum_prod_type]
  exact he

lemma blend_vertex (m : ℝ) (g : Last.Proper) (k p : Space3) (i j : Ix) :
    (∑ d, coeff g i j d * FreeScalar.vertex m (rotate m g k) (rotate m g p) d.1 d.2) =
      FreeScalar.vertex m k p i j := by
  simpa only [symbol_out] using! blend_symbol m 1 g k p i j

lemma blend_cross (m : ℝ) (g : Last.Proper) (k p : Space3) (i j : Ix) :
    (∑ d, coeff g i j d * crossing m d.1 d.2 (rotate m g k,rotate m g p)) =
      crossing m i j (k,p) := by
  simpa only [symbol_cross] using! blend_symbol m (-1) g k p i j

abbrev test (g : Last.Proper) (f : SpaceTest) := (frameOf g).onTest f

variable (m : ℝ) (g : Last.Proper) (i j : Ix) (f : SpaceTest) (k p : Space3)

theorem transform_outgoing :
    (∑ d, coeff g i j d * outgoing m d.1 d.2 (test g f) (rotate m g k,rotate m g p)) =
    outgoing m i j f (k,p) := by
  simp only [outgoing,← dual_pair,test,response_frame,mul_left_comm (coeff _ _ _ _)
    (Reeh.response _ _),← Finset.mul_sum,blend_vertex]

theorem transform_incoming :
    (∑ d, coeff g i j d * incoming m d.1 d.2 (test g f) (rotate m g k,rotate m g p)) =
    incoming m i j f (k,p) := by
  simp only [incoming,← dual_pair,← map_neg,test,response_frame,mul_left_comm (coeff _ _ _ _)
    (Reeh.response _ _),← Finset.mul_sum,blend_vertex]

theorem transform_scatter :
    (∑ d, coeff g i j d * scatter m d.1 d.2 (test g f) (rotate m g k,rotate m g p)) =
    scatter m i j f (k,p) := by
  simp only [scatter,← dual_transfer,test,response_frame,mul_left_comm (coeff _ _ _ _)
    (Reeh.response _ _),← Finset.mul_sum,blend_cross]

end SpinGap.Pilot.Covariance
