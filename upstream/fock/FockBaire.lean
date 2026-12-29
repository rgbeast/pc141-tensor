module

public import FockSlot
public import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded

@[expose] public section

/-! A weak integral of point evaluations is a distribution whenever
every test gives an absolutely convergent integral. The argument does not
require a single majorant for all Schwartz functions. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Corr (SpaceTest)
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p q : SpaceTest → ℂ} {F : SpaceTest → X → ℂ}

lemma bounded_linear (D : SpaceTest →ₗ[ℂ] ℂ) {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ f in 𝓝 (0 : SpaceTest), ‖D f‖ ≤ C) : Continuous D := by
  let V := {f | ‖D f‖ ≤ C}
  have hb : Bornology.IsVonNBounded ℂ (D '' V) := by
    apply (NormedSpace.isVonNBounded_ball ℂ ℂ (2*C)).subset
    rintro _ ⟨f,hf,rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hf (by linarith)
  exact (D.clmOfExistsBoundedImage ⟨V,h,hb⟩).continuous

theorem Slot.integral (h : ∀ x, Slot (fun f => F f x)) (hi : ∀ f, Integrable (F f) μ) :
    Slot (fun f => ∫ x, F f x ∂μ) := by
  let D : SpaceTest →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, F f x ∂μ
      map_add' := by
        intro f g
        rw [← integral_add (hi f) (hi g)]
        exact integral_congr_ae (ae_of_all _ fun x => (h x).add f g)
      map_smul' := by
        intro c f
        change _ = c * ∫ x, F f x ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => (h x).scale c f) }
  refine ⟨D.map_add,D.map_smul,?_⟩
  let : BaireSpace SpaceTest := Schwartz.baire
  let S (n : ℕ) := {f | (∫ x, ‖F f x‖ ∂μ) ≤ (n:ℝ)}
  have hu : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨n,hn⟩ := exists_nat_gt (∫ x, ‖F f x‖ ∂μ)
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  obtain ⟨n,p,hp⟩ := nonempty_interior_of_iUnion_of_closed (closed_norm h hi) hu
  have hb (g) (hg : g ∈ S n) : ‖D g‖ ≤ n := (norm_integral_le_integral_norm _).trans hg
  apply bounded_linear D (show 0 < (2:ℝ)*n+1 by positivity)
  have ht : Tendsto (fun g => g+p) (𝓝 0) (𝓝 p) := by
    simpa using! (tendsto_id (x := 𝓝 (0:SpaceTest))).add (tendsto_const_nhds (x := p))
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hp)] with g hg
  have he : D g = D (g+p) - D p := by simp
  rw [he]
  exact (norm_sub_le _ _).trans
    ((add_le_add (hb _ hg) (hb p (interior_subset hp))).trans (by linarith))

end SpinGap.Pilot.Fock
