module

public import FockAdjoint

@[expose] public section

/-! A mixed kernel need decay only in momentum transfer. The incoming
wave function supplies the independent decrease in the second variable. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

def Mixed (K : FreeScalar.Pair → ℂ) :=
  ∀ (X : Type) [NormedAddCommGroup X] (g : Space3 × X → ℂ), Rapid g →
    Rapid (fun z : Space3 × (Space3 × X) => K (z.2.1,z.1) * g (z.1,z.2.2))

def reflected (K : FreeScalar.Pair → ℂ) (x : FreeScalar.Pair) := conj (K (x.2,x.1))

def exchange (m : ℝ) (K : FreeScalar.Pair → ℂ) (u : State) :=
  emit fun k => destroy m (row K k) u

theorem Mixed.fast (h : Mixed K) (m : ℝ) (hu : Quick u) :
    Fast (fun k => destroy m (row K k) u) :=
  fun n => integrate (h _ _ (hu.head n)) (σ m)

lemma Mixed.integrable (h : Mixed K) (m : ℝ) (hu : Quick u) (l : Momenta) (p : Space3) :
    Integrable (fun k => K (p,k) * u (k::l)) (σ m) := by
  have hx := slice (h _ _ (hu.head l.length)) (p,l.get)
  simp only [List.ofFn_get] at hx
  exact hx.integrable _

theorem Good.exchange (hu : Good u) (m : ℝ) (h : Mixed K) : Good (Fock.exchange m K u) := by
  obtain ⟨N,hN⟩ := hu.short
  refine ⟨(h.fast m hu.quick).emit,emit_symmetric (fun _ => destroy_symm _ _ hu.symm),N,?_⟩
  intro l hl
  apply emit_zero
  intro k r hr
  exact destroy_short m _ hN r (by omega)

lemma Mixed.weighted (h : Mixed K) (m : ℝ) (hu : Quick u) (hv : Quick v) (l : Momenta) :
    Integrable (fun z : FreeScalar.Pair => conj (u (z.1::l)) *
      (K z * v (z.2::l))) ((σ m).prod (σ m)) := by
  have he := h _ _ (hv.head l.length)
  have hp : Rapid (fun z : FreeScalar.Pair => K z * v (z.2::l)) := by
    have hc : Continuous (fun z : FreeScalar.Pair => (z.2,(z.1,l.get))) :=
      continuous_snd.prodMk (continuous_fst.prodMk continuous_const)
    have hl (z : FreeScalar.Pair) : ‖z‖ ≤ ‖(z.2,(z.1,l.get))‖ := by
      simp only [Prod.norm_def]
      exact max_le ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
    simpa only [List.ofFn_get] using! compose he hc hl
  have hq := hp.times ((hu.head.fixed l).conjugate.growth.comp continuous_fst norm_fst_le)
  simpa only [mul_comm (conj _)] using! hq.integrable ((σ m).prod (σ m))

lemma swap_exchange (m : ℝ) (h : Mixed K) (hu : Quick u) (hv : Quick v) (l : Momenta) :
    (∫ k, conj (u (k::l)) * destroy m (row K k) v l ∂σ m) =
      ∫ j, conj (destroy m (row (reflected K) j) u l) * v (j::l) ∂σ m := by
  simp only [destroy,absorb,row,reflected,← integral_const_mul,← integral_conj,← integral_mul_const,
    map_mul,starRingEnd_self_apply]
  rw [integral_integral_swap (f := fun k j => conj (u (k::l)) * (K (k,j) * v (j::l)))
    (h.weighted m hu hv l)]
  apply integral_congr_ae
  filter_upwards with j
  apply integral_congr_ae
  filter_upwards with k
  ring

end SpinGap.Pilot.Fock
