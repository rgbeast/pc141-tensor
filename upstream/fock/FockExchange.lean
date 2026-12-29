module

public import FockMixed

@[expose] public section

/-! The mixed term preserves particle number. Its adjoint interchanges
incoming and outgoing momenta and conjugates the kernel. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

lemma overlap_emit_inside (m : ℝ) (n : ℕ) (hu : Good u) (h : Fast A) :
    overlap m (n+1) u (emit A) = (n+1 : ℂ) *
      ∫ y, ∫ k, conj (u (k :: List.ofFn y)) * A k (List.ofFn y) ∂σ m ∂sector m n := by
  have hf : Fast (fun k l => conj (u (k::l)) * A k l) :=
    fun i => (hu.quick.head i).conjugate.mul (h i)
  rw [overlap,emit_factor hu.symm,average_emit m n hf]
  exact congrArg ((n+1 : ℂ) * ·)
    (integral_prod_symm _ ((hf n).integrable ((σ m).prod (sector m n))))

theorem adjoint_exchange (m : ℝ) (h : Mixed K) (ha : Mixed (reflected K))
    (hu : Good u) (hv : Good v) :
    bracket m u (exchange m K v) = bracket m (exchange m (reflected K) u) v := by
  apply tsum_congr
  rintro (_|n)
  · simp [part_zero,exchange]
  rw [part,part,← overlap_hermitian m _ v,exchange,exchange,
    overlap_emit_inside m n hu (h.fast m hv.quick),
    overlap_emit_inside m n hv (ha.fast m hu.quick),map_mul]
  simp only [map_add,map_one,map_natCast,← integral_conj,map_mul,starRingEnd_self_apply]
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  simp only [swap_exchange m h hu.quick hv.quick,mul_comm (v _)]

end SpinGap.Pilot.Fock
