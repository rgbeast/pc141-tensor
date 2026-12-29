module

public import PC141Tensor
public import TensorWightman.FiniteGram

@[expose] public section

open scoped ContDiff

/-!
# Stress and local charge tests through order four

The residuals below are finite sums of vacuum correlations. No
additional spectator words are required. Distinct probes are still
allowed for distinct components. Compact support lets the separating
vacuum promote each residual to its full operator identity.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData
open SpinGap.Pilot.Wightman.FieldsOn (ScalarCharge ScalarThreshold LocalVacuumLaw)
open SpinGap.Pilot.ChargeBoundary (Plateau stressTest stress_test_compact)

namespace PC141.Tensor
open Corr (SpaceTest)
open Fields (Index)
open Wightman (partialLast)

variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {D B : Kernels r} {ht : r t = 2}

def symmetryTerms (ht : r t = 2) (i j : Fin 4) (f : SpaceTest) : Fin 2 → ComponentList r :=
  ![[(index ht i j,f)],[(index ht j i,f)]]

def divergenceTerms (ht : r t = 2) (j : Fin 4) (f : SpaceTest) : Fin 4 → ComponentList r :=
  fun i => [(index ht i j,partialLast i f)]

def wardTerms (T C : Index r) (φ ψ : SpaceTest) : Fin 3 → ComponentList r :=
  ![[(T,φ),(C,ψ)],[(C,ψ),(T,φ)],[(C,-partialLast 0 ψ)]]

def wardSigns : Fin 3 → ℂ := ![Complex.I,-Complex.I,-1]

lemma derivative_compact (i : Fin 4) {f : SpaceTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(partialLast i f) := hf.fderiv_apply (𝕜 := ℝ) _

lemma symmetry_test (h : WightmanAxioms D) (ht : r t = 2) (i j : Fin 4)
    (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    squareNorm D (symmetryTerms ht i j f) ![1,-1] = 0 ↔
      ∀ a b : ComponentList r, read D (a ++ (index ht i j,f)::b) =
        read D (a ++ (index ht j i,f)::b) := by
  have hc : ∀ k, Cluster.Compact (symmetryTerms ht i j f k) := by
    intro k
    fin_cases k <;> simp [symmetryTerms,Cluster.Compact,hf]
  rw [← h.identity_iff hc]
  simp only [Identity,Fin.sum_univ_two,symmetryTerms,Matrix.cons_val_zero,Matrix.cons_val_one,
    List.append_assoc,List.singleton_append,one_mul,neg_one_mul,
    ← sub_eq_add_neg,sub_eq_zero]

lemma divergence_test (h : WightmanAxioms D) (ht : r t = 2) (j : Fin 4)
    (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    squareNorm D (divergenceTerms ht j f) (fun i => (SpinGap.Polarization.sign i : ℂ)) = 0 ↔
      ∀ a b : ComponentList r, (∑ i, (SpinGap.Polarization.sign i : ℂ) *
        read D (a ++ (index ht i j,partialLast i f)::b)) = 0 := by
  have hc : ∀ k, Cluster.Compact (divergenceTerms ht j f k) := by
    intro k
    simp [divergenceTerms,Cluster.Compact,derivative_compact k hf]
  rw [← h.identity_iff hc]
  simp only [Identity,divergenceTerms,List.append_assoc,List.singleton_append]

lemma ward_test (h : WightmanAxioms D) (T C : Index r) (φ ψ : SpaceTest)
    (hφ : HasCompactSupport ⇑φ) (hψ : HasCompactSupport ⇑ψ) :
    squareNorm D (wardTerms T C φ ψ) wardSigns = 0 ↔
      ∀ a b : ComponentList r,
        Complex.I * (read D (a ++ (T,φ)::(C,ψ)::b) - read D (a ++ (C,ψ)::(T,φ)::b)) =
          read D (a ++ (C,-partialLast 0 ψ)::b) := by
  have hd := (derivative_compact 0 hψ).neg
  have hc : ∀ k, Cluster.Compact (wardTerms T C φ ψ k) := by
    intro k
    fin_cases k <;> simp [wardTerms,Cluster.Compact,hφ,hψ,hd]
  rw [← h.identity_iff hc]
  simp only [Identity,Fin.sum_univ_three,wardTerms,wardSigns,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,comp_apply,
    Matrix.cons_val_succ,List.append_assoc,List.cons_append,List.nil_append,
    neg_mul,one_mul,← sub_eq_add_neg,sub_eq_zero,mul_sub]

/-- A local residual involving orders two, three and four. -/
def ShortLaw (D : Kernels r) (T C : Index r) (φ : SpaceTest) : Prop :=
  ∃ U ∈ 𝓝 (0 : H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
    (∀ z, (ψ z).im = 0) → tsupport ψ ⊆ U →
      squareNorm D (wardTerms T C φ ψ) wardSigns = 0

def ShortCharge (D : Kernels r) (T C : Index r) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : Space3 → ℝ, ∃ hb : ContDiff ℝ ∞ b, ∃ hk : HasCompactSupport b,
    Plateau b ρ ∧ ∃ α : ℝ → ℝ, ∃ hα : ContDiff ℝ ∞ α, ∃ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-ρ) ρ ∧ (∫ t, α t) = 1 ∧
      ShortLaw D T C (stressTest α b hα hc hb hk)

structure LowOrders (ht : r t = 2) (D : Kernels r) : Prop where
  symmetry : ∀ i j (f : SpaceTest), HasCompactSupport ⇑f → squareNorm D (symmetryTerms ht i j f) ![1,-1] = 0
  conservation : ∀ j (f : SpaceTest), HasCompactSupport ⇑f →
    squareNorm D (divergenceTerms ht j f) (fun i => (SpinGap.Polarization.sign i : ℂ)) = 0
  charge : ∀ C, ShortCharge D (index ht 0 0) C

lemma short_law (h : WightmanAxioms D) (T C : Index r) (φ : SpaceTest)
    (hφ : HasCompactSupport ⇑φ) :
    ShortLaw D T C φ ↔ LocalVacuumLaw (read D) T C φ := by
  constructor
  · rintro ⟨U,hU,he⟩
    exact ⟨U,hU,fun ψ hc hr hs => (ward_test h T C φ ψ hφ hc).mp (he ψ hc hr hs)⟩
  rintro ⟨U,hU,he⟩
  exact ⟨U,hU,fun ψ hc hr hs => (ward_test h T C φ ψ hφ hc).mpr (he ψ hc hr hs)⟩

lemma short_charge (h : WightmanAxioms D) (T C : Index r) :
    ShortCharge D T C ↔ ScalarCharge (read D) T C := by
  constructor
  · rintro ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,hl⟩
    exact ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,
      (short_law h T C _ (stress_test_compact hα hc hb hk)).mp hl⟩
  rintro ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,hl⟩
  exact ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,
    (short_law h T C _ (stress_test_compact hα hc hb hk)).mpr hl⟩

theorem low_orders_iff (h : WightmanAxioms D) :
    LowOrders ht D ↔ Equations ht D ∧ Charge ht D := by
  constructor
  · intro q
    exact ⟨⟨fun i j f hf => (symmetry_test h ht i j f hf).mp (q.symmetry i j f hf),
      fun j f hf => (divergence_test h ht j f hf).mp (q.conservation j f hf)⟩,
      fun C => (short_charge h _ C).mp (q.charge C)⟩
  rintro ⟨q,hc⟩
  exact ⟨fun i j f hf => (symmetry_test h ht i j f hf).mpr (q.symmetry i j f hf),
    fun j f hf => (divergence_test h ht j f hf).mpr (q.conservation j f hf),
    fun C => (short_charge h _ C).mpr (hc C)⟩

end PC141.Tensor
