module

public import PC141FreeLabels

@[expose] public section

/-!
# Distributional stress identities and a sharp nontrivial probe

For every positive mass the constructed family satisfies the stress
equations, the local commutator normalization and the spin threshold.
The scalar component has a nonzero connected two-point function.
-/
noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData
open SpinGap.Pilot.Fock (Label T φ data)
open SpinGap.Pilot.Covariance (ranks)
open SpinGap.Pilot.Wightman.FieldsOn (probeCoefficient probeSupport ScalarThreshold pairRead)
open SpinGap.Pilot.Shell (scalar response_heat point_future)

namespace PC141.Tensor.Free
variable {m : ℝ}

theorem rank : ranks true = 2 := rfl

def scalarIndex : Fields.Index ranks := ⟨false,fun _ => 0⟩

lemma embed_stress (i j : Fin 4) : SpinGap.Pilot.Covariance.components (index rank i j) = T i j :=
  rfl

theorem equations (hm : 0 < m) : Equations rank (distributions hm) where
  symmetry := by
    intro i j f _ a b
    simp only [evaluate,embed,List.map_append,List.map_cons,embed_stress]
    exact SpinGap.Pilot.Locality.symmetric hm i j f (embed a) (embed b)
  conservation := by
    intro j f _ a b
    simp only [evaluate,embed,List.map_append,List.map_cons,embed_stress]
    exact SpinGap.Pilot.Locality.conserved hm j f (embed a) (embed b)

theorem charge (hm : 0 < m) : Charge rank (distributions hm) := by
  intro i
  obtain ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,U,hU,h⟩ :=
    SpinGap.Pilot.Normalization.scalar_charge hm (SpinGap.Pilot.Covariance.components i)
  refine ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hs,hn,U,hU,?_⟩
  intro ψ hψ hr hu a c
  simp only [evaluate,embed,List.map_append,List.map_cons,embed_stress]
  exact h ψ hψ hr hu (embed a) (embed c)

theorem probe (hm : 0 < m) :
    probeCoefficient (read (distributions hm)) shiftTest (index rank) =
    probeCoefficient (data m).W SpinGap.Pilot.Reconstruction.shiftTest T := by
  funext x
  simp only [probeCoefficient,pairRead,evaluate,embed,List.map_cons,List.map_nil,embed_stress]

theorem edge (hm : 0 < m) (b : ℝ) (hb : 0 < b) :
    Threshold rank (distributions hm) b ↔ b ≤ 2*m := by
  unfold Threshold ScalarThreshold
  rw [probe]
  exact (SpinGap.Pilot.Dynamics.edges hm).spin b hb

theorem support (hm : 0 < m) :
    probeMass rank (distributions hm) = Ici (2*m) := by
  unfold probeMass probeSupport
  rw [probe]
  exact SpinGap.Pilot.Dynamics.continuum hm

/-- One scalar insertion witnesses excitation in both the complete theory and
any family that agrees on the corresponding low orders. -/
def scalarTest := Wightman.System.smear SpinGap.Pilot.heat

def scalarWord : ComponentList ranks := [(scalarIndex,scalarTest)]

lemma scalar_matrix (hm : 0 < m) (l : ComponentList ranks) :
    read (distributions hm) (adjointList scalarWord ++ l) =
      (data m).kernel [(φ,scalarTest)] (embed l) := by
  rw [evaluate]
  change _ = (data m).W (dagger SpinGap.Pilot.Fock.adj [(φ,scalarTest)] ++ embed l)
  simp only [dagger,List.reverse_singleton,List.map_cons,List.map_nil,
    show SpinGap.Pilot.Fock.adj φ = φ from SpinGap.Pilot.Fock.adj_basis _]
  rfl

lemma scalar_variance (hm : 0 < m) :
    read (distributions hm) (adjointList scalarWord ++ scalarWord) ≠
      conj (read (distributions hm) scalarWord) * read (distributions hm) scalarWord := by
  have hn : scalar m scalarTest 0 ≠ 0 := by
    rw [scalarTest,scalar,response_heat (point_future _ _)]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [scalar_matrix, evaluate]
  exact SpinGap.Pilot.Fock.variance hm hn

theorem excited (hm : 0 < m) : Excited (distributions hm) :=
  ⟨scalarWord,scalar_variance hm⟩

end PC141.Tensor.Free
