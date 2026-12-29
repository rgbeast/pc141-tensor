module

public import FockPositive

@[expose] public section

/-! One scalar and sixteen tensor components with independent complex
smearing. Symmetry of the tensor is a relation among the operators. -/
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

open Reconstruction

abbrev Channel := Option (Ix × Ix)
abbrev Label := Channel → ℂ

def basis (i : Channel) : Label := fun j => if i = j then 1 else 0
def φ : Label := basis none
def T (i j : Ix) : Label := basis (some (i,j))

def adj : Label →ₛₗ[starRingEnd ℂ] Label where
  toFun a i := conj (a i)
  map_add' := by intros; ext1 i; simp
  map_smul' := by intros; ext1 i; simp

@[simp] lemma adj_at (a : Label) (i : Channel) : adj a i = conj (a i) := rfl
lemma adj_involution : Involutive adj := by intro a; ext1 i; simp

@[simp] lemma adj_basis (i : Channel) : adj (basis i) = basis i := by
  ext1 j
  simp [basis]

lemma expansion (a : Label) : ∑ i, a i • basis i = a := by
  ext1 j
  simp [Finset.sum_apply,basis]

lemma basis_span : Submodule.span ℂ (range basis) = ⊤ := by
  apply top_unique
  intro a _
  rw [← expansion a]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

def channel (m : ℝ) : Channel → SpaceTest → State → State
  | none => field m
  | some (i,j) => tensor m i j

def act (m : ℝ) (a : Label) (f : SpaceTest) (u : State) (l : Momenta) :=
  ∑ i, a i * channel m i f u l

@[simp] lemma act_basis (m : ℝ) (i : Channel) (f : SpaceTest) (u : State) :
    act m (basis i) f u = channel m i f u := by
  funext l
  simp [act,basis]

theorem Good.channel (hu : Good u) (m : ℝ) (i : Channel) (f : SpaceTest) :
    Good (Fock.channel m i f u) := by
  rcases i with _|⟨i,j⟩
  · exact hu.field _ _
  · exact hu.tensor _ _ _ _

theorem Good.act (hu : Good u) (m : ℝ) (a : Label) (f : SpaceTest) : Good (Fock.act m a f u) :=
  Good.sum _ fun i => (hu.channel m i f).scale (a i)

theorem channel_slot (m : ℝ) (i : Channel) (hu : Good u) (l : Momenta) :
    Slot (fun f => channel m i f u l) := by
  rcases i with _|⟨i,j⟩
  · exact field_slot m hu l
  · exact tensor_slot m i j hu l

theorem act_slot (m : ℝ) (a : Label) (hu : Good u) (l : Momenta) :
    Slot (fun f => act m a f u l) := Slot.sum _ (fun i => (channel_slot m i hu l).left (a i))

theorem channel_adjoint (m : ℝ) (i : Channel) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (channel m i f v) = bracket m (channel m i (Corr.adj f) u) v := by
  rcases i with _|⟨i,j⟩
  · exact adjoint_field m f hu hv
  · exact adjoint_tensor m i j f hu hv

theorem act_adjoint (m : ℝ) (a : Label) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (act m a f v) = bracket m (act m (adj a) (Corr.adj f) u) v := by
  unfold act
  rw [bracket_sum m _ hu (fun i => (hv.channel m i f).scale (a i)),
    bracket_sum_left m _ (fun i => (hu.channel m i (Corr.adj f)).scale (adj a i)) hv]
  simp only [bracket_scale,bracket_scale_left,adj_at,starRingEnd_self_apply,
    channel_adjoint m _ f hu hv]

end SpinGap.Pilot.Fock
