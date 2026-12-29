module

public import CovariancePhysical

@[expose] public section

/-! All remaining hypotheses for using the example in the normalized
theorem. The finite charge tests use one pulse per basis label. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}

open Wightman Wightman.FieldsOn Reeh Criterion Diagonal

def charges (m : ℝ) {D : ℝ} (P : Probes D) : Prop :=
  ∀ i, ChargeCheck (Fock.data m) (T 0 0) (basis i) P.q.test P.f

open Classical in
def generators : Finset Label := Finset.univ.image basis

lemma generator_set : (generators : Set Label) = range basis := by
  classical
  simp [generators]

lemma generator_span : Submodule.span ℂ (generators : Set Label) = ⊤ := by
  rw [generator_set,basis_span]

theorem charge_iff (hm : 0 < m) (hl : (Fock.data m).Local) {D : ℝ} (P : Probes D) :
    Normalized (Fock.data m) labels T generators ↔ charges m P := by
  have h := (conditions_iff hm).mpr hl
  change Normalized (Fock.data m) labels (current m).T generators ↔ _
  rw [Shell.normalization_iff h (current m) (tensor_form m) hm P]
  change (∀ i ∈ (generators : Set Label), ChargeCheck (Fock.data m) (T 0 0) i P.q.test P.f) ↔ _
  rw [generator_set,Set.forall_mem_range]
  rfl

theorem saturation (hm : 0 < m) (hl : (Fock.data m).Local) {D : ℝ} (P : Probes D)
    (hc : charges m P) :
    ∃! H : (Fock.data m).Hilbert →ₗ.[ℂ] (Fock.data m).Hilbert,
      Generates (system hm) H ∧ IsSelfAdjoint H ∧
      energyTests (fun l => (Fock.data m).coefficient l l) = Iic m ∧
      reducedSpectrum H (system hm).o = {w | w.im = 0 ∧ m ≤ w.re} ∧
      IsLeast (probeSupport (Fock.data m).W shiftTest T) (2*m) ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold (Fock.data m).W shiftTest T b ↔ b ≤ 2*m)) ∧
      (Functionals.stress ((conditions_iff hm).mpr hl)
        ((tensor_form m).stress (current m) hm ⟨covariance hm,hl,Dynamics.forward hm⟩)).probe ≠ 0 ∧
      Tendsto (fun a => -Real.log ((Functionals.stress ((conditions_iff hm).mpr hl)
        ((tensor_form m).stress (current m) hm ⟨covariance hm,hl,Dynamics.forward hm⟩)).tensor.signal a) / a)
        atTop (𝓝 (2*m)) := by
  let h := (conditions_iff hm).mpr hl
  let K := (tensor_form m).stress (current m) hm ⟨covariance hm,hl,Dynamics.forward hm⟩
  obtain ⟨_,_,hc'⟩ := (charge_iff hm hl P).mpr hc
  have hq (i : Label) (hi : i ∈ generators) :
      ScalarCharge (Fock.data m).W (K.T 0 0) i := hc' _ hi
  exact operator_saturation h (multiplet m) K generator_span hq hm
    ((scalar_form m).heat hm) ((tensor_form m).pairs (current m).real)

end SpinGap.Pilot.Covariance
