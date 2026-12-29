module

public import PC141FreeStress
public import MultiShift
public import ReehMain

/-! Independent consumer of the common definitions and the application adapters.
Each equality of data below must hold by definitional reduction. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.ComponentData

namespace PC141.Tensor

variable {L : Type} [AddCommGroup L] [Module ℂ L]
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

example (W : Functionals L) : words W = W := rfl
example (R : Labels L) : labels R = R := rfl
example (g : Frame) : PC141.Tensor.frame g = g := rfl
example (a : Axis) : axis a = a := rfl
example (h : WightmanAxioms D) : theory h = h.data.distributions.words := rfl
example (r : Tag → ℕ) : action r = TensorLabels.labels r := rfl
example {W : Functionals L} {R : Labels L} (C : Components W R r) :
    components C = C := rfl
example (M : JointVacuum.Model (Space r)) : vacuum M = M.data.o := rfl
example {M : JointVacuum.Model (Space r)} (hm : Represents D M) :
    cyclic hm = (hm.realizes hm.axioms).cyclic := rfl
example : @SpinGap.Pilot.Wightman.Generates = @Wightman.Generates := rfl

example (m : ℝ) : Free.functionals m = SpinGap.Pilot.Fock.data m := rfl
example : Free.lorentz = SpinGap.Pilot.Covariance.labels := rfl
example : Free.scalarTest = Wightman.System.smear SpinGap.Pilot.heat := rfl
example : Free.scalarWord = [(Free.scalarIndex, Free.scalarTest)] := rfl

example (x : H4) : SpinGap.Pilot.Last.mom x = Last.mom x := rfl
example (p : Profile.Four) : SpinGap.Pilot.Last.pos p = Last.pos p := rfl
example (x : H4) : SpinGap.Pilot.Last.square x = Last.square x := rfl
example (b : Space3) (p : Profile.Four) : SpinGap.Pilot.boost b p = TensorWightman.QFT.boost b p := rfl
example (n : ℕ) : SpinGap.Cone.cone n = Cone.cone n := rfl
example (n : ℕ) : SpinGap.Cone.exponent n = Cone.exponent n := rfl
example (x : H4) (f : Corr.SpaceTest) :
    SpinGap.Pilot.Reconstruction.shiftTest x f = shiftTest x f := rfl
example (W : Functionals L) (l : Words L) :
    SpinGap.Pilot.Reconstruction.dagger W.A l = dagger W.A l := rfl

example (f : Corr.SpaceTest) : SpinGap.Pilot.Corr.adj f = Corr.adj f := rfl
example (W : SpinGap.Pilot.Reconstruction.Functionals L) (l r : Words L) :
    W.kernel l r = TensorWightman.QFT.Reconstruction.Functionals.kernel W l r := rfl
example (W : Functionals L) :
    SpinGap.Pilot.Reconstruction.Functionals.Local W = W.Local := rfl
example (W : Functionals L) (R : Labels L) :
    SpinGap.Pilot.Reconstruction.Functionals.Covariant W R = W.Covariant R := rfl

-- Check the conventions used by the Reeh and translation proofs.
example (x : Profile.Four) :
    SpinGap.Pilot.Corr.rt x = TensorWightman.QFT.Corr.rt x := rfl
example (k : ℕ) :
    SpinGap.Pilot.ChargeBoundary.center k = TensorWightman.QFT.ChargeBoundary.center k := rfl
example (f g : Corr.SpaceTest) :
    SpinGap.Pilot.Cluster.convolution f g = TensorWightman.QFT.Cluster.convolution f g := rfl
example (i : Fin 4) (g : Corr.SpaceTest) :
    SpinGap.Pilot.Wightman.partialLast i g = TensorWightman.QFT.Wightman.partialLast i g := rfl

end PC141.Tensor

-- Each record and predicate can be used directly on either side of the interface.
example : @SpinGap.Vacuum.State = @TensorWightman.Vacuum.State := rfl
example : @SpinGap.Pilot.Action = @TensorWightman.QFT.Action := rfl
example : @SpinGap.Pilot.PVM = @TensorWightman.QFT.PVM := rfl
example : @SpinGap.Pilot.PVM.Family = @TensorWightman.QFT.PVM.Family := rfl
example : @SpinGap.Pilot.Last.Motion = @TensorWightman.QFT.Last.Motion := rfl
example : @SpinGap.Pilot.Last.Joint = @TensorWightman.QFT.Last.Joint := rfl
example : @SpinGap.Pilot.Last.Data = @TensorWightman.QFT.Last.Data := rfl
example : @SpinGap.Pilot.Last.Law = @TensorWightman.QFT.Last.Law := rfl
example : @SpinGap.Pilot.Last.ScalarLaws = @TensorWightman.QFT.Last.ScalarLaws := rfl
example : @SpinGap.Pilot.Last.VacuumTests = @TensorWightman.QFT.Last.VacuumTests := rfl
example : @SpinGap.Pilot.Reconstruction.Cyclic = @TensorWightman.QFT.Reconstruction.Cyclic := rfl
example : @SpinGap.Pilot.Reconstruction.Conditions =
    @TensorWightman.QFT.Reconstruction.Conditions := rfl
example : @SpinGap.Pilot.Wightman.System = @TensorWightman.QFT.Wightman.System := rfl
example : @SpinGap.Pilot.Wightman.Multiplet = @TensorWightman.QFT.Wightman.Multiplet := rfl
example : @SpinGap.Pilot.Wightman.FieldsOn = @TensorWightman.QFT.Wightman.FieldsOn := rfl
example : @SpinGap.Pilot.Cluster.WordSystem = @TensorWightman.QFT.Cluster.WordSystem := rfl

-- The differently named data and the two physical half-threshold windows.
example : @SpinGap.Pilot.Causal.margin = @TensorWightman.QFT.Cluster.margin := rfl
example : @SpinGap.Pilot.Wightman.FieldsOn.lowMass = @TensorWightman.QFT.Last.massBand := rfl
example : @SpinGap.Pilot.Wightman.FieldsOn.energyWindow =
    @TensorWightman.QFT.Last.energyBand := rfl
example : @SpinGap.Pilot.Multi.differences = @TensorWightman.QFT.EuclideanStates.gapsMap := rfl
example : @PC141.Tensor.Excited = @TensorWightman.QFT.ComponentData.HasExcitation := rfl
example : @PC141.Tensor.action = @TensorWightman.QFT.TensorLabels.labels := rfl
example : @PC141.Tensor.fields = @TensorWightman.QFT.ComponentData.WightmanAxioms.components := rfl
example : @SpinGap.Pilot.Corr.kernelBump = @TensorWightman.QFT.ChargeBoundary.localBump := rfl
example : @SpinGap.Pilot.Corr.δ = @TensorWightman.QFT.ChargeBoundary.center := rfl
example : @SpinGap.Flux.Space4 = @TensorWightman.Profile.Four := rfl
example (δ : ℝ) :
    PC141.Tensor.massWindow δ = TensorWightman.QFT.Last.massBand (δ/2) := rfl
example (δ : ℝ) :
    PC141.Tensor.energyWindow δ = TensorWightman.QFT.Last.energyBand (δ/2) := rfl

-- The common time-first coordinates, their inverse and the Lorentz dual.
example : @SpinGap.Components.axis = @TensorWightman.QFT.Lie.dir := rfl
example : @SpinGap.Flux.axis = @TensorWightman.QFT.Null.U := rfl
example (i : Fin 4) (p : Profile.Four) : SpinGap.Flux.coord i p = coords p i := rfl
example (p : Profile.Four) : SpinGap.Pilot.Null.entry p = (coords p).ofLp := rfl
example (p : Profile.Four) : SpinGap.Pilot.Null.V p = TensorLabels.realVec p := rfl
example (p : SpinGap.Pilot.Mass.Mom) :
    SpinGap.Pilot.Mass.vec p = coords.symm (WithLp.toLp 2 p) := rfl
example : @SpinGap.Pilot.Covariance.dual = @Last.dualAction := rfl
example : SpinGap.Pilot.Shell.turn = JointVacuum.orderedIsometry := rfl

-- The two-momentum estimates specialize the general Schwartz and cutoff maps.
example : SpinGap.Momenta = (Profile.Four × Profile.Four) := rfl
example (j : ℕ) :
    SpinGap.DerivSpace j = TensorWightman.SchwartzIntegral.DerivSpace SpinGap.Momenta j := rfl
example (j : ℕ) (p : SpinGap.Momenta) :
    SpinGap.jet j p = TensorWightman.SchwartzIntegral.jet j p := rfl
example : SpinGap.μ8 = TensorWightman.Residual.haarP SpinGap.Momenta := rfl
example {τ : ℝ} (ht : 0 < τ) :
    SpinGap.bump8 ht = TensorWightman.Residual.bumpP SpinGap.Momenta ht := rfl
example (S : Set SpinGap.Momenta) (τ : ℝ) :
    SpinGap.mask S τ = TensorWightman.Residual.mask S τ := rfl
example (S : Set SpinGap.Momenta) {τ : ℝ} (ht : 0 < τ) :
    SpinGap.cutoff S ht = TensorWightman.Residual.cutoff S ht := rfl

-- Physical evolution and Euclidean displacements, including tied times.
#print axioms SpinGap.Pilot.Wightman.System.heatOp_eq_heat
#print axioms SpinGap.Pilot.Wightman.System.physical_heat
#print axioms SpinGap.Pilot.Wightman.System.shift
#print axioms SpinGap.Pilot.Wightman.Multiplet.heat_vacuum
#print axioms SpinGap.Pilot.Wightman.Multiplet.state_shift
#print axioms SpinGap.Pilot.Wightman.Multiplet.strict_shift
#print axioms SpinGap.Pilot.Wightman.Multiplet.os_shift
#print axioms SpinGap.Pilot.Wightman.Multiplet.os_time
#print axioms SpinGap.Pilot.Wightman.Multiplet.os_space
