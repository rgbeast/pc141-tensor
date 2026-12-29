module

public import ReconFrame

@[expose] public section

/-! Lorentz action on component labels and the geometric pullback
on Schwartz functions. Both extend to finite words. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]

namespace Frame
export TensorWightman.QFT.Reconstruction.Frame
  (inverseLinear onTest pullback pull_forward test_mul test_move test_adj)
end Frame

export TensorWightman.QFT.Reconstruction (Labels)
namespace Labels
export TensorWightman.QFT.Reconstruction.Labels
  (mk transform product onLabel onLabel_mul onLabel_move act act_cons act_mul act_move)
end Labels

namespace Functionals
variable (W : Functionals L) (R : Labels L)

abbrev Covariant : Prop := TensorWightman.QFT.Reconstruction.Functionals.Covariant W R

namespace Covariant
export TensorWightman.QFT.Reconstruction.Functionals.Covariant
  (mk)
end Covariant

variable {W R}

lemma Covariant.gram (h : W.Covariant R) (g : Frame) (l r : Words L) :
    W.kernel l r = W.kernel (R.act g l) (R.act g r) :=
  TensorWightman.QFT.Reconstruction.Functionals.Covariant.gram h g l r

end Functionals

end SpinGap.Pilot.Reconstruction
