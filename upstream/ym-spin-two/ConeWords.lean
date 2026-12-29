module

public import TubeTotal
public import FourierUniqueness

/-! Coordinate cones, Fourier signs and ordered momentum uniqueness are shared with the library. -/
@[expose] public section

namespace SpinGap.Cone

export TensorWightman.Cone
  (cone cone_closed temporal positional t_add s_add t_mul s_mul pairing pairing_zero
   pairing_surjective exponent exponent_re exponent_im damping affine section_zero shift
   direction represent patch_unique)

end SpinGap.Cone

#print axioms SpinGap.Cone.cone_closed
#print axioms SpinGap.Cone.damping
#print axioms SpinGap.Cone.section_zero
#print axioms SpinGap.Cone.represent
#print axioms SpinGap.Cone.patch_unique
