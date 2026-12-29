module

public import PilotElementary
public import TensorWightman.Kernel

@[expose] public section

/-! The Hilbert-valued distribution of an ordered word. All arguments
are Fourier variables dual to the individual field positions.
The construction carries arbitrary finite prefixes throughout. -/

namespace SpinGap.Pilot.Wightman.System
export TensorWightman.QFT.Wightman.System (WordMap smear)
end SpinGap.Pilot.Wightman.System
namespace SpinGap.Pilot.Wightman.System.WordMap
export TensorWightman.QFT.Wightman.System.WordMap (mk adjoint attach pairing nil step)
end SpinGap.Pilot.Wightman.System.WordMap
