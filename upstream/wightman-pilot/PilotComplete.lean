module

public import SchwartzIntegral
public import TensorWightman.Fields

/-! Completeness and Baire theory for the Schwartz test space. -/
@[expose] public section

namespace SpinGap.Pilot.Schwartz

export TensorWightman.QFT.Schwartz
  (S countable_uniformity control jets_exist limJet lim_spec error nextJet uniform diff
   limit limit_jets smooth target converge complete baire)

end SpinGap.Pilot.Schwartz
