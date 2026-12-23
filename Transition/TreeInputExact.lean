import Transition.TreeCovarianceFromSchedule
import Transition.TreeFieldLift

namespace Transition

/-- The exact standalone tree spectral-gap input used in the R2 manuscript. -/
theorem treeInput_proved : TreeInput :=
  TreeField.treeInput_of_tree_covariance TreeField.tree_occupancyCovariance_uniform

end Transition

#print axioms Transition.treeInput_proved
