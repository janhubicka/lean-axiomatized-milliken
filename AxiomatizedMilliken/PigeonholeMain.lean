import AxiomatizedMilliken.Pigeonhole
import AxiomatizedMilliken.StabilizationFusion

namespace AxiomatizedMilliken.SingleTree

/-- The relative one-step theorem, using the actual unconditional
dense-matrix proof rather than an additional Ramsey hypothesis. -/
theorem relativePigeonhole (S : System 1) : RelativePigeonholeProperty S :=
  relativePigeonhole_of_dense S denseMatrix

end AxiomatizedMilliken.SingleTree
