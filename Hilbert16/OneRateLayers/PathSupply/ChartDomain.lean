import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# The domain of a chart determination along a free path
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- Path points in the analytic region of the ordinary function whose ordinary
value lies in the chart domain. -/
def chartDomain (E : FlagChartExtension C) (P : FreePath F) (f : ℂ → ComplexSpace n)
    (U : Set ℂ) : Set ℂ :=
  {z | z ∈ P.domain ∧ z ∈ U ∧ f z ∈ E.domain}

end Hilbert16.OneRateLayers.PathSupply
