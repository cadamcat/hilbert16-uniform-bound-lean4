import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.PlanRoom
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/- fitChartRoom_larger supplies membership in the complex ball of E'.
complexify_mem_ball gives the real ball. The SAME shrink.inside.1 increases
that radius to E.radius, the literal ordinaryDomain of X.core.
No membership in an arbitrarily chosen real domain is assumed.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–109,141–158. -/
/-- The real points of the fitted input room lie in the original dispersal's
ordinary domain, for its retained chart shrink. -/
theorem frameFittedDispersalRequest_realDomain
    (X : ChartDispersal A word array E) (S : X.toFlagRawJet.ChartShrink E')
    (R : PacketRequest m n k b) :
    ∀ t : Space n, complexify t ∈ (E'.fitChartRequest R).ordinary.larger →
      t ∈ X.core.ordinaryDomain := by
  intro t ht
  have h1 := E'.fitChartRoom_larger R.ordinary ht
  have h2 : complexify t ∈ Metric.ball (complexify b) E'.radius := h1.2.1
  have h3 : t ∈ Metric.ball b E'.radius := complexify_mem_ball.mp h2
  exact Metric.ball_subset_ball S.inside.1 h3

end Hilbert16.FramePolynomial
