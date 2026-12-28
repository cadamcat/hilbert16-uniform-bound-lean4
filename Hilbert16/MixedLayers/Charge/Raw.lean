import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.Retest.PrefixSupport
/-!
# Raw functions of a charge chart

Up to the leading node of `L` the raw functions are the passage jets at the chart point; after it
the extraction of the presentation of the label's charge `α_i / A_L` (zero for a negative charge).

Source: `08-mixed.tex:438–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A)

/-- The prefix raw function of a label that is neither the root, absent nor terminal. -/
def prefixRaw (_sign : Bool) (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) :=
  if α.1.val ≤ (mixedLeadNode A).val then mixedCentral X.passage X.data word
  else if hν : 0 ≤ mixedLeadCharge A α.2 then
    ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
      ((X.rawPres _ hν).extractDomain α.1.val)
      ((X.rawPres _ hν).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
      ((X.rawPres _ hν).isOpen_extractDomain α.1.val)
      ((X.rawPres _ hν).analyticOnNhd_extract α.1.val _ α.2)
  else zeroLifted (FlagLift F) (n + k)

/-- The exponents of products of the arguments of all nonnegative-charge presentations. -/
def monoid : Set (Retest.FlagExponent m) :=
  (AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
    e = exponentOfCoordinates m ((X.pres ν hν).exponent t)} : Set (Retest.FlagExponent m))

end MixedChargeChart

end Hilbert16.MixedLayers
