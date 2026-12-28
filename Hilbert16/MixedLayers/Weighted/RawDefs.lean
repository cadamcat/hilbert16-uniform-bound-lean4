import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.Retest.PrefixSupport
/-!
# Raw labels and the mechanism rule of a weighted charge chart

The prefix raw function of a label: central up to the leading node, the bin-weighted extraction of the
label's charge after it (zero for a negative charge). The source mechanism of the weighted bands uses
one auxiliary cutoff rule per independent coordinate, `1/2 + arctan (Re x_i) / π`, whose first derivative
never vanishes; the cost of a source is the cost of the neighbouring frozen bins it compares.

Source: `08-mixed.tex:1138–1225`; `03-separation.tex:174–204`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The auxiliary cutoff rule of an independent coordinate. -/
def coordinateRule {d : ℕ} (i : Fin d) (x : ComplexSpace d) : ℂ :=
  ((1 / 2 + Real.arctan (x i).re / Real.pi : ℝ) : ℂ)

theorem contDiff_coordinateRule {d : ℕ} (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (coordinateRule i) := by
  unfold coordinateRule
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : ComplexSpace d => (x i).re :=
    Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i
      |>.restrictScalars ℝ).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : ComplexSpace d => 1 / 2 + Real.arctan (x i).re / Real.pi :=
    contDiff_const.add ((Real.contDiff_arctan.comp h1).div_const _)
  exact Complex.ofRealCLM.contDiff.comp h2

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

/-- The prefix raw function of a label that is neither the root, absent nor terminal: central up to
the leading node; after it, for a nonnegative charge, the bin-weighted extraction before `binLimit` and
the extraction of the label's bin from `binLimit` on. -/
def prefixRaw (_sign : Bool) (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) :=
  if α.1.val ≤ X.lead.val then X.centralLifted
  else if hν : 0 ≤ X.charge α.2 then
    if α.1.val < X.binLimit then
      smoothLifted (FlagLift F) (n + k) (X.weightedDomain _ hν (bandStage X.binNode α.1.val) α.1.val)
        (X.weightedValue _ hν (bandStage X.binNode α.1.val) α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
        (X.isOpen_weightedDomain _ hν _ _) (X.contDiffOn_weightedValue _ hν _ _ _ _)
    else
      ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
        ((X.rawPres _ hν true (X.finalBin α.2)).extractDomain α.1.val)
        ((X.rawPres _ hν true (X.finalBin α.2)).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
        ((X.rawPres _ hν true (X.finalBin α.2)).isOpen_extractDomain α.1.val)
        ((X.rawPres _ hν true (X.finalBin α.2)).analyticOnNhd_extract α.1.val _ α.2)
  else zeroLifted (FlagLift F) (n + k)

/-- The exponents of products of the arguments of all nonnegative-charge presentations. -/
def monoid : Set (Retest.FlagExponent m) :=
  (AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
    e = exponentOfCoordinates m ((X.basePres ν hν).exponent t)} : Set (Retest.FlagExponent m))

/-- The cutoff rules: one auxiliary rule per independent coordinate, on the chart domain. -/
def rule (i : Fin (n + k)) : LiftedFunction (FlagLift F) (n + k) :=
  smoothLifted (FlagLift F) (n + k) {x | complexOrdinaryPart x ∈ X.extension.domain} (coordinateRule i)
    (isOpen_complexOrdinaryPreimage X.extension.domain_open)
    (contDiff_coordinateRule i).contDiffOn

end MixedWeightedChart

end Hilbert16.MixedLayers
