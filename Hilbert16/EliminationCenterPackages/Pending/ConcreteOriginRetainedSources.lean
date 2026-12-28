import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.IdentifiedRetainedChartResponses
import Hilbert16.EliminationCenterPackages.Pending.NativeCohortRetainedSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # Retained responses from concrete dispersal origins

The native construction data supply the exact response restrictions and
retagging before a smaller chart or packet is selected. Primitive
identification transports those data on the same retained raw functions.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122;
06-additive.tex:1209–1265,1690–1748; 07-regular.tex:558–612;
08-mixed.tex:438–478,1138–1190,1380–1423.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {D : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension D} {X : ChartDispersal A word array E}

/-- Every native origin supplies the stronger recipe on its actual whole
plan and growth function, also through retained primitive identifications.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122;
06-additive.tex:1209–1265,1690–1748; 07-regular.tex:558–612;
08-mixed.tex:438–478,1138–1190,1380–1423. -/
theorem ConcreteChartDispersalOrigin.retainedResponses
    (origin : ConcreteChartDispersalOrigin X) :
    RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound := by
  induction origin with
  | @layer K S Rct N B Φ Xd Cc hC Ad word =>
    exact layer_cohortRetainedResponses Xd Cc hC Ad word
  | @stable K S N B Φ Xd Cc hC Ad word =>
    exact stable_cohortRetainedResponses Xd Cc hC Ad word
  | @weighted K S Cc word Ad Xd _ _ =>
    exact Xd.cohortRetainedResponses Xd.array rfl
  | @charge K S Cc G c₀ word Ad Xd _ =>
    exact Xd.cohortRetainedResponses Xd.array rfl
  | @additive K model hmodel Xd A word =>
    exact canonicalAdditive_cohortRetainedResponses hmodel Xd A word
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 source A1 word1 agreement ih =>
    exact X0.cohortRetainedResponses_reidentifyPrimitive A1 word1 agreement ih

/-- Covered raw points admit every prescribed flag lift for the actual
native origin. Primitive identification preserves the whole raw function.
Source: 03-separation.tex:106–112; 04-calculus.tex:95–122. -/
theorem ConcreteChartDispersalOrigin.raw_retag
    (origin : ConcreteChartDispersalOrigin X) :
    ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s := by
  induction origin with
  | @layer K S Rct N B Φ Xd Cc hC Ad word =>
    exact layerJet_raw_domain_retag Xd Cc hC Ad word
  | @stable K S N B Φ Xd Cc hC Ad word =>
    exact stableJet_raw_domain_retag Xd Cc hC Ad word
  | @weighted K S Cc word Ad Xd _ _ =>
    exact Xd.raw_domain_retag Xd.array
  | @charge K S Cc G c₀ word Ad Xd _ =>
    exact Xd.raw_domain_retag Xd.array
  | @additive K model hmodel Xd A word =>
    exact (canonicalAdditivePrefixEstimates hmodel Xd A word).raw_domain_retag
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 source A1 word1 agreement ih =>
    have hraw : (X0.reidentifyPrimitive A1 word1 agreement).raw = X0.raw :=
      congrArg (fun J : FlagRawJet A1 word1 array E => J.raw)
        (X0.reidentifyPrimitiveData A1 word1 agreement).jet
    rw [hraw]
    exact ih

/-- The native origin supplies both operands of the actual retained packet
factory, before every finite response request on the selected packet.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem ConcreteChartDispersalOrigin.retainedPacketProduction
    (origin : ConcreteChartDispersalOrigin X) (shrink : X.toFlagRawJet.ChartShrink E') :
    ChartDispersal.RetainedChartPacketProduction X shrink :=
  X.exists_chartFramePacket_with_retainedSource shrink origin.retainedResponses origin.raw_retag

/-- The original concrete library source fixes its native origin first.
That origin supplies retained packets for all allowed chart shrinks,
without an additional response or retagging premise.
Source: 04-calculus.tex:95–122; 11-counting.tex:838–871. -/
theorem ChartFramedWithConcretePlanSource.retainedNativePackets
    (source : ChartFramedWithConcretePlanSource A word array) :
    ∃ (E₀ : FlagChartExtension D) (X₀ : ChartDispersal A word array E₀),
      ConcreteChartDispersalOrigin X₀ ∧ ChartFramedWithCohortPlanTrace X₀ ∧
        ∀ (E' : FlagChartExtension D) (shrink : X₀.toFlagRawJet.ChartShrink E'),
          ChartDispersal.RetainedChartPacketProduction X₀ shrink := by
  obtain ⟨E₀, X₀, origin, trace⟩ := source
  exact ⟨E₀, X₀, origin, trace, fun _ shrink => origin.retainedPacketProduction shrink⟩

end Hilbert16.RawPackets
