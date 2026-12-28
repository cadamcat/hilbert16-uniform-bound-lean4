import Hilbert16.AdditiveA.ChargeData
import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.AdditiveRawBranches
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.PrimitiveRawBranches
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.Retest.FormalArray
/-! # Raw representative copies on selected chart frames -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.MixedLayers
  Hilbert16.InversePackets.DatumEstimates Hilbert16.RawPacketCovers

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension D} {V : Set (Space k)}

private def RawRepresentations (g : LiftedFunction (FlagLift F) (n + k)) : Prop :=
  (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
    ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
      g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r

private theorem weightedRaw_representations {S : MixedSpec} {C : MixedCertificate K S}
    {A : PrimitiveFlagMap (.mixed S C) D} (X : MixedWeightedChart word A)
    (sign : Bool) (α : PacketLabel m) :
    RawRepresentations (n := n) (k := k) ((X.jet array).raw sign α) := by
  classical
  change RawRepresentations (n := n) (k := k)
    (mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign α)
  unfold mixedRaw
  split_ifs
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · unfold MixedWeightedChart.prefixRaw
    split_ifs <;> exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩

private theorem chargeRaw_representations {S : MixedSpec} {C : MixedCertificate K S}
    {G : MixedTreeCoefficients S} {c₀ : ℝ}
    {A : PrimitiveFlagMap (.mixed S C) D} (X : MixedChargeChart G c₀ word A)
    (sign : Bool) (α : PacketLabel m) :
    RawRepresentations (n := n) (k := k) ((X.jet array).raw sign α) := by
  classical
  change RawRepresentations (n := n) (k := k)
    (mixedRaw (mixedCentral X.passage X.data word) (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign α)
  unfold mixedRaw
  split_ifs
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · unfold MixedChargeChart.prefixRaw
    split_ifs <;> exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The concrete raw formulas have the same domain and value at every
representative. Every flag tag represents those same formulas.
Source: 04-calculus.tex:93–100; 06-additive.tex:1209–1434;
07-regular.tex:449–509; 08-mixed.tex:438–517,1138–1225. -/
theorem ConcreteChartDispersalOrigin.raw_representations
    {X : ChartDispersal A word array E} (origin : ConcreteChartDispersalOrigin X) :
    ∀ sign α, let g := X.toFlagRawJet.raw sign α
      (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  induction origin with
  | @layer K S R N B Φ X C hC A word =>
    intro sign α
    exact (layerRawJet_representations X C hC A word _ _ _ sign α)
  | @stable K S N B Φ X C hC A word =>
    intro sign α
    exact (stableRawJet_representations X C hC A word _ _ _ sign α)
  | @weighted K S C word A X _ _ =>
    exact weightedRaw_representations (array := X.array) X
  | @charge K S C G c₀ word A X _ =>
    exact chargeRaw_representations (array := X.array) X
  | @additive K model hmodel X A word =>
    intro sign α
    exact (additivePrefixJet_representations hmodel X A word sign α)
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 origin A1 word1 agreement ih =>
    have raw : (X0.reidentifyPrimitive A1 word1 agreement).raw = X0.raw :=
      congrArg (fun J : FlagRawJet A1 word1 array E => J.raw)
        (X0.reidentifyPrimitiveData A1 word1 agreement).jet
    rw [raw]
    exact ih

theorem ConcreteChartDispersalOrigin.raw_representative_copies
    {X : ChartDispersal A word array E} (origin : ConcreteChartDispersalOrigin X) :
    ∀ sign α, let g := X.toFlagRawJet.raw sign α
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r :=
  fun sign α => (origin.raw_representations sign α).2

/-- The selected concrete chart preserves the common representative
domain and value of each original raw formula.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122. -/
theorem ChartFrameCohortPlanTrace.raw_representative_domains_and_values
    {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}
    (trace : ChartFrameCohortPlanTrace X Q) (origin : ConcreteChartDispersalOrigin X) :
    ∀ sign α, let g := Q.core.raw sign α
      ∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s := by
  rw [trace.core]
  exact fun sign α => (origin.raw_representations sign α).1

/-- The raw formulas transported from the concrete chart to the selected
frame have the same values at every representative.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122. -/
theorem ChartFrameCohortPlanTrace.raw_representative_values
    {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}
    (trace : ChartFrameCohortPlanTrace X Q) (origin : ConcreteChartDispersalOrigin X) :
    ∀ sign α, let g := Q.core.raw sign α
      ∀ r s : g.Representative, g.value r = g.value s :=
  fun sign α r s => (trace.raw_representative_domains_and_values origin sign α r s).2

/-- Restricting the chart keeps the selected packet's original raw atlas.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122. -/
theorem ChartFrameCohortPlanTrace.raw_representative_copies
    {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}
    (trace : ChartFrameCohortPlanTrace X Q) (origin : ConcreteChartDispersalOrigin X) :
    ∀ sign α, let g := Q.core.raw sign α
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  rw [trace.core]
  exact origin.raw_representative_copies

/-- The larger atomic frame adds item domains to the selected base core.
The original base's raw representatives still copy to every requested tag.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–122. -/
theorem AtomicFrameCohortConcretePlanSources.raw_representative_copies
    {extra : ℕ} {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}
    {X : AtomicFrameContext H} {P : AtomicFrameCohort X}
    (sources : AtomicFrameCohortConcretePlanSources P) :
    ∀ sign α, let g := X.packet.core.raw sign α
      ∀ (t : FlagLift H.signature) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  have core : (sources.original sources.base_index).packet.core = P.base.core :=
    congrArg Sigma.fst sources.base_core_data
  have raw : X.packet.core.raw = (sources.original sources.base_index).packet.core.raw := by
    rw [P.joint_core, core]
    rfl
  rw [raw]
  exact (sources.original sources.base_index).trace.raw_representative_copies
    (sources.original sources.base_index).origin

end Hilbert16.RawPackets

#print axioms Hilbert16.RawPackets.ConcreteChartDispersalOrigin.raw_representative_copies
#print axioms Hilbert16.RawPackets.ChartFrameCohortPlanTrace.raw_representative_domains_and_values
#print axioms Hilbert16.RawPackets.ChartFrameCohortPlanTrace.raw_representative_values
#print axioms Hilbert16.RawPackets.AtomicFrameCohortConcretePlanSources.raw_representative_copies
