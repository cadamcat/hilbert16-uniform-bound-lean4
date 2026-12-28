import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeDispersal
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.MixedForwardRoom
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.AdditiveCohortResponses
import Hilbert16.RawPackets.ChargeCohortResponses
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ConcreteChartFrameCohortSources
import Hilbert16.RawPackets.LayerCohortResponses
import Hilbert16.RawPackets.StableCohortResponses
import Hilbert16.RawPackets.WeightedCohortResponses
/-! # Forward free rooms of chart-frame cohort sources -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets Hilbert16.OneRateLayers Hilbert16.AdditiveA Hilbert16.MixedLayers
open Set Filter

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}

/-- The free room selected by the concrete cohort retains the forward
test tails of the parent chart. The same selection supplies the packets
on every fitting smaller frame. Source: 03-separation.tex:78–112;
04-calculus.tex:90–158; 11-counting.tex:838–871. -/
def ForwardFreeRoomCohort (A : PrimitiveFlagMap model C) (word : List (Fin a))
    (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : FlagChartExtension C) (V₀ : Set (Space k)), IsOpen V₀ ∧
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V₀) ∧
    (ForwardFreeSet F b C.freeDomain → ForwardFreeSet F b V₀) ∧
    ∀ E : FlagChartExtension C, E.Inside E₀ →
    ∀ V : Set (Space k), IsOpen V → V ⊆ V₀ →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket A word E V,
        Q.core.tree.array = array ∧
        (∀ t, Q.core.transitionDomains t = []) ∧
        (∀ x, Q.core.labelDomains x = []) ∧
        (∀ u, Q.core.useDomains u = []) ∧ ChartFrameCohortSource Q array

/-- Project the original cohort source using the same witnesses. -/
theorem ForwardFreeRoomCohort.cohortSource (h : ForwardFreeRoomCohort A word array) :
    ChartFramedWithCohortSource A word array := by
  obtain ⟨E, V, openV, reference, _, supply⟩ := h
  exact ⟨E, V, openV, reference, supply⟩

/-- A dispersal supplies the smaller packets and the forward law on
its literal free room. Source: 04-calculus.tex:90–158. -/
theorem forwardFreeRoomCohort_of_dispersal {E₀ : FlagChartExtension C}
    (X : ChartDispersal A word array E₀)
    (forward : ForwardFreeSet F b C.freeDomain → ForwardFreeSet F b X.freeDomain)
    (response : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound)
    (retag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s) :
    ForwardFreeRoomCohort A word array :=
  ⟨E₀, X.freeDomain, X.freeDomain_open, X.reference_free, forward,
    fun _ inside _ openV subset reference => X.exists_chartFramePacket_inside_with_cohortSource
      response retag inside openV subset reference⟩

/-- The additive dispersal keeps the full free room of its parent chart.
Source: 06-additive.tex:1209–1748; 04-calculus.tex:90–158. -/
theorem additive_forwardFreeRoomCohort (model_case : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (A : PrimitiveFlagMap model C) (word : List (Fin a)) :
    ForwardFreeRoomCohort A word (additiveATerminalArray X.terminal A word) :=
  forwardFreeRoomCohort_of_dispersal (additiveChartDispersal model_case X A word) id
    (additive_cohortPlannedResponses model_case X A word)
    (exists_additiveDispersalPieces model_case X A word).choose_spec.choose_spec.2.2.2.2.1.raw_domain_retag

/-- The layer dispersal keeps the full free room of its parent chart.
Source: 07-regular.tex:433–641; 04-calculus.tex:90–158. -/
theorem layer_forwardFreeRoomCohort {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (certificate : LayerCertificate K S)
    (compatible : B.Compatible certificate)
    (A : PrimitiveFlagMap (.layer S certificate) C) (word : List (Fin a)) :
    ForwardFreeRoomCohort A word (layerExtractedArray X certificate A word) :=
  forwardFreeRoomCohort_of_dispersal
    (layerChartDispersal X certificate compatible A word
      (layer_chartColumnStructure X certificate compatible A word)) id
    (layer_cohortPlannedResponses X certificate compatible A word)
    (layerJet_raw_domain_retag X certificate compatible A word)

/-- The stable dispersal keeps the full free room of its parent chart.
Source: 07-regular.tex:433–641; 04-calculus.tex:90–158. -/
theorem stable_forwardFreeRoomCohort {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (certificate : StableCertificate K S)
    (compatible : B.Compatible certificate)
    (A : PrimitiveFlagMap (.stable S certificate) C) (word : List (Fin a)) :
    ForwardFreeRoomCohort A word (stableExtractedArray X certificate A word) :=
  forwardFreeRoomCohort_of_dispersal
    (stableChartDispersal X certificate compatible A word
      (stable_chartColumnStructure X certificate compatible A word)) id
    (stable_cohortPlannedResponses X certificate compatible A word)
    (stableJet_raw_domain_retag X certificate compatible A word)

/-- The actual comparable charge chart supplies the forward law and its
canonical packets on fitting smaller frames.
Source: 08-mixed.tex:100–305,438–517; 04-calculus.tex:90–158. -/
theorem charge_forwardFreeRoomCohort {S : MixedSpec} {certificate : MixedCertificate K S}
    {G : MixedTreeCoefficients S} {c₀ : ℝ} {A : PrimitiveFlagMap (.mixed S certificate) C}
    (X : MixedChargeChart G c₀ word A) : ForwardFreeRoomCohort A word X.array :=
  forwardFreeRoomCohort_of_dispersal (X.dispersal X.array rfl) (chargeMixed_forwardFreeSet X)
    (X.cohortPlannedResponses X.array rfl) (X.raw_domain_retag X.array)

/-- A weighted chart whose free room has been retained by its passage
construction supplies the law on the rooms of its actual subsequent
packets. Source: 08-mixed.tex:519–1225; 04-calculus.tex:90–158. -/
theorem weighted_forwardFreeRoomCohort {S : MixedSpec} {certificate : MixedCertificate K S}
    {A : PrimitiveFlagMap (.mixed S certificate) C} (X : MixedWeightedChart word A)
    (forward : ForwardFreeSet F b C.freeDomain → ForwardFreeSet F b X.freeDomain) :
    ForwardFreeRoomCohort A word X.array :=
  forwardFreeRoomCohort_of_dispersal (X.dispersal X.array rfl) forward
    (X.cohortPlannedResponses X.array rfl) (X.raw_domain_retag X.array)

#print axioms additive_forwardFreeRoomCohort
#print axioms layer_forwardFreeRoomCohort
#print axioms stable_forwardFreeRoomCohort
#print axioms charge_forwardFreeRoomCohort
#print axioms weighted_forwardFreeRoomCohort

end Hilbert16.LocalElimination
