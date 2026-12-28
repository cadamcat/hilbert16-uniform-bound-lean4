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
import Hilbert16.Blueprint.Systems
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
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.ChargeCohortResponses
import Hilbert16.RawPackets.ChartCohortProvenance
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ConcreteChartFrameCohortSources
import Hilbert16.RawPackets.LayerCohortResponses
import Hilbert16.RawPackets.StableCohortResponses
import Hilbert16.RawPackets.WeightedCohortResponses
/-! # Original dispersals of selected chart-frame plans

The selected packet retains the original dispersal and its actual chart
shrink, before restriction hides the plan's construction. Both the full
cohort source and the exact restricted core and plan refer to that packet.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}

/-- The original dispersal, its actual shrink and the resulting selected
packet have the same restricted core and whole plan. -/
structure ChartFrameCohortPlanTrace (X : ChartDispersal A word array E)
    (Q : ChartFramePacket A word E' V) where
  shrink : X.toFlagRawJet.ChartShrink E'
  free : shrink.free = V
  source : ChartFrameCohortSource Q array
  core : Q.core = shrink.jet.toCore X.nodes_pos
  plan : HEq Q.data.plan (X.restrictPlan shrink)
  /-- The actual restricted source and its whole selected datum precede all
  later finite requests. Primitive identification may select the complete
  datum of its identified source, retaining the whole finite plan.
  Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
  selectedDatum : ∃ Y : ChartDispersal A word array E',
    Y.toFlagRawJet = shrink.jet ∧
    HEq Y.plan (X.restrictPlan shrink) ∧
    ChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
    (∀ sign α (r : (Y.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (Y.toFlagRawJet.raw sign α).domain r →
        ∃ s, (Y.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (Y.toFlagRawJet.raw sign α).domain s) ∧
    ∃ W : PacketRegimeWitness Y.core,
      Q.core = Y.core ∧ HEq Q.data (ChartDispersal.suppliedFreePacketDataOf Y W)

/-- The same fixed dispersal supplies its trace at every allowed chart and
free-room restriction, together with all the original packet conclusions. -/
def ChartFramedWithCohortPlanTrace (X : ChartDispersal A word array E) : Prop :=
  ∀ E' : FlagChartExtension C, E'.Inside E →
  ∀ V : Set (Space k), IsOpen V → V ⊆ X.freeDomain →
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
    ∃ Q : ChartFramePacket A word E' V,
      Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Nonempty (ChartFrameCohortPlanTrace X Q)

end Hilbert16.RawPackets

namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- Keep the exact original-plan restriction on the same packet selected by
the full cohort-source construction. -/
theorem exists_chartFramePacket_inside_with_cohortPlanTrace
    (X : ChartDispersal A word array E)
    (hsource : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound)
    (hretag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s)
    {E' : FlagChartExtension C} (hE' : E'.Inside E)
    {V : Set (Space k)} (hVopen : IsOpen V) (hV : V ⊆ X.freeDomain)
    (hVref : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ Q : ChartFramePacket A word E' V,
      Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Nonempty (ChartFrameCohortPlanTrace X Q) := by
  let S : X.toFlagRawJet.ChartShrink E' :=
    { inside := hE'
      free := V
      free_open := hVopen
      free_subset := hV
      free_reference := hVref }
  obtain ⟨Y, hfree, hjet, hplanY, _, _, _, hsourceY⟩ :=
    X.exists_restrict_with_cohortSource S hsource
  obtain ⟨Q, hcore, hplan, hrooms, harray, htransitions, hlabels, huses,
      hgrowth, hq, hw, _, _, _, _, W, hdata⟩ :=
    Y.exists_chartFramePacket_with_growthSource_and_completeSourceRetention
  have hretagY : ∀ sign α (r : (Y.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (Y.toFlagRawJet.raw sign α).domain r →
        ∃ s, (Y.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (Y.toFlagRawJet.raw sign α).domain s := by
    rw [hjet]
    exact hretag
  change Y.freeDomain = V at hfree
  rw [← hfree]
  refine ⟨Q, harray, htransitions, hlabels, huses, ⟨{
    shrink := S
    free := hfree.symm
    source := ?_
    core := ?_
    plan := hplan.trans hplanY
    selectedDatum := ⟨Y, hjet, hplanY, hsourceY, hretagY, W, hcore, hdata⟩ }⟩⟩
  · exact ⟨Y, hcore, hplan, hrooms, hgrowth, hq, hw, hretagY, hsourceY⟩
  · rw [hcore]
    change Y.toFlagRawJet.toCore Y.nodes_pos = S.jet.toCore X.nodes_pos
    simp only [hjet]

/-- Retain the original dispersal before any smaller chart and free room
are selected. The construction uses the same full cohort-source inputs. -/
theorem chartFramed_with_cohortPlanTrace
    (X : ChartDispersal A word array E)
    (hsource : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound)
    (hretag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s) :
    ChartFramedWithCohortPlanTrace X :=
  fun _ hE _ hopen hV href =>
    X.exists_chartFramePacket_inside_with_cohortPlanTrace hsource hretag hE hopen hV href

end Hilbert16.OneRateLayers.ChartDispersal

namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.OneRateLayers Hilbert16.MixedLayers

/-- The layer trace keeps the actual canonical layer plan before restriction. -/
theorem layer_chartFramed_with_cohortPlanTrace {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) :
    ChartFramedWithCohortPlanTrace (layerChartDispersal X C hC A word
      (layer_chartColumnStructure X C hC A word)) :=
  (layerChartDispersal X C hC A word
    (layer_chartColumnStructure X C hC A word)).chartFramed_with_cohortPlanTrace
      (layer_cohortPlannedResponses X C hC A word)
      (layerJet_raw_domain_retag X C hC A word)

/-- The stable trace keeps the actual canonical stable plan before restriction. -/
theorem stable_chartFramed_with_cohortPlanTrace {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) :
    ChartFramedWithCohortPlanTrace (stableChartDispersal X C hC A word
      (stable_chartColumnStructure X C hC A word)) :=
  (stableChartDispersal X C hC A word
    (stable_chartColumnStructure X C hC A word)).chartFramed_with_cohortPlanTrace
      (stable_cohortPlannedResponses X C hC A word)
      (stableJet_raw_domain_retag X C hC A word)

/-- The weighted trace keeps the actual jet-order-two plan before restriction. -/
theorem weighted_chartFramed_with_cohortPlanTrace
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
    (X : MixedWeightedChart word A) :
    ChartFramedWithCohortPlanTrace (X.dispersal X.array rfl) :=
  (X.dispersal X.array rfl).chartFramed_with_cohortPlanTrace
    (X.cohortPlannedResponses X.array rfl) (X.raw_domain_retag X.array)

/-- The charge trace keeps the actual canonical charge plan before restriction. -/
theorem charge_chartFramed_with_cohortPlanTrace
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {G : MixedTreeCoefficients S} {c₀ : ℝ}
    {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
    (X : MixedChargeChart G c₀ word A) :
    ChartFramedWithCohortPlanTrace (X.dispersal X.array rfl) :=
  (X.dispersal X.array rfl).chartFramed_with_cohortPlanTrace
    (X.cohortPlannedResponses X.array rfl) (X.raw_domain_retag X.array)

end Hilbert16.RawPackets
