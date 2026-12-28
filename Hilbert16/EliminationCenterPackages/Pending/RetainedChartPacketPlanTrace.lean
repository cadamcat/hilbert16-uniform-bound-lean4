import Hilbert16.Blueprint.Controls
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
import Hilbert16.EliminationCenterPackages.Pending.ConcreteOriginRetainedSources
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.RestrictedRetainedChartResponses
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # Retained packet sources with their original plan traces

The native origin selects one restricted packet and retains its complete
source metadata together with the original plan trace on that same packet.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets
  Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- A single selected packet has its original trace and the stronger source
recipe, whole datum and growth metadata before later finite requests.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
def RetainedChartPacketTraceProduction (X : ChartDispersal A word array E)
    (S : X.toFlagRawJet.ChartShrink E') : Prop :=
  ∃ Q : ChartFramePacket A word E' S.free,
    ∃ trace : ChartFrameCohortPlanTrace X Q, trace.shrink = S ∧
    ∃ Y : ChartDispersal A word array E',
      Y.freeDomain = S.free ∧ Y.toFlagRawJet = S.jet ∧
      HEq Y.plan (X.restrictPlan S) ∧ Y.growthBound = X.growthBound ∧
      Y.growthJetOrder = X.growthJetOrder ∧ Y.growthSideWeight = X.growthSideWeight ∧
      RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
      (∀ sign α (r : (Y.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
        x ∈ (Y.toFlagRawJet.raw sign α).domain r →
          ∃ s, (Y.toFlagRawJet.raw sign α).tag s = t ∧
            x ∈ (Y.toFlagRawJet.raw sign α).domain s) ∧
      Q.core = Y.core ∧ HEq Q.data.plan Y.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (Y.plan R).working ι) =>
        ∀ i, ChartTestRooms E' (T.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Q.growthBound = Y.growthBound ∧
      Q.growthJetOrder = Y.growthJetOrder ∧ Q.growthSideWeight = Y.growthSideWeight ∧
      CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = Y.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse Y) ∧
      RetainedChartFrameCohortResponses Q.regular Q.core Q.data.plan Q.data.familyRooms Q.growthBound ∧
      ∃ W : PacketRegimeWitness Y.core,
        HEq Q.data (suppliedFreePacketDataOf Y W) ∧ RegisteredRetainedSourceResponses Y W

end Hilbert16.OneRateLayers.ChartDispersal

namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers ChartDispersal

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {X : ChartDispersal A word array E}

/-- Construct the original trace on the very packet selected by the native
retained-source factory. Its own restricted source supplies every field.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem ConcreteChartDispersalOrigin.retainedPacketTraceProduction
    (origin : ConcreteChartDispersalOrigin X) (S : X.toFlagRawJet.ChartShrink E') :
    RetainedChartPacketTraceProduction X S := by
  obtain ⟨Q, Y, hfree, hjet, hplanY, hgrowthY, hjetY, hsideY, recipeY, retagY,
      hcore, hplan, hrooms, harray, htransitions, hlabels, huses, hgrowth,
      hjetOrder, hsideWeight, hstarts, hrebase, hdataGrowth, hresponse,
      frames, W, hdata, states⟩ := origin.retainedPacketProduction S
  let trace : ChartFrameCohortPlanTrace X Q := {
    shrink := S
    free := rfl
    source := ⟨Y, hcore, hplan, hrooms, hgrowth, hjetOrder, hsideWeight,
      retagY, recipeY.toPlannedResponses⟩
    core := by
      rw [hcore]
      change Y.toFlagRawJet.toCore Y.nodes_pos = S.jet.toCore X.nodes_pos
      simp only [hjet]
    plan := hplan.trans hplanY
    selectedDatum := ⟨Y, hjet, hplanY, recipeY.toPlannedResponses, retagY, W, hcore, hdata⟩ }
  exact ⟨Q, trace, rfl, Y, hfree, hjet, hplanY, hgrowthY, hjetY, hsideY, recipeY, retagY,
    hcore, hplan, hrooms, harray, htransitions, hlabels, huses, hgrowth,
    hjetOrder, hsideWeight, hstarts, hrebase, hdataGrowth, hresponse,
    frames, W, hdata, states⟩

/-- A native origin supplies the same-packet trace at every allowed chart
and free-room restriction, without an extra recipe or retagging premise.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem ConcreteChartDispersalOrigin.exists_chartFramePacket_inside_with_retainedCohortPlanTrace
    (origin : ConcreteChartDispersalOrigin X) (hE : E'.Inside E)
    {V : Set (Space k)} (hVopen : IsOpen V) (hV : V ⊆ X.freeDomain)
    (hVref : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    let S : X.toFlagRawJet.ChartShrink E' :=
      { inside := hE, free := V, free_open := hVopen, free_subset := hV, free_reference := hVref }
    RetainedChartPacketTraceProduction X S :=
  origin.retainedPacketTraceProduction _

/-- The original library source fixes its native dispersal before all
smaller charts. Each choice keeps its trace and complete stronger source
on one packet, with no equality assumed between separate packet choices.
Source: 04-calculus.tex:95–122; 11-counting.tex:838–871. -/
theorem ChartFramedWithConcretePlanSource.retainedNativePacketTraces
    (source : ChartFramedWithConcretePlanSource A word array) :
    ∃ (E₀ : FlagChartExtension C) (X₀ : ChartDispersal A word array E₀),
      ConcreteChartDispersalOrigin X₀ ∧ ChartFramedWithCohortPlanTrace X₀ ∧
        ∀ (E' : FlagChartExtension C) (shrink : X₀.toFlagRawJet.ChartShrink E'),
          RetainedChartPacketTraceProduction X₀ shrink := by
  obtain ⟨E₀, X₀, origin, trace⟩ := source
  exact ⟨E₀, X₀, origin, trace, fun _ shrink => origin.retainedPacketTraceProduction shrink⟩

end Hilbert16.RawPackets
