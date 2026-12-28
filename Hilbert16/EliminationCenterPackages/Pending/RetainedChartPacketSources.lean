import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.NativeCohortRetainedSources
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.RestrictedRetainedChartResponses
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartCohortProvenance
import Hilbert16.RawPackets.ChartFrameCohortResponses
/-! # Selected chart packets with retained response restrictions

The actual restricted source supplies the selected packet's whole datum,
plan, room predicate and growth metadata. Its exact response restrictions
survive transfer to that packet's literal plan and tests.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {Cr : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model Cr} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension Cr} {V : Set (Space k)}

/-- The actual packet recipe keeps its exact start restriction, truncations,
growth and chart backgrounds with common cohort coverage and readiness.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–70,90–158`. -/
abbrev RetainedChartFrameCohortResponses (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (plan R).working ι → Prop)
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  (∀ R, (plan R).working.ordinary.larger ⊆ E.domain) ∧
  (∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
      rooms R ι T → ∀ i, ChartTestRooms E (T.test i)) ∧
  ∀ (β : Type) (member : β → PacketCore (FlagLift F) F n b)
    (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons → rooms R ι T →
    ∀ seed : ∀ i, PacketFlagEvaluation core (T.test i),
    ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) →
      (∀ i, ChartRawCovered core.toPacketAtlas (T.test i) H) →
      (∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H) →
    ∃ response : FlagPacketResponse T seed,
      ∃ (start anchor : ι → ℝ),
        (∀ i, PacketTestStartRestriction (T.test i) (response.family.test i)
          (start i) (anchor i)) ∧
      response.CoversSeedWindow ∧
      (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
        (plan R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth response.family response.evaluation L (growth L)) ∧
      (∀ i, ChartTestRooms E (response.family.test i)) ∧
      (∀ i, ChartFrameBackgroundEvaluation E hE (response.evaluation i)) ∧
      (∀ c i, ChartRawCovered (member c).toPacketAtlas (response.family.test i) H) ∧
      (∀ i sign j z, z ∈ ((response.family.test i).geometry.room sign j).domain →
        H.Ready (response.family.test i).path z.re) ∧
      response.KeepsJoins

/-- Transfer the exact response restriction through the retained core,
whole plan, room predicate and growth identities of the packet factory. Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem chartDispersal_cohortRetainedFrameResponses
    (X : ChartDispersal A word array E) (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (plan R).working ι → Prop)
    (growth : PacketRequest m n k b → ℝ)
    (hcore : core = X.core) (hplan : HEq plan X.plan)
    (hrooms : HEq rooms (fun (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)))
    (hgrowth : growth = X.growthBound)
    (recipe : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    RetainedChartFrameCohortResponses hE core plan rooms growth := by
  subst core
  have hp : plan = X.plan := eq_of_heq hplan
  subst plan
  have hr : rooms = (fun (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) := eq_of_heq hrooms
  subst rooms
  subst growth
  refine ⟨X.ordinary_chart, fun _ _ _ h => h, ?_⟩
  intro β member R ι T hT hrooms seed H hH hcontext hmembers
  obtain ⟨response, start, anchor, restriction, window, htransition, hbackground, hgrowth', hrooms',
      ⟨seed₀, hreeval⟩, hcoverage, hready, hkeep⟩ :=
    recipe β member R ι T hT hrooms seed H hH hcontext hmembers
  have hbackground' : ∀ i, ChartFrameBackgroundEvaluation E hE (response.evaluation i) := by
    intro i
    refine ⟨fun sign j z hz => ⟨
      ((response.family.test i).room_ordinary_range hz).1,
      X.ordinary_chart R ((response.family.test i).room_ordinary_range hz).2⟩, ?_⟩
    intro l sign α word z hz
    exact (hreeval i).backgroundRaw_jet l sign α word z hz
  exact ⟨response, start, anchor, restriction, window, htransition, hbackground,
    hgrowth', hrooms', hbackground', hcoverage, hready, hkeep⟩


/-- Existing response readers may forget only the extra restriction witness.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem RetainedChartFrameCohortResponses.toCohortResponses
    {hE : FlagChartRegular E} {core : PacketCore (FlagLift F) F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
    {rooms : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (plan R).working ι → Prop}
    {growth : PacketRequest m n k b → ℝ}
    (h : RetainedChartFrameCohortResponses hE core plan rooms growth) :
    ChartFrameCohortResponses hE core plan rooms growth := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro β member R ι T hT hrooms seed H hH hcontext hmembers
  obtain ⟨response, start, anchor, restriction, spec⟩ :=
    h.2.2 β member R ι T hT hrooms seed H hH hcontext hmembers
  exact ⟨response, spec⟩

end Hilbert16.RawPackets

namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- The selected packet, its actual restricted source and its complete datum
share the same raw jet, whole plan and numerical growth data. Choices precede
all finite response requests; starts may depend on a family member.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
private def retainedChartPacketProductionAt (X : ChartDispersal A word array E)
    (S : X.toFlagRawJet.ChartShrink E') (V : Set (Space k)) : Prop :=
  ∃ Q : ChartFramePacket A word E' V,
    ∃ Y : ChartDispersal A word array E',
      Y.freeDomain = V ∧ Y.toFlagRawJet = S.jet ∧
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

/-- The actual packet source uses the requested free room. Its payload is
polymorphic in that room so the constructor's equality reindexes the
selected packet without changing its core or datum.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
def RetainedChartPacketProduction (X : ChartDispersal A word array E)
    (S : X.toFlagRawJet.ChartShrink E') : Prop :=
  retainedChartPacketProductionAt X S S.free

/-- Reuse the actual restricted-dispersal and complete packet factories.
The stronger recipe is transported on that same selected packet; the free
room is reindexed using the constructor's own equality.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem exists_chartFramePacket_with_retainedSource
    (X : ChartDispersal A word array E) (S : X.toFlagRawJet.ChartShrink E')
    (recipe : RetainedChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound)
    (retag : ∀ sign α (r : (X.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (X.toFlagRawJet.raw sign α).domain r →
        ∃ s, (X.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (X.toFlagRawJet.raw sign α).domain s) :
    RetainedChartPacketProduction X S := by
  obtain ⟨Y, hfree, hjet, hplanY, hgrowthY, hjetY, hsideY, recipeY⟩ :=
    X.exists_restrict_with_retainedCohortSource S recipe
  obtain ⟨Q, hcore, hplan, hrooms, harray, htransitions, hlabels, huses,
      hgrowth, hjetOrder, hsideWeight, hstarts, hrebase, hdataGrowth, hresponse, W, hdata⟩ :=
    Y.exists_chartFramePacket_with_growthSource_and_completeSourceRetention
  have retagY : ∀ sign α (r : (Y.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (Y.toFlagRawJet.raw sign α).domain r →
        ∃ s, (Y.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (Y.toFlagRawJet.raw sign α).domain s := by
    rw [hjet]
    exact retag
  have frames := chartDispersal_cohortRetainedFrameResponses Y Q.regular Q.core
    Q.data.plan Q.data.familyRooms Q.growthBound hcore hplan hrooms hgrowth recipeY
  have states := retainedChartRecipe_registeredResponses Y W recipeY
  unfold RetainedChartPacketProduction
  rw [← hfree]
  exact ⟨Q, Y, rfl, hjet, hplanY, hgrowthY, hjetY, hsideY, recipeY, retagY,
    hcore, hplan, hrooms, harray, htransitions, hlabels, huses, hgrowth,
    hjetOrder, hsideWeight, hstarts, hrebase, hdataGrowth, hresponse,
    frames, W, hdata, states⟩

end Hilbert16.OneRateLayers.ChartDispersal
