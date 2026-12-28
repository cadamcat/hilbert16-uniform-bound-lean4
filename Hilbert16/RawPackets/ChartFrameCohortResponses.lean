import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
/-! # Common-threshold responses of retained chart packets

The concrete recipe follows the selected packet's core, plan, room predicate
and growth bound. Context and member coverage are supplied on the same family
before one response restricts its rooms.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–70,90–158`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {Cr : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model Cr} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension Cr} {V : Set (Space k)}

/-- A response recipe on the actual packet plan keeps the original truncations,
growth and chart backgrounds together with common member coverage and readiness.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–70,90–158`. -/
abbrev ChartFrameCohortResponses (hE : FlagChartRegular E)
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

/-- Transfer the concrete response recipe through the identities retained by
the packet factory. Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem chartDispersal_cohortFrameResponses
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
    (recipe : ChartCohortPlannedResponses X.toFlagRawJet X.nodes_pos X.plan X.growthBound) :
    ChartFrameCohortResponses hE core plan rooms growth := by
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
  obtain ⟨response, window, htransition, hbackground, hgrowth', hrooms',
      ⟨seed₀, hreeval⟩, hcoverage, hready, hkeep⟩ :=
    recipe β member R ι T hT hrooms seed H hH hcontext hmembers
  have hbackground' : ∀ i, ChartFrameBackgroundEvaluation E hE (response.evaluation i) := by
    intro i
    refine ⟨fun sign j z hz => ⟨
      ((response.family.test i).room_ordinary_range hz).1,
      X.ordinary_chart R ((response.family.test i).room_ordinary_range hz).2⟩, ?_⟩
    intro l sign α word z hz
    exact (hreeval i).backgroundRaw_jet l sign α word z hz
  exact ⟨response, window, htransition, hbackground, hgrowth', hrooms', hbackground', hcoverage, hready, hkeep⟩

/-- The source attached to the selected packet supplies its common-threshold
response recipe on that packet's literal plan and room predicate.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem ChartFrameCohortSource.responses {Q : ChartFramePacket A word E V}
    (source : ChartFrameCohortSource Q array) :
    ChartFrameCohortResponses Q.regular Q.core Q.data.plan Q.data.familyRooms Q.growthBound := by
  obtain ⟨X, hcore, hplan, hrooms, hgrowth, _, _, _, recipe⟩ := source
  exact chartDispersal_cohortFrameResponses X Q.regular Q.core Q.data.plan Q.data.familyRooms
    Q.growthBound hcore hplan hrooms hgrowth recipe

end Hilbert16.RawPackets
