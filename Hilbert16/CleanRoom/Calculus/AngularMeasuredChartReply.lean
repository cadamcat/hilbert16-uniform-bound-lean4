import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed rates of a chart reply

The growth estimate and safe-column read use the same bounds
as the rates and transition cuts of the planned reply.
Source: 03-separation.tex:91–112,142–205; 04-calculus.tex:42–77,90–158,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- A planned reply with specified numerical rates at one request. -/
def PlannedBoundsWithinAtPrecision (E : FlagChartExtension C) (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)))
    (width : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) (source join : ℝ) : Prop :=
  ∀ (O : PacketRequest m n k b), (plan R).working.Refines (O.withItems (plan R).working) →
    ∀ {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms →
    (∀ i, ChartTestRooms E ((A.withItems (plan R).working).test i)) →
    ∀ seed : ∀ i, PacketFlagEvaluation core ((A.withItems (plan R).working).test i),
    ∃ (Ev : ∀ i, PacketEvaluation core ((A.withItems (plan R).working).test i))
      (D : DifferentiatedPacketBounds (A.withItems (plan R).working) Ev),
      D.sourcePrecision = source ∧ D.joinPrecision = join ∧
      (∀ i, (Ev i).lift = (seed i).lift) ∧ (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) ∧
      (∀ t ht, (D.transition t ht).truncation =
        sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (core.backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (plan R).working) D ∧
      ∀ i u, (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
        GoodWindows (A.test i) O.collarWindowConstant
          (Icc (u - width O) (u + width O))
          (packetRealSourcePath (A.test i)) (Good R (seed i).lift) u →
        SafeColumn (Ev i) D.threshold D.constant u

/-- The precise planned bounds of a chart packet in its own frame. -/
abbrev PlannedChartBoundsAtPrecision (U : ChartFramePacket G word E V)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)))
    (width : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) (source join : ℝ) : Prop :=
  PlannedBoundsWithinAtPrecision E U.regular U.core U.data.plan Good width R source join

set_option maxHeartbeats 1300000 in
/-- Read the growth, cuts and safe columns of the same measured chart reply. -/
theorem ChartFramePacket.replyWithin_atPrecision {U : ChartFramePacket G word E V}
    {Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    {width : PacketRequest m n k b → ℝ}
    {R : PacketRequest m n k b} {source join : ℝ}
    (bounds : PlannedChartBoundsAtPrecision U Good width R source join)
    (O : PacketRequest m n k b)
    (J : PacketRequest m n k b) (planned : J = (U.data.plan R).working.lowerAngles O.maximumJoinEpsilon
      O.maximumJoinEpsilon_positive)
    (later : LaterRequestExtension J (O.withItems J))
    {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι) (angular : A.InAngularRooms)
    (seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation U.core ((A.withItems J).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) :
    ∃ (Ev : ∀ i, PacketEvaluation U.core ((A.withItems J).test i))
      (D : DifferentiatedPacketBounds (A.withItems J) Ev),
      D.sourcePrecision = source ∧ D.joinPrecision = join ∧
      (∀ e i, (Ev i).lift = (seed e i).lift) ∧
      (∀ e i c word z, z ∈ (Ev i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
        ((Ev i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
      (∀ t ht, (D.transition t ht).truncation = sourcePrefixTruncation U.core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (U.core.backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ Q, Q.Refines (O.withItems J) → PacketLabelGrowth (A.withItems J) Ev Q (U.growthBound Q)) ∧
      (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems J) D ∧
      ∀ i (x : ℝ), (A.test i).geometry.commonStart < x → D.threshold.Ready (A.test i).path x →
        GoodWindows (A.test i) O.collarWindowConstant (Icc (x - width O) (x + width O))
          (packetRealSourcePath (A.test i)) (Good R (seed 0 i).lift) x →
        SafeColumn (Ev i) D.threshold D.constant x := by
  subst J
  have refines : (U.data.plan R).working.Refines (O.withItems (U.data.plan R).working) := by
    obtain ⟨c, d⟩ := refines_iff.mp later.1
    exact refines_iff.mpr ⟨⟨c.joins, c.side, fun j => (c.angle j).trans (min_le_left _ _), c.jet, c.taylor,
      c.backstep, c.smaller, c.larger⟩, ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩
  have rooms : ∀ i, ChartTestRooms E ((A.withItems (U.data.plan R).working).test i) := by
    obtain ⟨p, _, inRooms⟩ := angular
    exact fun i => chartTestRooms_of_frame U (inRooms i) (seed 0 i)
  obtain ⟨Ev, D, sourceEq, joinEq, lift, frame, trunc, back, sources, control, safe⟩ :=
    bounds O refines A angular rooms (seed 0)
  have c := (refines_iff.mp refines).1
  refine ⟨Ev, D, sourceEq, joinEq, fun e i => (lift i).trans (lifts 0 e i), fun e i cut word z here there =>
    chart_cutoff_jet_eq U cut ((Ev i).cutoff cut) ((seed e i).cutoff cut) word z here there,
    trunc, back, fun Q small => ?_, D.threshold_expressions, sources, control, ?_⟩
  · exact U.growth (O.withItems (U.data.plan R).working) ι (A.withItems (U.data.plan R).working) Ev Q
      ((U.growthJetOrder_le_plan R).trans c.jet) ((U.growthSideWeight_le_plan R).trans c.side)
      (c.larger.trans (U.plan_coverageBox R)) rooms frame small.growthDemand
      (.of_full small.growthDemand (.of_bounds D.toUniformPacketBounds))
  · intro i u after ready good
    exact safe i u after ready good

#print axioms ChartFramePacket.replyWithin_atPrecision

end Hilbert16.CleanRoom.JointGrowth
