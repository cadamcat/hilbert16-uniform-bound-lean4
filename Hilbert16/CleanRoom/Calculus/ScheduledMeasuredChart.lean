import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnReply
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.NumericalControl
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite source rate on the actual primitive chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {E E' : FlagChartExtension C} {array : PairedArray m n b} {X : ChartDispersal G word array E}
  {V : Set (Space k)} {U : ChartFramePacket G word E V}

set_option maxHeartbeats 1400000 in
/-- Restricting the ordinary chart leaves both rates unchanged on
the actual plan fitted to the smaller domain.
Source: `04-calculus.tex:34–77,95–127,223–241`. -/
theorem PlannedBoundsWithinAtPrecision.onShrink
    {Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    {width : PacketRequest m n k b → ℝ} {R : PacketRequest m n k b} {source join : ℝ}
    (bounds : PlannedBoundsWithinAtPrecision E (flagChartRegular E) X.core X.plan Good width
      (E'.fitChartRequest R) source join) (S : X.toFlagRawJet.ChartShrink E') :
    PlannedBoundsWithinAtPrecision E' (flagChartRegular E') (S.jet.toCore X.nodes_pos) (X.restrictPlan S)
      (fun r => Good (E'.fitChartRequest r)) width R source join := by
  intro O refines ι A angular rooms seed
  have within i := S.room_subset_of_flag X.nodes_pos (seed i)
  obtain ⟨Ev, B, precision, seam, lifts, frame, canon, background, cutoffs, cross, safe⟩ :=
    bounds O refines A angular
      (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (within i) (rooms i))
      (fun i => S.flagToOld X.nodes_pos (seed i))
  refine ⟨fun i => S.toNew X.nodes_pos (Ev i) (within i), S.toDifferentiatedBounds X.nodes_pos within B,
    precision, seam, lifts, fun i => S.chartBackground_toNew X.nodes_pos (within i) (frame i), canon, background,
    fun src => (S.ofIndex_joinIndex X.nodes_pos within src).trans (cutoffs (S.ofIndex X.nodes_pos within src)),
    S.numericalCrossControl_toNew X.nodes_pos within cross, ?_⟩
  intro i u after ready good
  exact S.safeColumn_toNew X.nodes_pos within (safe i u after ready good)

set_option maxHeartbeats 3200000 in
/-- A packet with rates controlled by the active labels gives measured
swept replies. The request used by the chart may already include a
Taylor floor for the prescribed sweeps.
Source: `03-separation.tex:91–112,142–205`;
`04-calculus.tex:34–77,95–127,223–241,407–432`. -/
theorem ChartFramePacket.measuredOwnPlans
    {K : PacketCore (FlagLift F) F n b} (chart : ServedChart K) (Z : FrameAtom K)
    (same : Z.core = U.core) (native : OwnPlanRequests Z)
    (key : PacketRequest m n k b → PacketRequest m n k b)
    (plan : ∀ R, native.plan R = (U.data.plan (key R)).working)
    (good : PacketRequest m n k b → GoodSweeps chart.chart)
    (fits : ∀ R, native.box ⊆ (good R).sweeps.near)
    (orders : ∀ R, (good R).sweeps.order ≤ (native.plan R).jetOrder ∧
      (good R).sweeps.order ≤ (native.plan R).taylorOrder)
    (words : ∀ R, (native.plan R).derivatives = R.derivatives)
    (bounds : ∀ (labels : Finset (Bool × PacketLabel m)) (N : ℕ), ∃ floor : ℝ, 0 < floor ∧
      ∀ R, requestedMainLabels (native.plan R) ⊆ labels → (native.plan R).derivatives.sup List.length ≤ N →
        ∀ δ : ℝ, 0 < δ → ∃ source join : ℝ, floor ≤ source ∧
        PlannedChartBoundsAtPrecision U (fun _ _ => (good R).sets δ)
          (fun O => O.safeIntervalLength / 3) (key R) source join) :
    ∃ own : SweptOwnPlans chart Z U.growthBound, own.MeasuredItems := by
  cases Z with
  | mk core atlas background logarithm lift free =>
  change core = U.core at same
  subst core
  let Z : FrameAtom K := ⟨U.core, atlas, background, logarithm, lift, free⟩
  choose floor positive measured using bounds
  have serve (R : PacketRequest m n k b) (labels : Finset (Bool × PacketLabel m))
      (included : requestedMainLabels (native.plan R) ⊆ labels) (N : ℕ)
      (order : (native.plan R).derivatives.sup List.length ≤ N)
      (O J : PacketRequest m n k b) (planned : J = (native.plan R).lowerAngles O.maximumJoinEpsilon
        O.maximumJoinEpsilon_positive) (later : LaterRequestExtension J (O.withItems J))
      {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι) (angular : A.InAngularRooms)
      (seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation U.core ((A.withItems J).test i))
      (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (δ : ℝ) (hδ : 0 < δ) :=
    let chosen := measured labels N R included order δ hδ
    ChartFramePacket.replyWithin_atPrecision chosen.choose_spec.choose_spec.2 O J
      (planned.trans (congrArg (fun r => r.lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive)
        (plan R))) later A angular seed lifts
  let own : SweptOwnPlans chart Z U.growthBound := {
    toOwnPlanRequests := native
    good := good
    good_fits := fits
    good_orders := orders
    reply := by
      intro R O J closed planned later _ _ u ι A angular _ _ seed lifts δ hδ
      obtain ⟨E, D, _, _, rest⟩ := serve R _ subset_rfl _ le_rfl O J planned later A angular seed lifts δ hδ
      exact ⟨E, D, rest⟩ }
  refine ⟨own, words, fun labels N => ⟨floor labels N, positive labels N, ?_⟩⟩
  intro R included order O J closed planned later _ _ u ι A angular _ _ seed lifts δ hδ
  obtain ⟨E, D, eq, _, rest⟩ := serve R labels included N order O J planned later A angular seed lifts δ hδ
  exact ⟨E, D, (measured labels N R included order δ hδ).choose_spec.choose_spec.1.trans_eq eq.symm, rest⟩

#print axioms PlannedBoundsWithinAtPrecision.onShrink
#print axioms ChartFramePacket.measuredOwnPlans

end Hilbert16.CleanRoom.JointGrowth
