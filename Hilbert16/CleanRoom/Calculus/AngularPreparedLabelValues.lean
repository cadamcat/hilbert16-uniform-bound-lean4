import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedLabelRoot
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericClass
import Hilbert16.CleanRoom.Calculus.AngularPreparedRealPool
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelReads
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingResponse
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
/-! # The uniform negative coefficient read on the original tests

The finite coefficient chain fixes the precision and lead before the
marked family. The paired real-column trials pay that lead and keep
both inputs at the exact sampled points.
Source: 03-separation.tex:91–112,1236–1287,1335–1392;
04-calculus.tex:42–77,494–537,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

/-- Positive numerical bounds on the selected later answers at the
fitted ordinary rooms and prescribed angles. -/
def PreparedScalarAnswers.HasPreciseLater {carrier : FamilyCarrier C}
    {Out : PacketCore Tag F n b}
    (P : PreparedScalarAnswers carrier Out growth) : Prop :=
  ∀ (answer : P.Answer) (R : PacketRequest m n k b) (eps extra : Fin m → ℝ),
    (∀ j, 0 < eps j) → (∀ j, 0 < extra j) → LaterRequestExtension (P.working answer) R →
    OrdinaryRoomFits Out ((P.working answer).withRoom R.ordinary) R → P.PreciseLaterAt answer R eps extra

private def LabelSeeds {plan : ∀ R, PlannedPacketRequest C R}
    (supply : PacketAvailability C plan) (rate : ℝ) (R W : PacketRequest m n k b)
    {ι : Type} (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width L : ℝ) (sign : Bool) (p : Fin m) : Prop :=
  ∀ (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
    (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + width ≤ (z q).re) →
    (∀ G : RateThreshold m, (∀ e ∈ G.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, G.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : SelectedHistoryFamily supply rate R),
      StrictMono ψ ∧ ClockValuesAtMost S.family.threshold 0 ∧
        WindowTrackedFamily V near growth S.family S.evaluation ∧
        WindowTrackedFamily V R.ordinary.larger growth S.family S.evaluation ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).geometry.epsilon = R.maximumJoinEpsilon ∧
          (S.family.test q).geometry.sidePower = V.power ∧ (S.family.test q).geometry.sideWeight ≤ side) ∧
        (∀ q, (S.family.test q).workingAnchor + L ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q))) (S.family.test q) (S.evaluation q)
          sign p (z (ψ q))

private theorem labelSeeds_transport {plan plan' : ∀ R, PlannedPacketRequest C R}
    {supply : PacketAvailability C plan} {supply' : PacketAvailability C plan'} {rate rate' : ℝ}
    {R W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {marks : ι → Bool → Fin m → Tag} {side width L : ℝ} {sign : Bool} {p : Fin m}
    (planEq : plan = plan') (supplyEq : HEq supply supply') (rateEq : rate = rate') :
    LabelSeeds (V := V) (near := near) (growth := growth) supply rate R W A marks side width L sign p →
      LabelSeeds (V := V) (near := near) (growth := growth) supply' rate' R W A marks side width L sign p := by
  subst plan'
  subst rate'
  have same := eq_of_heq supplyEq
  subst supply'
  exact id

set_option maxHeartbeats 6500000 in
/-- The selected word answer fixes a positive rate and a common lead
for the exact raw germ read on the preceding fringe. -/
theorem exists_preparedWorkingLabelValues
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (orders : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (planEq : (fun R => (P.cuts (first R)).plan (paid R)) = D.plan)
    (supplyEq : HEq (P.windowHistoryStates first paid joins service regime within below).availability D.pathSupply)
    (rateEq : D.uniform_forward_anchors.rateConstant = 2) (certify : P.CertifiesTracked D near)
    (precise : P.HasPreciseLater)
    (L₀ : PacketRequest m n k b) (joinless : L₀.retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (coefficients : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (hc : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (fit : ChainRootFitsAt C (P.working (first L₀)) ν)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      WindowNegativeLabelValuesFrom V.mark U jets side ceil lead angle weight V.power decay sign p α V.carrier := by
  let a := first L₀
  let R := P.working a
  let B₀ := P.admission a
  let ell := exponentCoordinates m ν
  let root := firstLeafRootRequest F R ell
  let c := α (Fin.last p.val)
  have noJoins : R.retainedJoins = ∅ := (joins L₀).trans joinless
  have rootFits : OrdinaryRoomFits C (R.withRoom root.ordinary) root := firstLeafRootRequest_roomFits R ell fit.1
  have rootReady := precise a root _ cap R.maximumJoinEpsilon_positive cap0
    (firstLeafRootRequest_extension F R ell) rootFits
  have chooseNext := P.paysPreciseSuccessors_of_windows first paid joins service regime within below window
    backgrounds planEq supplyEq rateEq
  obtain ⟨T, jet, taylor, capped⟩ := below a
  obtain ⟨_, _, shift, shift0, atClass⟩ := window T B₀ jet taylor capped
  obtain ⟨side, served⟩ := atClass B₀ (PacketRequest.SameBeforeCeiling.refl B₀) (fun _ => le_rfl)
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService service.neighbourhood regime B₀ (within L₀) (minimum := 0)
      shift0 served backgrounds
  obtain ⟨pointOrder, width, make⟩ := exists_controlledWindowSeeds_along_realPool P first paid joins service regime within below a
    served shift0 backgrounds (within L₀) service.neighbourhood (orders L₀)
  obtain ⟨L, angle, weight, decay, angle0, decay0, selected⟩ :=
    exists_preparedWorkingNegativeOnAnswer P chooseNext certify regime a noJoins positive ν negative p hp c
      hc R.ordinary side cap cap0 V.power V.room le_rfl rootReady (by
        intro answer j hj held room t ht eps eps0 _ ε ε0
        have nonterminal : j.val + 1 < m := (Nat.add_le_add_right (Fin.le_def.mp hj) 1).trans_lt hp
        exact precise answer _ eps (fun l => min (cap l) ε) eps0 (fun l => lt_min (cap0 l) ε0)
          (childRequestAt_extension _ j _ held t 1 one_pos) (fit.2 j nonterminal _ room t ht 1 one_pos).1)
  let reserve := R.backstep + L
  let lead := max 0 (s + width + 2 * max reserve 0)
  let Seed (S : ControlledHistoryFamily D R) := D.uniform_forward_anchors.certified R S ∧
    ClockValuesAtMost S.family.threshold 0 ∧
    (∀ q, (S.family.test q).geometry.epsilon = R.maximumJoinEpsilon ∧
      (S.family.test q).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test q).geometry.sidePower) ∧
    ∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
      WindowTrackedPath V near S.family strip box ∧ box ⊆ R.ordinary.larger
  refine ⟨R.ordinary.smaller, max depthOrder pointOrder, side, fun j => B₀.maximumJoinEpsilon j / 4,
    lead, angle, weight, decay, R.ordinary.smaller_open, R.ordinary.contains_germ,
    fun j => div_pos (B₀.maximumJoinEpsilon_positive j) four_pos, le_max_left _ _, angle0, decay0, ?_⟩
  intro W jetW taylorW sideW angles boxW ι A marks controls admitted carried marked W' B E same lifts domains sides far covers
  have angular : A.InAngularRooms := ⟨controls.angles, admitted.hard.side, admitted.hard.rooms⟩
  obtain ⟨ref⟩ := reference A (V.carrier_carries.mp carried) ((le_max_left _ _).trans jetW) ((le_max_left _ _).trans taylorW)
    boxW angular admitted.explicit admitted.floor
  have seedThrough : LabelSeeds (V := V) (near := near) (growth := growth)
      D.pathSupply D.uniform_forward_anchors.rateConstant R W A marks side lead L sign p := by
    apply labelSeeds_transport planEq supplyEq rateEq.symm
    obtain ⟨buffer, _, _, points⟩ := make ref boxW sideW (fun j => by linarith [angles j])
      ((le_max_right _ _).trans jetW) ((le_max_right _ _).trans taylorW) admitted.buffers admitted.explicit marks marked
    intro i z room height sideZ past levels
    have sufficient : ∀ᶠ q in atTop,
        (A.test (i q)).workingAnchor - W.backstep + (s + width + 2 * max reserve 0) ≤ (z q).re :=
      past.mono fun _ h => by dsimp [lead] at h; linarith [le_max_right 0 (s + width + 2 * max reserve 0)]
    obtain ⟨ψ, S, strict, _, _, clock, _, _, held, _, _, localHeld, buffers, shape, behind, _, read⟩ :=
      points (fun _ => reserve) sign p i z room height sideZ (fun _ => sufficient) levels
    refine ⟨ψ, S, strict, clockValuesAtMost_of_clockFree clock 0, held, localHeld, ⟨buffer, buffers⟩, shape,
      fun q => ?_, read⟩
    have h := behind q
    dsimp [reserve, R] at h ⊢
    linarith
  have label : PacketLabel.child p (prefixCoefficients ell p) c =
      (⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ : PacketLabel m) := by
    rw [show prefixCoefficients ell p = Fin.init α from coefficients]
    exact child_init_last p α
  have estimate := labelValueDecayInnerPastPower_of_workingCut_paired Seed A marks B E same lifts far sign p ell c hp
    lead L angle weight V.power decay V.room.le domains sides (by
      intro i z room height sideZ past levels
      obtain ⟨ψ, S, strict, clock, held, localHeld, buffers, shape, behind, read⟩ :=
        seedThrough i z room height sideZ past levels
      -- The actual local track supplies the strip range used by the chain.
      obtain ⟨localStrip, localBox, localTracked⟩ := localHeld.trackedWindow
      have rootTracked : WindowTrackedPath V near S.family localStrip localBox :=
        ⟨{ localTracked.toWindowTrackedPathRays with inside := localTracked.inside.trans (within L₀) }, localTracked.explicit⟩
      exact ⟨ψ, S, strict, ⟨(certify R S).mpr ⟨a, rfl, held⟩, clock,
        fun q => ⟨(shape q).1, (shape q).2.2, (shape q).2.1.ge⟩,
        localStrip, localBox, rootTracked, localTracked.inside⟩, buffers, behind, read⟩) (by
      intro S h
      exact selected Seed (fun T tracked => tracked.2) S h.1 h) (by rwa [label])
  rwa [label] at estimate

#print axioms exists_preparedWorkingLabelValues

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
