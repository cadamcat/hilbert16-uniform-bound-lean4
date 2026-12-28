import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.PolynomialHistories
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-!
# Availability of the captured polynomial plan

Initial families come from the actual restricted base request. Later
requests use the polynomial demand histories directly, retaining the old
paths, lifts and selected joins without rerunning the initial plans.
Source: 03-separation.tex:106–112,1148–1166,1211–1287; 04-calculus.tex:288–310,704–794.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Path availability for the captured plan, on the same polynomial demand
histories as the polynomial evaluation construction. -/
def polyCapturedAvailability (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    PacketAvailability (polyOrdinaryTerminalCore A p) (polyCapturedPreparedPlan A evalMap p D) where
  History := PolyHistory A evalMap p D
  state := PolyHistory.state
  free_rules h := D.availability.free_rules h.baseHistory
  next := polyHistoryNext reads
  requested h R' hr words := PacketRequest.overlay_refines_left (polyDemand_refines R')
    (((polyOrdinaryFullMap (polySourceTuple A evalMap) p).refines _).trans
      (polyHistoryNext reads h R' hr words).prep_refines)
  compatible h R' hr words := LaterRequestExtension.overlay_step hr
    (D.availability.compatible h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words))
    (polyDemand_refines R') (fun _ ht _ => ht)
  initial_joins R := (D.availability.initial_joins _).trans
    (polyPrepared_controlsLoose A evalMap p D (withUniformCaps R 1 zero_lt_one)).retainedJoins
  extension_joins h R' hr words := (polyHistoryNext reads h R' hr words).joins_eq
  clock_expression h :=
    h.family.logarithm_comparisons ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
  gap_expressions h j l hjl := h.family.gap_comparisons j l hjl
  same_path h R' hr words :=
    D.availability.same_path h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words)
  anchor h R' hr words := D.availability.anchor h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words)
  lifts h R' hr words := by
    let next := polyHistoryNext reads h R' hr words
    exact (next.M.evaluateOverlay_lift next.prep_refines
      ((D.availability.state next.baseHistory).evaluation ())).trans
      ((D.availability.lifts h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words)).trans
        (h.M.evaluateOverlay_lift h.prep_refines
          ((D.availability.state h.baseHistory).evaluation ())).symm)
  joins h R' hr words sign j hj := by
    rw [PolyHistory.room, PolyHistory.room]
    exact D.availability.joins h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words) sign j hj
  join_collars h R' hr words sign j hj := by
    rw [PolyHistory.room, PolyHistory.room]
    exact D.availability.join_collars h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words) sign j hj
  collar_window h R' hr words :=
    (((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose
      R').collarWindowConstant).symm.le.trans
      (D.availability.collar_window h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words))
  through_anchors R T := by
    let U := withUniformCaps R 1 zero_lt_one
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let P := (polyOrdinaryCentralOperation A p).restriction
    let S := polyRaised A evalMap p D U
    let base := polyCapturedBaseRequest A evalMap p D R
    let Q := (D.plan base).working
    obtain ⟨I_C, history, -, -, -, -, -, -, -, hh⟩ :=
      polyCapturedProducedHistories A evalMap p D R T 0 Fin.elim0 (fun _ e => e.elim0)
    have hPO : (M.prepare S).Refines Q := by
      rw [polyRaisedPrep_eq]
      exact (restrictCaps_refines_self _ R.maximumJoinEpsilon
        R.maximumJoinEpsilon_positive).trans (D.plan base).refines
    refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := S) P M hPO I_C M.coverage,
      history, fun q => ⟨?_, ?_, ?_⟩⟩
    · change (polyDemand A evalMap p D (history q).request).overlay
        (D.availability.state (history q).baseHistory).request =
          (polyCapturedPreparedPlan A evalMap p D R).working
      rw [(hh q).1, (hh q).2.1]
      rfl
    · exact PacketTest.weaken_heq (hh q).2.1
        (by
          change (polyDemand A evalMap p D (history q).request).overlay
            (D.availability.state (history q).baseHistory).request =
              (polyCapturedPreparedPlan A evalMap p D R).working
          rw [(hh q).1, (hh q).2.1]
          rfl)
        (hh q).2.2.1
        (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
        (PacketRequest.overlay_refines_right ((M.refines _).trans hPO))
    · change (M.evaluateOverlay (history q).prep_refines
          ((D.availability.state (history q).baseHistory).evaluation ())).lift =
        (M.evaluateOverlay hPO (I_C.evaluation q)).lift
      exact (M.evaluateOverlay_lift (history q).prep_refines _).trans
        ((hh q).2.2.2.1.trans (M.evaluateOverlay_lift hPO _).symm)

end Hilbert16.PacketCalculus.SourceDemand
