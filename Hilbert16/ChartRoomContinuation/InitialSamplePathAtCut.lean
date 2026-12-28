import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartEarlierPath
import Hilbert16.ChartRoomContinuation.InitialSelectedChartPathMatched
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The selected initial chart path at the prescribed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

/-- The selected ordinary test on the retained free path at a prescribed cut.
The real reference backgrounds are the chart backgrounds of the interpolant.
Source: `02-flags.tex:288–364,735–805` and `04-calculus.tex:695–712,795–812`. -/
structure InitialChartSamplePath
    {m n k J : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (z : ℂ) (ordinary : OrdinaryTest n b J) (cut : ℝ) where
  path : FreePath F
  entire : path.domain = Set.univ
  start : path.start ≤ cut - 2
  anchor : path.anchor = T.path.anchor
  freeLog : path.freeLog = T.path.freeLog
  free_reference : ∀ l u, T.workingAnchor - R.backstep ≤ u →
    path.referenceLog (F.freeNode l) u = T.path.referenceLog (F.freeNode l) u ∧
    path.rate (F.freeNode l) u = T.path.rate (F.freeNode l) u
  free_rules : FollowsFreeRules path
  uncapped : ∀ l, path.uncappedAnchor (F.freeNode l) = T.path.uncappedAnchor (F.freeNode l)
  dependent : ∀ j, j ∉ Set.range F.freeNode → path.uncappedAnchor j = none
  reference : ∀ u j, (path.referenceBackground u j : ℂ) = E.background (ordinary.value u) j
  matched : ∀ j, T.path.referenceLog j z.re = path.referenceLog j z.re ∧
    T.path.rate j z.re = path.rate j z.re

/-- Starting the canonical path early leaves its free references and rates in
agreement with the old test on its forward range. The sample values and rates
still match for every node. Source: `02-flags.tex:288–364,735–805`,
`03-separation.tex:91–112` and `04-calculus.tex:695–712,795–812`. -/
theorem initialSelectedChartPath_at_cut
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (R : PacketRequest (m + 1) n k b) {R₀ : PacketRequest (m + 1) n k b}
    {ι : Type} (A : ControlledPacketTests F b R₀ ι) (i : ι) (rooms : ChartTestRooms E (A.test i))
    {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = ((initialChartRetainedData C (Nat.succ_pos m) E).plan R).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ} (I : LowerJetInterpolant Q D c c₀ M)
    (order : 1 ≤ Q.lowerOrder) (z : ℂ) (column : D.anchor = z.re) (cut : ℝ)
    (oldCut : (A.test i).workingAnchor - R₀.backstep ≤ cut) (past : cut < z.re)
    (datum : ∀ a, a ≤ 1 → D.jet a = (A.test i).ordinary.sourceJet a D.anchor) :
    Nonempty (InitialChartSamplePath E (A.test i) z I.test cut) := by
  have oldPast : (A.test i).workingAnchor - R₀.backstep < D.anchor :=
    column.symm ▸ oldCut.trans_lt past
  obtain ⟨P, entire, start, anchor, freeLog, uncapped, dependent, rules, refs, reference, matched⟩ :=
    initialSelectedChartPath_with_free_exceptional_data E R A i rooms room I order oldPast datum
  have diverges (l : Fin k) : Tendsto (P.referenceLog (F.freeNode l)) atTop atTop := by
    rw [refs l]
    exact (A.test i).geometry.reference_diverges _
  obtain ⟨P', entire', start', anchor', freeLog', uncapped', reference', rules', agreement⟩ :=
    initialChartPath_extend_real_range P entire rules diverges (min P.start (cut - 2)) (min_le_left _ _)
  refine ⟨{
    path := P'
    entire := entire'
    start := start'.trans_le (min_le_right _ _)
    anchor := anchor'.trans anchor
    freeLog := freeLog'.trans freeLog
    free_reference := ?_
    free_rules := rules'
    uncapped := fun l => (congrFun uncapped' (F.freeNode l)).trans (uncapped l)
    dependent := fun j hj => (congrFun uncapped' j).trans (dependent j hj)
    reference := fun u j => by rw [reference']; exact reference u j
    matched := ?_ }⟩
  · intro l u forward
    have after : P.start ≤ u := start.le.trans ((A.test i).path_backstep.trans forward)
    obtain ⟨value, rate⟩ := agreement (F.freeNode l) u after
    exact ⟨value.trans (congrFun (refs l) u), rate.trans (by simp only [FreePath.rate, refs l])⟩
  · intro j
    have after : P.start ≤ z.re := start.le.trans
      ((A.test i).path_backstep.trans (oldCut.trans past.le))
    obtain ⟨value, rate⟩ := agreement j z.re after
    have matchAt := matched j
    rw [column] at matchAt
    exact ⟨matchAt.1.trans value.symm, matchAt.2.trans rate.symm⟩

#print axioms initialSelectedChartPath_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
