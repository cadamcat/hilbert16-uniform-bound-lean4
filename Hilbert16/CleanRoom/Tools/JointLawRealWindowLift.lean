import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedHistoryRates
import Hilbert16.CleanRoom.Calculus.BoundedHistoryReadiness
import Hilbert16.CleanRoom.Calculus.BoundedStripReadback
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowInputRead
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ClippedFreeCalibration
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RateGapLevels
import Hilbert16.CleanRoom.Calculus.RecedingWindowTrials
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.ServedCertifiedWindow
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawFinishWindowLift
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawLiftBands
import Hilbert16.CleanRoom.Tools.JointLawRoomsAtColumns
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftSample
import Hilbert16.CleanRoom.Tools.JointLawWindowRealGeometry
import Hilbert16.CleanRoom.Tools.JointLawWindowRealPool
import Hilbert16.CleanRoom.Tools.JointLawWindowRealReply
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.CleanRoom.Tools.JointLawWindowTrialPool
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The bounded point lift through the native real-column reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- The selected native scalar answer certifies the cofinal points of the
bounded trials, including carried inputs at the full chart power. Its
numerical lead and jet requirements precede the family choice.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1392`;
`04-calculus.tex:46–77,695–817`. -/
theorem exists_windowTrackedPoints_along_realPool_withGeometry (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (realRoom : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) :
    ∃ (need : ℕ) (Dfix : ℝ),
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {carried : V.Carries A}
        {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.answers.working a).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ lift : ι → Bool → Fin m → Tag, (∀ i, lift i = V.mark (A.test i).path.freeLog) →
          WindowTrackedPointsAlongWithGeometry P near a A lift side (s + Dfix) := by
  classical
  let R := P.answers.working a
  let room := innerRoom R.ordinary
  obtain ⟨need, step, step0, make⟩ := exists_windowRealTrialPool realRoom service lead0 backgrounds V.room regime (s := 11)
  refine ⟨max need (max 10 V.order + 15), step + 10, fun {W} {ι} {A} {carried} {s} {s0} B fit weight angles jet taylor buffer explicit lift marks => ?_⟩
  obtain ⟨T⟩ := B.carried.taylor
  have taylorOrder : max 10 V.order + 1 + 11 + 3 ≤ (JointGrowth.withBackstep W s s0).taylorOrder := by
    change max 10 V.order + 1 + 11 + 3 ≤ W.taylorOrder
    exact (le_max_right _ _).trans taylor
  obtain ⟨least, least0, X, Hfirst, far, gap, D, commonFirst, D0, pointEq, signEq, bandEq,
    primary, secondary, realJets, slow, point, Y, members, rooms, startY⟩ :=
    make B.family B.carried.references T taylorOrder ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
      B.explicit room ((innerRoom_box R.ordinary).trans within) (innerRoom_box R.ordinary) 1 one_pos
  let U := WindowTrialTarget (R := R) B.family room least 1 step (8 + 3)
  let κ := Subtype (ReadyRealWindow Hfirst : U → Prop)
  let member (u : κ) := u.1.member
  obtain ⟨native, eval, _, tracked, strips, shape, reads⟩ := Y.exists_windowRealReply_withGeometry P.answers a
    (fun u => B.explicit u.member) X.box_compact X.box_near X.range slow
  have cutNative (u : κ) : (native.test u).geometry.commonStart = u.1.start :=
    (reads u).1.trans (startY u)
  have nativeCut (u : κ) : (B.family.test (member u)).workingAnchor - s ≤ (native.test u).workingAnchor - R.backstep := by
    rw [← (native.test u).geometry_backstep, cutNative]
    exact u.1.cut.le.trans (sub_le_self _ step0)
  have freeNative (u : κ) : (native.test u).path.freeLog = (B.family.test (member u)).path.freeLog := by
    have h := (reads u).2.2.2.2.2.1
    change _ = (B.family.test (point u).member.member).path.freeLog at h
    rwa [members u] at h
  have weightNative (u : κ) : (native.test u).geometry.sideWeight ≤ side := (reads u).2.2.1.trans_le (rooms.weight u)
  let K : Blueprint.ComplexPathLiftControl := ⟨native.commonBound, native.commonBound_positive, native.smallJets,
    native.geometry_error, native.polylogBound, native.bufferBound⟩
  let c := max B.family.commonBound Y.actual.commonBound
  have c0 : 0 < c := B.family.commonBound_positive.trans_le (le_max_left _ _)
  let e : ℝ := ∑ l : Fin m, R.maximumJoinEpsilon l
  obtain ⟨Hroom, commonRoom, roomCompare⟩ := controlledFamily_bandsAt B.family B.angular B.thin.buffers
    (by change 10 ≤ W.taylorOrder; have := (le_max_right need (max 10 V.order + 15)).trans taylor; omega)
    outputTaylor (e := e) c0 (le_max_left _ _)
  obtain ⟨Hthin, commonThin, thin⟩ := B.thin.thin
  obtain ⟨Hrate, commonRate, rates⟩ := boundedFamily_rateLowerFrom regime B.family native member freeNative nativeCut
  let H : RateThreshold m := ⟨Hfirst.comparisons ++ Hroom.comparisons ++ Hthin.comparisons ++ Hrate.comparisons⟩
  have commonH : CommonFar B.family H := ((commonFirst.append commonRoom).append commonThin).append commonRate
  have inFirst : Hfirst.comparisons ⊆ H.comparisons := fun e he => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))
  have inRoomThreshold : Hroom.comparisons ⊆ H.comparisons := fun e he => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))
  have inThin : Hthin.comparisons ⊆ H.comparisons := fun e he => List.mem_append_left _ (List.mem_append_right _ he)
  have inRate : Hrate.comparisons ⊆ H.comparisons := fun e he => List.mem_append_right _ he
  refine ⟨K, native.threshold, fun Lc sign j i z roomZ up sideZ dist farZ => ?_⟩
  have usable (q : ℕ) : z q ∈ usablePacketBand (A.test (i q)) sign j := ⟨roomZ q, sideZ q⟩
  have past (q : ℕ) : (A.test (i q)).geometry.commonStart < (z q).re := by
    rw [← (A.test (i q)).geometry.common_start sign j]
    exact (roomZ q).1
  have farReal := realColumn_tendsto_of_rateGapFar A i z past farZ
  let extra (q : ℕ) := D ≤ 1 + Real.exp (z q).re ∧ Y.actual.geometry_error.value (z q).re ≤ 1 / 100
  have extraFar : ∀ᶠ q in atTop, extra q := by
    have big := (Real.tendsto_exp_atTop.comp farReal).eventually_ge_atTop D
    have err : ∀ᶠ q in atTop, Y.actual.geometry_error.value (z q).re ≤ 1 / 100 :=
      farReal.eventually (Y.actual.geometry_error.tends_zero.eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
    filter_upwards [big, err] with q bound h
    change D ≤ Real.exp (z q).re at bound
    exact ⟨bound.trans (le_add_of_nonneg_left zero_le_one), h⟩
  obtain ⟨ψ, target, strict, startFar, targets, all⟩ := B.select_readyWindows_along (R := R) regime.flag_saturated room least0 one_pos step0
    (c := max 1 A.commonBound) (le_max_left _ _) (le_max_right _ _) fit (by linarith)
    buffer commonH Lc i z usable up dist farZ extra extraFar
  have memberEq (q : ℕ) : (target q).member = i (ψ q) := (targets q).1
  have ready (q : ℕ) (u : ℝ) (past : (target q).start - step - 2 ≤ u) : H.Ready (B.family.test (target q).member).path u :=
    (targets q).2.2.2.2.2.2.2.2.2.2 u past
  have heightStart (q : ℕ) : (target q).start + 2 < (z (ψ q)).re := (targets q).2.2.2.2.2.2.2.1
  let select (q : ℕ) : κ := ⟨target q, fun t past e he => ready q t (by linarith) e (inFirst he)⟩
  let Aₙ := native.reindex select
  let Eₙ (q : ℕ) := eval (select q)
  have heldN : WindowTrackedFamily V near growth Aₙ Eₙ := tracked.reindex select
  have stripsN : BoundedTestStrips Aₙ.test := strips.reindex select
  have calibrated (q : ℕ) : CertifiedPathWindow (A.test (i (ψ q))) (Aₙ.test q) := by
    let u := select q
    have h := reads u
    obtain ⟨_, _, _, _, _, free, anchor, marks, refs, _⟩ := h
    have sourcePath : (B.family.test (point u).member.member).path = (testAtEarlier (A.test (i (ψ q))) s0).path := by
      rw [members u, show u.1.member = i (ψ q) from memberEq q, B.path]
      rfl
    refine CertifiedPathWindow.of_clippedFreeData _ _ s0 ((explicit (i (ψ q))).rulesTo) ?_ ?_ ?_ ?_ (fun l => ?_)
    · have h := nativeCut u
      change (B.family.test (target q).member).workingAnchor - s ≤ _ at h
      rw [B.cut, memberEq] at h
      exact h
    · exact free.trans (congrArg FreePath.freeLog sourcePath)
    · exact anchor.trans (congrArg FreePath.anchor sourcePath)
    · exact marks.trans (congrArg freeMarks sourcePath)
    · exact (refs l).trans (congrArg (fun p => p.referenceLog (F.freeNode l)) sourcePath)
  have certified (q : ℕ) : CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (Aₙ.test q) (Eₙ q) sign j (z (ψ q)) := by
    let u := select q
    let w := z (ψ q)
    let O := A.test (i (ψ q))
    let T := native.test u
    obtain ⟨sameCut, sameError, _, sameRooms, sameOrd, _, _, _, _, _, sameLogs, sameRates, _⟩ := reads u
    obtain ⟨atRef, _, _, atCol, offRay, extra, refPast, distant, _, second, readyAll⟩ := targets q
    have pointMember : (point u).member.member = i (ψ q) := (congrArg WindowTrialTarget.member (members u)).trans atRef
    have secondColumn : (point u).member = u.1 := members u
    have column : w.re = (X.point u.1).re := by rw [pointEq]; exact atCol.symm
    have sourceRef : X.tests.reference u.1 u.1.point.re = (B.family.test u.1.member).ordinary.real_reference u.1.point.re := by
      funext l
      have h := realJets u.1 0 (Nat.zero_le _) l
      rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
      simpa only [iteratedDeriv_zero, Complex.ofReal_inj] using h
    have inputReal : X.tests.reference u.1 (X.point u.1).re = O.ordinary.real_reference (X.point u.1).re := by
      rw [pointEq, sourceRef, B.ordinary, show u.1.member = i (ψ q) from atRef]
    have primaryValue : X.tests.value u.1 (X.point u.1) = O.ordinary.value (X.point u.1) := by
      rw [pointEq, primary u.1, B.ordinary, show u.1.member = i (ψ q) from atRef]
    have originalInput : X.tests.value u.1 w = O.ordinary.value w := by
      refine WindowFrameTrials.ordinary_at_original u.1 O column (O.room_ordinary_range (roomZ (ψ q))).1
        (fun off => ?_) primaryValue inputReal
      rw [pointEq]
      exact offRay off
    have pastY : (Y.actual.test u).geometry.commonStart < w.re := by rw [startY]; linarith [heightStart q]
    have pastB : (B.family.test (point u).member.member).geometry.commonStart < w.re := by
      rw [(B.family.test _).geometry_backstep]
      change _ - s < w.re
      rw [B.cut, pointMember]
      exact (A.test (i (ψ q))).geometry_backstep ▸ past (ψ q)
    have readyAt (G : RateThreshold m) (sub : G.comparisons ⊆ H.comparisons) :
        G.Ready (B.family.test u.1.member).path w.re := fun e he =>
      ready q _ (by linarith [heightStart q]) e (sub he)
    obtain ⟨source, logAndRate, background⟩ := Y.compare_at_column (fun v => B.carried.references v.member) u
      ((B.family.test _).geometry_backstep ▸ pastB) ((Y.actual.test u).geometry_backstep ▸ pastY)
      (fun d hd l => by rw [secondColumn, ← atCol]; exact realJets u.1 d (hd.trans (le_max_left 10 V.order)) l)
    have err : (Y.actual.test u).geometry.error.value w.re ≤ 1 / 100 :=
      (Y.actual.geometry_error_bound u _ ((Y.actual.test u).geometry_backstep ▸ pastY.le)).trans extra.2
    have wider := Y.widerAt_of_bounds (c := c) (e := e) rooms D0 weight
      (fun v => B.carried.side_power v.member)
      (fun l => by
        change 2 * W.maximumJoinEpsilon l ≤ R.maximumJoinEpsilon l
        linarith [angles l, W.maximumJoinEpsilon_positive l])
      (fun l => Finset.single_le_sum (fun l _ => (R.maximumJoinEpsilon_positive l).le) (Finset.mem_univ l))
      (le_max_right B.family.commonBound Y.actual.commonBound) u pastB pastY source logAndRate err extra.1
      (fun g l root => by
        change -(min (1 / (B.family.test (point u).member.member).path.rate l w.re)
          (depth.value (B.family.test (point u).member.member).path.freeLog w.re
            (packetRealSourcePath (B.family.test (point u).member.member) w.re)) / (1 + Real.exp w.re)) ≤
          ((B.family.test (point u).member.member).geometry.room g l).lower w.re
        have late : (B.family.test u.1.member).workingAnchor ≤ w.re := refPast
        have sameMember : (point u).member.member = u.1.member := congrArg (fun v : U => v.member) secondColumn
        rw [sameMember]
        exact thin u.1.member g l root w.re
          ((B.family.test _).working_anchor_after_tuning.trans late) late (readyAt Hthin inThin))
    have inRoom (v : ℂ) (same : v.re = w.re) (g : Bool) (l : Fin m)
        (inside : v ∈ usablePacketBand O g l) (above : 0 ≤ signedHeight g v) : v ∈ (T.geometry.room g l).domain := by
      have old := (B.usable (i (ψ q)) g l v inside above).1
      rw [sameRooms]
      refine roomCompare (point u).member.member v ?_ ?_ ?_ (Y.actual.test u)
        (Y.actual.backgroundControl u) (fun g l p _ h => Y.actual.background_domain u g l p h)
        (Y.actual.background_value u) (Y.actual.background_reference u)
        (fun g l p => (Y.actual.background_bound u g l p).trans (le_max_right _ _)) ?_ ?_ ?_ g l ?_
      · rw [same]; exact ((B.family.test _).geometry_backstep ▸ pastB).le
      · rwa [same]
      · rw [same, secondColumn]; exact readyAt Hroom inRoomThreshold
      · rw [same]; exact ((Y.actual.test u).geometry_backstep ▸ pastY).le
      · rwa [same]
      · intro d hd p
        rw [same]
        exact (background d hd p).symm
      · rwa [pointMember]
    have oldLog (l : Fin m) : (B.family.test (point u).member.member).path.referenceLog l w.re = O.path.referenceLog l w.re := by
      rw [pointMember, B.path]; rfl
    have oldRate (l : Fin m) : (B.family.test (point u).member.member).path.rate l w.re = O.path.rate l w.re := by
      rw [pointMember, B.path]; rfl
    have oldFree : (B.family.test u.1.member).path.freeLog = O.path.freeLog := by
      rw [show u.1.member = i (ψ q) from atRef, B.path]; rfl
    have exactInput (v : ℂ) (h : X.tests.value u.1 v = O.ordinary.value v) : T.input v = O.input v := by
      unfold PacketTest.input
      rw [freeNative u, oldFree, sameOrd, X.tests.test_value, secondColumn, h]
    refine ⟨exactInput w originalInput, ?_, fun l => ?_, fun l => ?_, inRoom w rfl sign j (usable (ψ q)) (up (ψ q)), ?_, ?_⟩
    · change (eval u).lift = _
      rw [tracked.lifts u, freeNative u, oldFree, marks]
    · change T.path.rate l w.re = _
      rw [sameRates]
      exact (logAndRate l).2.trans (oldRate l)
    · change T.path.referenceLog l w.re = _
      rw [sameLogs]
      exact (logAndRate l).1.trans (oldLog l)
    · change T.geometry.error.value w.re ≤ _
      rw [sameError]
      exact err.trans (by norm_num)
    · intro hj high
      let v := sidePointBefore O sign j hj w
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      have re : v.re = w.re := by simp [v, sidePointBefore, atHeight]
      have height : signedHeight sign v = (O.geometry.room sign prev).side w.re := signedHeight_atHeight _ _ _
      have start : (O.geometry.room sign prev).start < w.re := by rw [O.geometry.common_start]; exact past (ψ q)
      have positive : 0 < (O.geometry.room sign prev).side w.re := by
        have ro := (O.geometry.room sign prev).ordered _ start
        have col := (O.geometry.room sign prev).collar_positive _ start
        have sw := (O.geometry.room sign prev).side_positive _ start
        linarith [ro.2.1, ((O.geometry.room sign prev).collar_small _ start).1]
      have hv := inRoom v re sign prev ⟨sidePointBefore_mem_room O (past (ψ q)) hj, by rw [height, re]⟩
        (height.symm ▸ positive.le)
      have exceeds := hv.2.1
      rw [height, re] at exceeds
      refine ⟨exceeds, exactInput v ?_⟩
      have secondPoint : u.1.second = v := second hj high
      rw [← secondPoint, secondary u.1, B.ordinary, show u.1.member = i (ψ q) from atRef]
  obtain ⟨D', E', bounds, controls, rest⟩ := WindowTrackedFamily.finishLift_along_withGeometry P.answers a (fun q => i (ψ q)) heldN stripsN shape
    (fun q => weightNative (select q)) (by
      exact (tendsto_atTop_add_const_right _ R.backstep startFar).congr fun q => by
        change _ = (native.test (select q)).workingAnchor
        rw [← cutNative (select q), (native.test (select q)).geometry_backstep, sub_add_cancel])
    (fun q l u late => by
      change (native.test (select q)).geometry.commonStart + 2 < u at late
      exact rates (select q) u ((native.test (select q)).geometry_backstep ▸ (by linarith : (native.test (select q)).geometry.commonStart < u))
        (fun e he => ready q u (by rw [cutNative] at late; linarith) e (inRate he)) l)
    (fun G names => by
      obtain ⟨level, tell⟩ := G.exists_rateGapLevel names
      obtain ⟨G', commonG', pays⟩ := boundedFamily_levelsFrom regime B.family native member freeNative nativeCut level
      filter_upwards [all G' commonG'] with q paid u after
      change (native.test (select q)).geometry.commonStart + 1 ≤ u at after
      have start : (target q).start + 1 ≤ u := by rwa [cutNative] at after
      exact tell _ _ (pays (select q) u (by rw [← (native.test (select q)).geometry_backstep, cutNative]; linarith)
        (paid u (by linarith)))) calibrated certified
      (fun q => by change (native.test (select q)).geometry.commonStart + 2 < _; rw [cutNative]; exact heightStart q)
      (fun q => by change (native.test (select q)).geometry.commonStart + 2 + Lc q ≤ _; rw [cutNative]; exact (targets q).2.2.2.2.2.2.2.2.1)
  obtain ⟨tracked', forward', split, anchors, rate, within', strip, windows, behind, read, geometry⟩ := rest
  refine ⟨ψ, D', E', bounds, controls, strict, tracked', forward', split,
    anchors, rate, within', strip, windows, behind, read, fun q => ?_⟩
  obtain ⟨anglesKeep, powerKeep⟩ := geometry q
  exact ⟨anglesKeep.trans (reads (select q)).2.2.2.2.2.2.2.2.2.2.2.2.1,
    powerKeep.trans (reads (select q)).2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The original series of trials with a prescribed lead common to the points. -/
theorem exists_windowTrackedPoints_of_realPool_withGeometry (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (realRoom : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) :
    ∃ (need : ℕ) (Dfix : ℝ),
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {carried : V.Carries A}
        {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.answers.working a).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ lift : ι → Bool → Fin m → Tag, (∀ i, lift i = V.mark (A.test i).path.freeLog) →
          WindowTrackedPointsAtWithGeometry P near a A lift side (s + Dfix) := by
  obtain ⟨need, Dfix, points⟩ := exists_windowTrackedPoints_along_realPool_withGeometry P a regime
    service lead0 backgrounds within realRoom outputTaylor
  refine ⟨need, Dfix, fun {_W} {_ι} {_A} {_carried} {_s} {_s0} B fit weight angles jet taylor buffer explicit lift marks => ?_⟩
  exact WindowTrackedPointsAlongWithGeometry.fixed P (points B fit weight angles jet taylor buffer explicit lift marks)

/-- The selected cofinal family with its original numerical point comparisons. -/
theorem exists_windowTrackedPoints_of_realPool (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (realRoom : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) :
    ∃ (need : ℕ) (Dfix : ℝ),
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {carried : V.Carries A}
        {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.answers.working a).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.answers.working a).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ lift : ι → Bool → Fin m → Tag, (∀ i, lift i = V.mark (A.test i).path.freeLog) →
          WindowTrackedPointsAt P near a A lift side (s + Dfix) := by
  obtain ⟨need, Dfix, points⟩ := exists_windowTrackedPoints_of_realPool_withGeometry P a regime
    service lead0 backgrounds within realRoom outputTaylor
  refine ⟨need, Dfix, fun {_W} {_ι} {_A} {_carried} {_s} {_s0} B fit weight angles jet taylor buffer explicit lift marks => ?_⟩
  exact WindowTrackedPointsAtWithGeometry.forget P (points B fit weight angles jet taylor buffer explicit lift marks)

#print axioms exists_windowTrackedPoints_along_realPool_withGeometry
#print axioms exists_windowTrackedPoints_of_realPool_withGeometry
#print axioms exists_windowTrackedPoints_of_realPool

end Hilbert16.CleanRoom.JointGrowth
