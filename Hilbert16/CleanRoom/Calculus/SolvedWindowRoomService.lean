import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BoundedRows
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FirstBandDepth
import Hilbert16.CleanRoom.Calculus.FirstBandSlack
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.GapBoundBands
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.ProvisionalBands
import Hilbert16.CleanRoom.Calculus.ProvisionalFirstTube
import Hilbert16.CleanRoom.Calculus.ProvisionalGeometry
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomGaps
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.RoomWindowGaps
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedGeometry
import Hilbert16.CleanRoom.Calculus.SolvedPhase
import Hilbert16.CleanRoom.Calculus.SolvedRequests
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.SolvedWindowMember
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.StripVerticalJets
import Hilbert16.CleanRoom.Calculus.TagInclusion
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialGrowth
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TrialReadiness
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFrameMembers
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowRoomTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.RequestRooms.AngularRooms
/-! # Service of a solved room on anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

set_option maxHeartbeats 1600000 in
/-- A core of the graph over a sheet room serves one request in the neighbourhood of its slow backgrounds within a
concentric room, from the solved gaps of the old request read from a lead past the cuts, in a real neighbourhood which
contains that room; the backstep of the old request is two beyond the request and the lead, and the lead of the service
is one beyond the lead of the gaps. The first rooms of the served tests reach below the real ray to the depth of the
first band, up to one constant. The trials which lead their starts by a step of at least the lead of the service are
served from their starts on.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147,461–482,1380–1389`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/
theorem roomChart_windowServesAtCut (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (Wq : PacketRequest m n k b) {V : Set (Space n)} {sideG : ℝ} {joinG : Fin m → ℝ} {jetsG : ℕ} {lead : ℝ}
    (lead0 : 0 ≤ lead) (joinG0 : ∀ j, 0 < joinG j ∧ (j ∈ Finset.univ → 4 * Wq.maximumJoinEpsilon j ≤ joinG j))
    (gapsAt : G.RoomWindowGapsAtCut σ ((roomOldRequest Wq).withBackstep (Wq.backstep + lead + 2)
      (roomOldRequest_backstep_le Wq lead0)) (max G.order (max 24 Wq.taylorOrder)) (max 24 Wq.taylorOrder)
      (Wq.backstep + lead + 1) V sideG joinG jetsG lead)
    {ρ : ℝ} (ρ0 : 0 < ρ)
    (roomInside : ∀ x : Space n, complexify x ∈ (concentricRoom b ρ0).larger → x ∈ V ∩ σ.ordinary)
    {nearP : Set (ComplexSpace n)}
    (slowP : JointGrowth.WindowBackgroundsIn Z nearP
      (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7 + 1)) :
    ∃ side : ℝ, WindowServesGrowingRoomsAt Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
      basePower (nearP ∩ (concentricRoom b ρ0).larger) (G.firstRayDepth Z)
      (max (max slowP.jets 2) (max 2 (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7)))
      Wq side (lead + 1) := by
  classical
  have realTag := slot.lift
  have fb : Z.firstBand = S.context.firstBand := Fin.ext (Z.firstBand_zero.trans S.context.firstBand_zero.symm)
  have fb0 : S.context.firstBand.val = 0 := S.context.firstBand_zero
  -- the powers
  set p₁ : ℝ := min 4 G.outer with hp₁
  have p₁gt : 2 < p₁ := lt_min (by norm_num) G.outer_large
  have p₁le4 : p₁ ≤ 4 := min_le_left _ _
  have p₁out : p₁ ≤ G.outer := min_le_right _ _
  set p₂ : ℝ := 2 + 2 * (p₁ - 2) / 3 with hp₂
  have baseLt : basePower < p₂ := by
    rw [hp₂]
    linarith only [baseLe, p₁gt]
  have p₂Lt : p₂ < p₁ := by rw [hp₂]; linarith
  -- the column constant of the solved geometries
  obtain ⟨κc, κc1, memberGeoms⟩ := G.exists_memberGeometries
  set Tq : ℕ := max 24 Wq.taylorOrder with hTq
  set ord : ℕ := max G.order Tq with hord
  -- the side weight, the least angle and the room of the provisional request, whose backstep is one beyond the
  -- request and the lead
  obtain ⟨weight₀, wLarge, wReq, wDom⟩ := nativeContour_sideWeight F (max Wq.minimumSideWeight sideG)
  obtain ⟨least, least0, leastHalf, leastJoins⟩ :=
    exists_leastAngle Wq.maximumJoinEpsilon Wq.maximumJoinEpsilon_positive
  let Rp : PacketRequest m n k b := { provisionalRequest Wq (concentricRoom b ρ0) sideG jetsG jetsG with
    backstep := Wq.backstep + lead + 1
    backstep_positive := by linarith [Wq.backstep_positive] }
  set Np : ℕ := Rp.jetOrder + Rp.taylorOrder + Tq + 7 with hNp
  have trialFamilies : G.TrialWindowProvisionalIn σ Z Rp Np κc weight₀ least basePower p₂ p₁ Wq.maximumJoinEpsilon nearP
      (max slowP.jets 2) := G.exists_roomWindowTrialProvisional_at anchors σ slot Rp
    (N := Np) (by omega) (by omega) (e := κc) (by linarith) (weight₀ := weight₀) (least := least)
    (basePower := basePower) (p₂ := p₂) (p₁ := p₁) (join := Wq.maximumJoinEpsilon) wLarge wReq
    (fun r j pos _ => wDom r j pos) (by linarith) baseLt p₂Lt p₁le4 p₁out least0 leastHalf
    (fun j => ⟨(leastJoins j).1, by linarith [(leastJoins j).2]⟩) (fun j => le_rfl) slowP
  set jetsP : ℕ := max slowP.jets 2 with hjetsP
  -- the side weight, the lead and the orders of the trials
  refine ⟨weight₀, ?_⟩
  intro n₁ b₁ R₁ ι A sides joins jetOrd taylorOrd angular explicit inner less powers near' Y held fit starts
  have tuned (i : ι) := (explicit i).tuned
  replace jetOrd : max jetsP (max 2 Np) ≤ R₁.jetOrder := jetOrd
  replace taylorOrd : max jetsP (max 2 Np) ≤ R₁.taylorOrder := taylorOrd
  have jP : jetsP ≤ R₁.jetOrder := (le_max_left _ _).trans jetOrd
  have tP : jetsP ≤ R₁.taylorOrder := (le_max_left _ _).trans taylorOrd
  have two₁ : 2 ≤ R₁.jetOrder := ((le_max_left 2 Np).trans (le_max_right jetsP _)).trans jetOrd
  have NpLe : Np ≤ R₁.taylorOrder := ((le_max_right 2 Np).trans (le_max_right jetsP _)).trans taylorOrd
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  -- Leading trials use the earlier anchor-window control for the provisional family.
  let SlowSome : Prop := Y.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => Y.start i - (lead + 1))
  let early (i : ι) : Prop := SlowSome ∧ (A.test i).workingAnchor - R₁.backstep < Y.start i - (lead + 1) ∧
    ∀ t : ℝ, Y.start i - (lead + 1) < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ Z.realDomain
  let δ (i : ι) : ℝ := if early i then lead + 1 else 0
  have δ0 (i : ι) : 0 ≤ δ i := by
    by_cases h : early i
    · simp only [δ, if_pos h]
      linarith
    · simp only [δ, if_neg h]
      exact le_rfl
  have δσ (i : ι) : δ i ≤ lead + 1 := by
    by_cases h : early i
    · simp only [δ, if_pos h]
      exact le_rfl
    · simp only [δ, if_neg h]
      linarith
  have δe (i : ι) (h : early i) : δ i = lead + 1 := by simp only [δ, if_pos h]
  let start' (i : ι) : ℝ := Y.start i - δ i
  have startLe (i : ι) : start' i ≤ Y.start i := by
    simp only [start']
    linarith [δ0 i]
  have startAfter (i : ι) : (A.test i).workingAnchor - R₁.backstep ≤ start' i := by
    by_cases h : early i
    · simp only [start', δ, if_pos h]
      exact h.2.1.le
    · simp only [start', δ, if_neg h, sub_zero]
      exact Y.start_after i
  have startSlow : Y.tests.SlowAbout (fun i => (A.test i).path.anchor) start' := by
    by_cases h : SlowSome
    · exact StripTests.SlowAbout.later h fun i => by
        simp only [start']
        linarith [δσ i]
    · have same : start' = Y.start := funext fun i => by
        have : ¬ early i := fun e => h e.1
        simp only [start', δ, if_neg this, sub_zero]
      rw [same]
      exact Y.slow
  have startReal (i : ι) (t : ℝ) (ht : start' i < t) :
      freePathInput (A.test i).path (Y.tests.reference i) t ∈ Z.realDomain := by
    by_cases h : early i
    · simp only [start', δ, if_pos h] at ht
      exact h.2.2 t ht
    · simp only [start', δ, if_neg h, sub_zero] at ht
      exact Y.real_room i t ht
  -- the trials twice: from their starts, and from the earlier starts
  let e2 : ι ⊕ ι → ι := Sum.elim id id
  let start2 : ι ⊕ ι → ℝ := Sum.elim Y.start start'
  have start2Le (x : ι ⊕ ι) : start2 x ≤ (Y.reindex e2).start x := by
    rcases x with i | i
    · exact le_rfl
    · exact startLe i
  have start2After (x : ι ⊕ ι) : ((A.reindex e2).test x).workingAnchor - R₁.backstep ≤ start2 x := by
    rcases x with i | i
    · exact Y.start_after i
    · exact startAfter i
  have start2Slow : (Y.reindex e2).tests.SlowAbout (fun i => ((A.reindex e2).test i).path.anchor) start2 :=
    (startSlow.reindex e2).later fun x => by
      rcases x with i | i
      · exact startLe i
      · exact le_rfl
  have start2Real (x : ι ⊕ ι) (t : ℝ) (ht : start2 x < t) :
      freePathInput ((A.reindex e2).test x).path ((Y.reindex e2).tests.reference x) t ∈ Z.realDomain := by
    rcases x with i | i
    · exact Y.real_room i t ht
    · exact startReal i t ht
  let Ye := (Y.reindex e2).earlier start2 start2Le start2After start2Slow start2Real
  have startsE (x : ι ⊕ ι) : ((A.reindex e2).test x).path.anchor - Rp.backstep ≤ Ye.start x := by
    rcases x with i | i
    · change (A.test i).path.anchor - (Wq.backstep + lead + 1) ≤ Y.start i
      linarith [starts i]
    · change (A.test i).path.anchor - (Wq.backstep + lead + 1) ≤ Y.start i - δ i
      linarith [starts i, δσ i]
  -- the provisional family over the trials
  obtain ⟨Hp, c, error, thin, M, commonP, cW, cP, cJ, cL, thin0, thinOne, thinWidth, M0, provisional⟩ :=
    trialFamilies (A.reindex e2) jP tP two₁ (by omega) (fun x => tuned (e2 x)) Ye (held.trans inter_subset_left)
      (held.trans inter_subset_right) startsE
  -- settings with a negative constant have no members
  by_cases cPos : 0 < c.constant + 4 + 100
  swap
  · have none (i : ι) (ready : Hp.Ready (A.test i).path (Y.point i).re) : False := by
      obtain ⟨lower₁, g₁, smooth₁, Pm₁, -⟩ := provisional PUnit (fun _ => Sum.inl i) (fun _ => (Y.point i).re)
        (fun _ => Y.start_before i) (fun _ => ready)
      have h := (Pm₁ PUnit.unit).wide.constant_positive
      rw [(Pm₁ PUnit.unit).wide_constant] at h
      exact cPos h
    refine ⟨Hp, 1, 1, fun e he => commonP e he, one_pos, one_pos, fun κ index ready => ?_,
      fun i readyI => (none i readyI.1).elim⟩
    have none' (a : κ) : False := none (index a) (ready a).1
    exact ⟨Classical.choice (WindowFrameServing.ofMembers Y index (weight := weight₀) (constant := 0) (bound := 1)
      (polylog := 0) (error := error) ((le_max_left _ _).trans wReq) one_pos (fun a => (none' a).elim)
      (fun a => (none' a).elim) 1 one_pos (fun a => (none' a).elim)),
      ⟨fun a => (none' a).elim, fun a => (none' a).elim, fun a => (none' a).elim, fun a => (none' a).elim⟩,
      fun a => (none' a).elim, fun _ _ a => (none' a).elim⟩
  -- the trials with room after their starts get members from the lead before their points, the leading trials from
  -- the lead before their starts
  let κf := {i : ι // Y.start i + (lead + 1 / 2) < (Y.point i).re ∧
    Hp.Ready (A.test i).path ((Y.point i).re - (lead + 1 / 2))}
  let κe := {i : ι // early i ∧ Hp.Ready (A.test i).path (Y.start i - (lead + 1 / 2))}
  let idx : κf ⊕ κe → ι ⊕ ι := Sum.map Subtype.val Subtype.val
  let ix (a : κf ⊕ κe) : ι := e2 (idx a)
  let time : κf ⊕ κe → ℝ :=
    Sum.elim (fun a => (Y.point a.val).re - (lead + 1 / 2)) (fun a => Y.start a.val - (lead + 1 / 2))
  have timeAfter (a : κf ⊕ κe) : Ye.start (idx a) < time a := by
    rcases a with a | a
    · change Y.start a.val < (Y.point a.val).re - (lead + 1 / 2)
      linarith [a.property.1]
    · change Y.start a.val - δ a.val < Y.start a.val - (lead + 1 / 2)
      rw [δe a.val a.property.1]
      linarith
  have timeReady (a : κf ⊕ κe) : Hp.Ready ((A.reindex e2).test (idx a)).path (time a) := by
    rcases a with a | a
    · exact a.property.2
    · exact a.property.2
  obtain ⟨lower, g, smooth, Pm, B, testsB, famB, between, agree, jetsGB⟩ :=
    provisional (κf ⊕ κe) idx time timeAfter timeReady
  have testAt (a : κf ⊕ κe) : B.test a = (Pm a).test := congrFun testsB a
  have fitB : RoomBox σ Rp V := fun x hx => roomInside x hx
  -- the backgrounds of the members and of the provisional tests are bounded after their common starts
  have boundA (a : κf ⊕ κe) (u : ℝ) (j : Fin m) (past : ((A.reindex ix).test a).geometry.commonStart < u) :
      |((A.reindex ix).test a).path.referenceBackground u j| ≤ max A.commonBound M := by
    change (A.test (ix a)).geometry.commonStart < u at past
    rw [(A.test (ix a)).geometry_backstep] at past
    have h := reference_jet_le A (ix a) past j (a := 0) (Nat.zero_le _)
    change ‖((A.test (ix a)).path.referenceBackground u j : ℂ)‖ ≤ A.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have boundB (a : κf ⊕ κe) (u : ℝ) (j : Fin m) (past : (B.test a).geometry.commonStart < u) :
      |(B.test a).path.referenceBackground u j| ≤ max A.commonBound M := by
    rw [testAt] at past ⊢
    have low : lower a < u := by
      have h₁ := (Pm a).lower_lt
      have h₂ := (Pm a).start_lt
      have h₃ : (Pm a).test.geometry.commonStart = (Pm a).wide.commonStart := (Pm a).cut_start
      linarith
    have h := jetsGB a u low j 0 (Nat.zero_le _)
    rw [iteratedDeriv_zero] at h
    exact h.trans (le_max_right _ _)
  have freeAll (a : κf ⊕ κe) : (B.test a).path.freeLog = ((A.reindex ix).test a).path.freeLog := by
    rw [testAt]
    rfl
  -- the consecutive floor passes from the members to the provisional tests, and a ready ray of its transfer
  obtain ⟨floorH, commonFloorH, floorB⟩ := LeftSlack.far_reads (A := A.reindex ix) (A' := B) shape freeAll boundA
    boundB (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨rayF, commonRayF, rayFReady⟩ := CommonFar.exists_readyRay A (far := floorH) commonFloorH
  obtain ⟨rayP, commonRayP, rayPReady⟩ := CommonFar.exists_readyRay A (far := Hp) fun e he => commonP e he
  -- the provisional tests whose floor transfer is ready from their earlier starts
  let κB := {a : κf ⊕ κe // ∀ u, Ye.start (idx a) ≤ u → floorH.Ready (A.test (ix a)).path u}
  let B' := B.reindex (Subtype.val : κB → κf ⊕ κe)
  have testAt' (a : κB) : B'.test a = (Pm a.val).test := testAt a.val
  have cutEq (a : κB) : (B'.test a).workingAnchor - Rp.backstep = (Pm a.val).wide.commonStart := by
    rw [testAt']
    exact add_sub_cancel_right _ _
  have floorB' (a : κB) (u : ℝ) (past : (B'.test a).geometry.commonStart < u) :
      (LeftSlack.consecutiveFloor m).Ready (B'.test a).path u := by
    have startB : Ye.start (idx a.val) < u := by
      have h₁ := (between a.val).1
      have h₂ := (Pm a.val).lower_lt
      have h₃ := (Pm a.val).start_lt
      have h₄ : (B.test a.val).geometry.commonStart = (Pm a.val).wide.commonStart := by
        rw [testAt]
        exact (Pm a.val).cut_start
      change (B.test a.val).geometry.commonStart < u at past
      linarith
    refine floorB a.val u ?_ past (a.property u startB.le)
    change (A.test (ix a.val)).geometry.commonStart < u
    rw [(A.test (ix a.val)).geometry_backstep]
    exact (start2After (idx a.val)).trans_lt startB
  have explicitB' (a : κB) : ExplicitPath (B'.test a).path ((B'.test a).workingAnchor - Rp.backstep) := by
    rw [cutEq, testAt']
    refine ((explicit (ix a.val)).of_same (Q := (Pm a.val).test.path) rfl rfl (explicit (ix a.val)).free_marks
      le_rfl (A.test (ix a.val)).path_backstep).mono ?_
    have h₁ := start2After (idx a.val)
    change (A.test (ix a.val)).workingAnchor - R₁.backstep ≤ Ye.start (idx a.val) at h₁
    have h₂ := (between a.val).1
    have h₃ := (Pm a.val).lower_lt
    have h₄ := (Pm a.val).start_lt
    linarith
  have famB' : G.RoomFamily σ B' :=
    { tuned := fun a => famB.tuned a.val
      references := fun a => famB.references a.val
      free := fun a => famB.free a.val
      angular := famB.angular.elim fun p hp => ⟨p, hp.1, fun a => hp.2 a.val⟩
      taylor := famB.taylor.map fun T => {
        constant := T.constant
        constant_positive := T.constant_positive
        smallJets := T.smallJets
        real_jet_bound := fun a => T.real_jet_bound a.val
        positive_jet_small := fun L a => T.positive_jet_small L a.val
        comparison := fun a => T.comparison a.val }
      powers := fun a => famB.powers a.val }
  -- the vertical jets of the ordinary tests of the provisional family
  obtain ⟨Dv, Dv0, vt⟩ := Ye.tests.vertical_taylor (higherOrder ord Tq)
  have ordJetsB : ∃ D : ℝ, 0 ≤ D ∧ ∀ a sign j z, z ∈ usablePacketBand (B.test a) sign j → ∀ e, 0 < e → e ≤ Tq →
      ∀ l, ‖realJet e (fun w : ℝ => (B.test a).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
        realJet e (realTaylor (higherOrder ord Tq) (fun t => ((B.test a).ordinary.real_reference t l : ℂ)) z.re)
          z.im‖ ≤ D * |z.im| ^ (higherPower ord Tq + 1) := by
    refine ⟨Dv, Dv0, fun a sign j z usable e _ eK l => ?_⟩
    rw [testAt] at usable ⊢
    have thinZ : |z.im| < thin := (Pm a).thin_rooms sign j z (((Pm a).cut_rooms sign j).2 usable.1)
    have h := vt (idx a) l z.re z.im (thinZ.trans_le thinWidth) e (by unfold higherOrder; omega)
    change ‖realJet e (fun w : ℝ => ((Ye.tests.reindex idx).test Rp.jetOrder a).value
        ((z.re : ℂ) + Complex.I * w) l) z.im - realJet e (realTaylor (higherOrder ord Tq)
          (fun t => (((Ye.tests.reindex idx).test Rp.jetOrder a).real_reference t l : ℂ)) z.re) z.im‖ ≤ _
    rw [(Ye.tests.reindex idx).test_value, (Ye.tests.reindex idx).test_reference]
    refine h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) (thinZ.le.trans thinOne) ?_) Dv0)
    unfold higherOrder
    omega
  -- the solved gaps of the provisional family, from the lead past its cuts
  obtain ⟨farG, Cg, Kgr, commonG, Cg0, Kgr0, solvedAt⟩ := gapsAt B' (le_max_right _ _)
    (fun j => (joinG0 j).2 (Finset.mem_univ j))
    (fun j => by
      change 4 * (4 * Wq.maximumJoinEpsilon j) ≤ 16 * Wq.maximumJoinEpsilon j
      linarith)
    (le_max_right _ _) (le_max_right _ _) rfl
    (by change Wq.backstep + lead + 1 < Wq.backstep + lead + 2; linarith) famB'
    explicitB' floorB' fitB
    (ordJetsB.elim fun D h => ⟨D, h.1, fun a => h.2 a.val⟩) (N := Np) (M := M)
    (by change Tq ≤ Np; rw [hNp]; omega) (by change 2 ≤ Tq; omega) M0.le
    (fun a => BandDetermination.ofReferenceTaylor (B'.test a).path Np (B'.test a).path.domain_open Subset.rfl)
    (fun _ _ _ => rfl)
  obtain ⟨Hup, commonUp, upAt⟩ := G.roomFarUpward_threshold famB' fitB commonG (distance := lead - Rp.backstep)
    (fun i sign j z usable upward target farther column inside =>
      solvedAt i sign j z usable upward target (by linarith) column inside)
  obtain ⟨Hlog, commonLog, logAt⟩ := controlledFamily_logsReady B' Cg0 (logAccuracy_pos c)
  obtain ⟨Xr, rowsF⟩ := exists_rowFloor F
  obtain ⟨X₀, Yl, X₀1, -, geomAt⟩ := memberGeoms cPos Cg0 (by omega : 24 ≤ Tq)
  -- the constant of the depth of the first rooms
  set Dm : ℝ := memberDepthConstant (c.constant + 4 + 100) thin (ordinaryBound Rp.ordinary) (firstSlackSize Cg Tq)
    with hDm
  have Dm0 : 0 < Dm := memberDepthConstant_pos cPos thin0 (firstSlackSize_pos Cg0 Tq)
  set Dfin : ℝ := max Dm (1 / min 1 (c.constant + 104)) with hDfin
  have Dfin0 : 0 < Dfin := lt_of_lt_of_le Dm0 (le_max_left _ _)
  let Hlvl : RateThreshold m := levelThreshold X₀ (max Yl (max Xr (rowLevel F M))) (rowGap F)
  let HB : RateThreshold m := ⟨Hup.comparisons ++ (Hlog.comparisons ++ Hlvl.comparisons)⟩
  have commonHB : CommonFar B' HB := commonUp.append (commonLog.append (commonFar_levelThreshold B' _ _ _))
  obtain ⟨KB, commonKB, slackKB⟩ := commonHB.ready_with_left_slack
  -- the trial readings of the reference family
  set Lr : ℝ := Cg + ((((Np - 7 : ℕ) : ℝ) + ((R₁.taylorOrder - 7 : ℕ) : ℝ)) * max M A.commonBound +
    A.commonBound) with hLr
  have Lr0 : 0 ≤ Lr := by
    have := A.commonBound_positive
    have : 0 ≤ max M A.commonBound := le_max_of_le_left M0.le
    positivity
  have cJoinPos : ∀ i, 0 < c.join i := fun i => by rw [cJ]; exact Wq.maximumJoinEpsilon_positive i
  obtain ⟨Hread, commonRead, readsA⟩ := controlledFamily_trialReads A (L := Lr) (w := c.weight) (inner := inner)
    (power := c.power) (width := 1) Lr0 (by have := c.weight_large; linarith) (by rw [cP]; exact less)
    c.power_upper c.power_lower one_pos c.join cJoinPos
  -- readiness passes from the members to the provisional tests after both cuts
  obtain ⟨Hls, commonLs, transfer⟩ := LeftSlack.far_reads (A := A.reindex fun a : κB => ix a.val) (A' := B') shape
    (fun a => freeAll a.val) (fun a => boundA a.val) (fun a => boundB a.val) KB (fun e he => commonKB e he)
  -- the common threshold
  let farAll : RateThreshold m :=
    ⟨rayP.comparisons ++ (rayF.comparisons ++ (KB.comparisons ++ (Hread.comparisons ++
      ((rateGapThreshold A).comparisons ++ Hls.comparisons))))⟩
  have commonAll : CommonFar A farAll := commonRayP.append (commonRayF.append (CommonFar.append
    (fun e he => commonKB e he) (commonRead.append (CommonFar.append (fun _ mem => (rateGapThreshold_shape A mem).1)
      (fun e he => commonLs e he)))))
  have parts {P : FreePath F} {t : ℝ} (h : farAll.Ready P t) :
      rayP.Ready P t ∧ rayF.Ready P t ∧ KB.Ready P t ∧ Hread.Ready P t ∧ (rateGapThreshold A).Ready P t ∧
        Hls.Ready P t := by
    obtain ⟨h₁, h⟩ := (RateThreshold.ready_append rayP _).mp h
    obtain ⟨h₂, h⟩ := (RateThreshold.ready_append rayF _).mp h
    obtain ⟨h₃, h⟩ := (RateThreshold.ready_append KB _).mp h
    obtain ⟨h₄, h⟩ := (RateThreshold.ready_append Hread _).mp h
    obtain ⟨h₅, h⟩ := (RateThreshold.ready_append (rateGapThreshold A) _).mp h
    exact ⟨h₁, h₂, h₃, h₄, h₅, h⟩
  -- the member at one provisional test, from a start a lead past its cut where the thresholds of the provisional
  -- family are ready on
  have memberAt (a' : κB) (s η : ℝ) (η0 : 0 < η) (readsFrom : (Pm a'.val).wide.commonStart + lead ≤ s)
      (lowerLt : lower a'.val < s) (lateS : Y.start (ix a'.val) ≤ s + 2 * η)
      (beforePoint : s + 2 * η < (Y.point (ix a'.val)).re)
      (beyond : ∀ u, s ≤ u → HB.Ready (B'.test a').path u)
      (readyRead : Hread.Ready (A.test (ix a'.val)).path (Y.point (ix a'.val)).re) :
      (∃ Mb : WindowFrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
        c.power Wq Ye (idx a'.val) c.weight (c.constant + 104) (Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1)
        c.polylog error,
        Mb.test.geometry.commonStart = s + 2 * η ∧ Mb.test.path.start ≤ (A.test (ix a'.val)).path.start ∧
        Mb.test.geometry.sideWeight ≤ weight₀ ∧ Mb.test.geometry.bufferPower ≤ 8 ∧
        (∀ u, Mb.test.geometry.commonStart < u →
          0 < (G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) ∧
        ∀ sign (j : Fin m), j.val = 0 → ∀ u, Mb.test.geometry.commonStart < u →
          (Mb.test.geometry.room sign j).lower u ≤ -(min (1 / Mb.test.path.rate j u)
            ((G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) / Dfin)) ∧
      ∀ r : RepresentativeAt (Z.logarithm (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val)))
          (pathMark G.old S.context.firstBand (A.test (ix a'.val)).path.freeLog (Y.sign (ix a'.val))
            (Y.band (ix a'.val))) (Y.input (ix a'.val)),
        GrowthAt F ((Z.logarithm (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val))).value
            r.representative) (Y.input (ix a'.val)) (Y.band (ix a'.val)) Kgr
          ((A.test (ix a'.val)).path.referenceLog (Y.band (ix a'.val)) (Y.point (ix a'.val)).re) := by
    have later₂ : (Pm a'.val).wide.commonStart ≤ s := by linarith
    have beforeA : lower a'.val < (Y.point (ix a'.val)).re := by linarith
    have same := Y.curve_values (by norm_num) (ix a'.val) (smooth := smooth a'.val) beforeA (agree a'.val)
    -- the thresholds beyond the start
    have readyAt (v : ℝ) (hv : s ≤ v) := beyond v hv
    have upReady (v : ℝ) (hv : s ≤ v) : Hup.Ready (B'.test a').path v :=
      ((RateThreshold.ready_append Hup _).mp (readyAt v hv)).1
    have logReady (v : ℝ) (hv : s ≤ v) : Hlog.Ready (B'.test a').path v :=
      ((RateThreshold.ready_append Hlog _).mp ((RateThreshold.ready_append Hup _).mp (readyAt v hv)).2).1
    have lvlReady (v : ℝ) (hv : s ≤ v) : Hlvl.Ready (Pm a'.val).test.path v := by
      have h := ((RateThreshold.ready_append Hlog _).mp ((RateThreshold.ready_append Hup _).mp (readyAt v hv)).2).2
      rw [testAt'] at h
      exact h
    have lvl (v : ℝ) (hv : s < v) := levelThreshold_ready (lvlReady v hv.le)
    -- the far upward points
    have upAt' := upAt a'
    rw [testAt' a'] at upAt'
    have upReady' (v : ℝ) (hv : s ≤ v) : Hup.Ready (Pm a'.val).test.path v := by
      have h := upReady v hv
      rw [testAt'] at h
      exact h
    have farther (z : ℂ) (hz : s < z.re) : (Pm a'.val).test.workingAnchor + (lead - Rp.backstep) ≤ z.re := by
      change (Pm a'.val).wide.commonStart + Rp.backstep + (lead - Rp.backstep) ≤ z.re
      linarith
    have refJ (z : ℂ) (hz : s < z.re) : ∀ e, Tq < e → e ≤ Np → ∀ l,
        ‖realJet e (fun t => ((Pm a'.val).test.path.referenceBackground t l : ℂ)) z.re‖ ≤ M := by
      intro e _ he l
      simp only [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact jetsGB a'.val z.re (lowerLt.trans hz) l e (he.trans (Nat.le_succ _))
    have upFull := fun (sign : Bool) (j : Fin m) (z : ℂ) (hz : s < z.re)
        (usable : z ∈ usablePacketBand (Pm a'.val).test sign j) (upward : 0 < signedHeight sign z) =>
      upAt' sign j z (upReady' z.re hz.le) (farther z hz) usable upward (refJ z hz)
    -- the logarithms
    have logAt' := logAt a'
    rw [testAt' a'] at logAt'
    have logReady' (v : ℝ) (hv : s ≤ v) : Hlog.Ready (Pm a'.val).test.path v := by
      have h := logReady v hv
      rw [testAt'] at h
      exact h
    -- the horizontal phase
    have horiz : ∀ sign j, ∃ b' U : ℝ, ∀ z : ℂ, s < z.re → z ∈ usablePacketBand (Pm a'.val).test sign j →
        0 < signedHeight sign z → U < z.re →
        |fderiv ℝ (fun w => ((solvedDetermination G (Pm a'.val).test sign j).logarithm j w).im) z 1| ≤
          Real.exp (b' * (Pm a'.val).test.path.referenceLog j z.re) := by
      intro sign j
      obtain ⟨Dord, ordBound⟩ := RateFamily.exists_derivative_bound B
      have ordinary : ∀ w, w ∈ ((Pm a'.val).test.geometry.room sign j).domain →
          ‖deriv (Pm a'.val).test.ordinary.value w‖ ≤ Dord := by
        intro w hw
        have h := ordBound a'.val sign j w
        rw [testAt a'.val] at h
        exact h hw
      have one : 1 ≤ (Pm a'.val).test.geometry.jetOrder := by
        change 1 ≤ (Pm a'.val).cut.jetOrder
        rw [(Pm a'.val).cut_order]
        omega
      exact G.solvedLog_horizontal_upward (Pm a'.val).test
        (τ := pathMark G.old S.context.firstBand (Pm a'.val).test.path.freeLog sign j) (s := s) Kgr0.le one ordinary
        (fun w hw usable upward => by
          obtain ⟨h1, -, -, -, h5, -, -, -⟩ := upFull sign j w hw usable upward
          exact ⟨h1, (h5 j).1, (h5 j).2⟩)
        (fun w hw usable upward => by
          obtain ⟨-, -, -, -, -, -, -, h8⟩ := upFull sign j w hw usable upward
          exact h8)
    -- the geometry of the member
    obtain ⟨σ, G', commonStart, bgEq, logEq, weightEq, powerEq, joinEq, constantEq, bufferEq, errorEq, jetEq,
      polylogEq, firstLow, depthPos, rooms, classify, gaps, posUsable, negFlip, readsG⟩ := geomAt (Pm a'.val) le_rfl
      (fun r j pos _ => by rw [cW]; exact wDom r j pos) (by rw [cP]; exact baseLt) later₂ η0
      (fun v hv i => (lvl v hv).1 i)
      (fun v hv i => (le_max_left _ _).trans ((lvl v hv).2.1 i))
      (fun v hv => rowsF (Pm a'.val).test.path v M (lt_of_le_of_lt ((Pm a'.val).path_start.trans later₂) hv)
        (fun i => by
          have h := jetsGB a'.val v (lowerLt.trans hv) i 0 (by omega)
          rw [iteratedDeriv_zero] at h
          exact h)
        (lvl v hv).2.2 (fun i => (le_max_right _ _).trans ((lvl v hv).2.1 i)))
      (fun sign j z hz usable upward => by
        obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := upFull sign j z hz usable upward
        exact ⟨h1, h2, h3, h4⟩)
      (fun sign j z hz room D hD bg l jl => logAt' sign j z (logReady' z.re hz.le) room D hD bg l jl)
      horiz
    -- the member
    have cutPm (t : ℝ) (ht : s < t) : (Pm a'.val).test.workingAnchor - Rp.backstep < t := by
      change (Pm a'.val).wide.commonStart + Rp.backstep - Rp.backstep < t
      rw [add_sub_cancel_right]
      linarith
    have tagOld : ∀ s₁ : Bool, G.old (A.test (ix a'.val)).path.freeLog s₁ S.context.firstBand = G.tag := by
      obtain ⟨z, zre, usable, upward⟩ := exists_usable_above (Pm a'.val).test true fb0
        (cutPm ((Y.point (ix a'.val)).re) (by linarith))
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := upFull true S.context.firstBand z (by rw [zre]; linarith) usable upward
      exact h7 fb0
    have firstMark (sign : Bool) (x : Space (n + k)) (hx : x ∈ Z.realDomain) :
        pathMark G.old S.context.firstBand (A.test (ix a'.val)).path.freeLog sign Z.firstBand = Z.realLift x := by
      rw [realTag x hx, fb]
      simp [pathMark, tagOld sign]
    have rootMark : G.old (A.test (ix a'.val)).path.freeLog true S.context.firstBand =
        G.old (A.test (ix a'.val)).path.freeLog false S.context.firstBand := (tagOld true).trans (tagOld false).symm
    have memberAll : (∃ Mb : WindowFrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
        c.power Wq Ye (idx a'.val) c.weight (c.constant + 104) (Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1)
        c.polylog error, _) ∧
        Ye.point (idx a'.val) ∈ (G'.room (Ye.sign (idx a'.val)) (Ye.band (idx a'.val))).domain :=
      solvedWindowMember G bgCover logCover Ye le_rfl (idx a'.val) (tuned (ix a'.val)) Wq fit (Pm a'.val) (agree a'.val)
      (between a'.val).1 (jetsGB a'.val) thinOne thinWidth η0 later₂ beforePoint commonStart bgEq logEq weightEq
      powerEq joinEq constantEq bufferEq errorEq jetEq polylogEq rooms classify Cg0 (by omega) gaps posUsable negFlip
      readsG cJ (by rw [cW]; exact (le_max_left _ _).trans wReq) (by linarith [c.power_upper])
      (by change Wq.jetOrder + Wq.taylorOrder ≤ Np; simp only [hNp]; change Wq.jetOrder + Wq.taylorOrder ≤
        max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + Tq + 7; omega)
      (by
        change (A.test (ix a'.val)).path.anchor ≤ s + 2 * η + Wq.backstep
        have := starts (ix a'.val)
        linarith)
      (by omega) (by omega) M0.le (Lr := Lr) le_rfl
      (readsA (ix a'.val) (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.point (ix a'.val)) (Y.usable (ix a'.val))
        readyRead (by rw [cW]; exact sides.trans (A.test (ix a'.val)).side_weight_guard) (powers (ix a'.val))
        (fun p => by
          rw [cJ]
          have h1 := (A.test (ix a'.val)).join_epsilon_guard p
          have h2 := joins p
          linarith))
      (by omega) (le_max_right _ _) Cg0
      (fun sign j z hz usable upward => by
        obtain ⟨h1, -, -, -, -, h6, -, -⟩ := upFull sign j z hz usable upward
        exact ⟨h1, fun l p hp => h6 l p (le_min (hp.trans (le_max_right _ _)) (hp.trans (le_max_right _ _)))⟩)
      (fun sign j z hz usable upward l => by
        obtain ⟨-, -, -, -, h5, -, -, -⟩ := upFull sign j z hz usable upward
        exact h5 l)
      (fun sign t ht l => by
        obtain ⟨z, zre, usable, upward⟩ := exists_usable_above (Pm a'.val).test sign fb0 (cutPm t ht)
        obtain ⟨-, h2, -, -, -, -, -, -⟩ := upFull sign S.context.firstBand z (by rw [zre]; exact ht) usable upward
        have h := ((h2 fb0).2.2 l).2
        rw [zre] at h
        exact h)
      rootMark
      (fun sign t ht => firstMark sign _ (Ye.real_room (idx a'.val) t ((between a'.val).1.trans ht)))
    obtain ⟨⟨memberI, pathEq, srcEq, startEq', weightEq', lowerEq'⟩, inG'⟩ := memberAll
    refine ⟨⟨memberI, startEq', by rw [pathEq]; exact le_rfl, (weightEq'.trans cW).le, memberI.buffer_le,
      fun u hu => ?_, fun sign j hj u hu => ?_⟩, ?_⟩
    · rw [startEq'] at hu
      show 0 < G.firstBandDepth memberI.test.path.freeLog u (packetRealSourcePath memberI.test u)
      rw [pathEq, srcEq]
      exact depthPos u (by linarith)
    · rw [startEq'] at hu
      show (memberI.test.geometry.room sign j).lower u ≤ -(min (1 / memberI.test.path.rate j u)
        (G.firstBandDepth memberI.test.path.freeLog u (packetRealSourcePath memberI.test u)) / Dfin)
      rw [lowerEq' sign j hj u, pathEq, srcEq]
      exact cutFirst_le (lt_of_lt_of_le one_pos (X₀1.trans ((lvl u (by linarith)).1 j)))
        (G.firstBandDepth_nonneg _ _ _) (G.firstBandDepth_le_one _ _ _) (by linarith) Dm0 hDfin
        (firstLow sign j hj u hu)
    -- the growth of the solved logarithm at the input of the trial
    have thinPoint (zero : signedHeight (Y.sign (ix a'.val)) (Y.point (ix a'.val)) = 0) :
        |(Y.point (ix a'.val)).im| < thin := by
      have im0 : (Y.point (ix a'.val)).im = 0 := by
        cases hs : Y.sign (ix a'.val) <;> simp [signedHeight, lateralSign, hs] at zero ⊢ <;> linarith
      rw [im0, abs_zero]
      exact thin0
    have growPm := growth_of_upward (Pm a'.val).test
      (H := solvedLogarithms G (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val)))
      (τ := pathMark G.old S.context.firstBand (Pm a'.val).test.path.freeLog (Y.sign (ix a'.val))
        (Y.band (ix a'.val))) (s := s)
      (K := Kgr) (region := (G'.room (Y.sign (ix a'.val)) (Y.band (ix a'.val))).domain)
      (G'.room (Y.sign (ix a'.val)) (Y.band (ix a'.val))).isOpen_domain
      (fun w hw => by have := ((rooms _ _ hw).2).1; linarith)
      (fun w hw up => posUsable _ _ w (rooms _ _ hw).2 up)
      (fun w hw usable upward => by
        obtain ⟨-, -, -, -, -, -, -, h8⟩ := upFull (Y.sign (ix a'.val)) (Y.band (ix a'.val)) w hw usable upward
        exact h8)
      inG' (Y.upward (ix a'.val))
      (fun zero => PacketTest.input_continuousAt (Pm a'.val).test ((Pm a'.val).ordinary_range _ (thinPoint zero)).1
        (by rw [(Pm a'.val).test_path, curvePath_domain]; exact mem_univ _))
    have inputEq : (Pm a'.val).test.input (Y.point (ix a'.val)) = Y.input (ix a'.val) := by
      change Fin.append (((Ye.tests.reindex idx).test Rp.jetOrder a'.val).value (Y.point (ix a'.val)))
          (fun l => Complex.exp ((Pm a'.val).test.path.freeLog (Y.point (ix a'.val)) l)) = _
      rw [(Ye.tests.reindex idx).test_value]
      rfl
    have refEq : (Pm a'.val).test.path.referenceLog (Y.band (ix a'.val)) (Y.point (ix a'.val)).re =
        (A.test (ix a'.val)).path.referenceLog (Y.band (ix a'.val)) (Y.point (ix a'.val)).re :=
      (same (Y.band (ix a'.val))).1
    have logIn : LocalLiftedInclusion (Z.logarithm (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val)))
        (solvedLogarithms G (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val))) := by
      unfold solvedLogarithms
      rw [W.logarithm]
      exact slot.logarithm _ _ _
    rw [← inputEq, ← refEq]
    exact fun r => growthAt_of_inclusion logIn growPm r
  -- the member of a served trial: from the lead before its start when it leads its start, else at its point
  have choice (i : ι) (served : Y.ServedWith farAll (lead + 1) i) :
      (∃ Mb : WindowFrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
        c.power Wq Y i c.weight (c.constant + 104) (Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1)
        c.polylog error,
        Mb.test.geometry.sideWeight ≤ weight₀ ∧ Mb.test.geometry.bufferPower ≤ 8 ∧
        (∀ u, Mb.test.geometry.commonStart < u →
          0 < (G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) ∧
        (∀ sign (j : Fin m), j.val = 0 → ∀ u, Mb.test.geometry.commonStart < u →
          (Mb.test.geometry.room sign j).lower u ≤ -(min (1 / Mb.test.path.rate j u)
            ((G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) / Dfin)) ∧
        (∀ step : ℝ, lead + 1 ≤ step → Y.LeadsBy farAll step i → Mb.test.geometry.commonStart = Y.start i) ∧
        Mb.test.path.start ≤ (A.test i).path.start) ∧
      ∀ r : RepresentativeAt (Z.logarithm (Y.sign i) (Y.band i) (Y.band i))
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog (Y.sign i) (Y.band i)) (Y.input i),
        GrowthAt F ((Z.logarithm (Y.sign i) (Y.band i) (Y.band i)).value r.representative) (Y.input i)
          (Y.band i) Kgr ((A.test i).path.referenceLog (Y.band i) (Y.point i).re) := by
    obtain ⟨readyPoint, cases⟩ := served
    obtain ⟨-, -, readyKB, readyRead, -, -⟩ := parts readyPoint
    by_cases hL : ∃ step : ℝ, lead + 1 ≤ step ∧ Y.LeadsBy farAll step i
    · -- the leading trial: its member from the lead before its start, started at its start
      obtain ⟨step, stepLe, leads⟩ := hL
      obtain ⟨cutStep, readyStep, readyStart, slowStep, realStep⟩ := leads
      obtain ⟨rayPStep, rayFStep, -, -, -, -⟩ := parts readyStep
      obtain ⟨-, -, -, -, -, lsStart⟩ := parts readyStart
      have earlyI : early i := ⟨StripTests.SlowAbout.later slowStep fun i' => by linarith,
        by linarith, fun t ht => realStep t (by linarith)⟩
      have hpE : Hp.Ready (A.test i).path (Y.start i - (lead + 1 / 2)) :=
        rayPReady i _ cutStep rayPStep _ (by linarith)
      let e : κe := ⟨i, earlyI, hpE⟩
      have floorE : ∀ u, Ye.start (idx (Sum.inr e)) ≤ u → floorH.Ready (A.test (ix (Sum.inr e))).path u := by
        intro u hu
        change Y.start i - δ i ≤ u at hu
        rw [δe i earlyI] at hu
        exact rayFReady i _ cutStep rayFStep u (by linarith)
      let a' : κB := ⟨Sum.inr e, floorE⟩
      have hBefore : (Pm a'.val).wide.commonStart < Y.start i - (lead + 1 / 2) := (Pm a'.val).before
      have hLower : lower a'.val < Y.start i - (lead + 1 / 2) := (between a'.val).2
      have cutA : ((A.reindex fun a : κB => ix a.val).test a').geometry.commonStart < Y.start i := by
        change (A.test i).geometry.commonStart < Y.start i
        rw [(A.test i).geometry_backstep]
        linarith
      have startB : (B'.test a').geometry.commonStart < Y.start i := by
        rw [testAt']
        change (Pm a'.val).cut.commonStart < Y.start i
        rw [(Pm a'.val).cut_start]
        linarith
      have readyKBstart : KB.Ready (B'.test a').path (Y.start i) := transfer a' (Y.start i) cutA startB lsStart
      obtain ⟨s₀, -, lowerS, sLt, beyond⟩ := slackKB a' (max (lower a'.val) ((Pm a'.val).wide.commonStart + lead))
        (Y.start i) (by rw [cutEq a']; linarith) (max_lt (by linarith) (by linarith)) readyKBstart
      have lowerS₁ : lower a'.val < s₀ := (le_max_left _ _).trans_lt lowerS
      have readsS₀ : (Pm a'.val).wide.commonStart + lead < s₀ := (le_max_right _ _).trans_lt lowerS
      set η : ℝ := (Y.start i - s₀) / 4 with hη
      have η0 : 0 < η := by rw [hη]; linarith
      have sLe : s₀ ≤ Y.start i - 2 * η := by rw [hη]; linarith
      have pointAfter := Y.start_before i
      obtain ⟨⟨Mb, startEq, pathMb, rooms⟩, grows⟩ := memberAt a' (Y.start i - 2 * η) η η0 (by linarith)
        (by linarith) (by change Y.start i ≤ Y.start i - 2 * η + 2 * η; linarith)
        (by change Y.start i - 2 * η + 2 * η < (Y.point i).re; linarith)
        (fun u hu => beyond u (by linarith)) readyRead
      have late : Y.start i ≤ Mb.test.geometry.commonStart := by rw [startEq]; linarith
      refine ⟨⟨(Mb.ofEarlier late).ofReindex, rooms.1, rooms.2.1, rooms.2.2.1, rooms.2.2.2, fun _ _ _ => ?_, pathMb⟩,
        grows⟩
      change Mb.test.geometry.commonStart = Y.start i
      rw [startEq]
      ring
    · -- the trial with room after its start: its member at its point
      obtain ⟨cutI, readyStart, roomI⟩ := cases.resolve_right hL
      obtain ⟨rayPStart, rayFStart, -, -, -, -⟩ := parts readyStart
      have hpF : Hp.Ready (A.test i).path ((Y.point i).re - (lead + 1 / 2)) :=
        rayPReady i _ cutI rayPStart _ (by linarith)
      let f : κf := ⟨i, by linarith, hpF⟩
      have floorF : ∀ u, Ye.start (idx (Sum.inl f)) ≤ u → floorH.Ready (A.test (ix (Sum.inl f))).path u :=
        fun u hu => rayFReady i _ cutI rayFStart u hu
      let a' : κB := ⟨Sum.inl f, floorF⟩
      have hBefore : (Pm a'.val).wide.commonStart < (Y.point i).re - (lead + 1 / 2) := (Pm a'.val).before
      have hLower : lower a'.val < (Y.point i).re - (lead + 1 / 2) := (between a'.val).2
      have hStart : Y.start i < lower a'.val := (between a'.val).1
      have beforeA : lower a'.val < (Y.point i).re := by linarith
      have same := Y.curve_values (by norm_num) i (smooth := smooth a'.val) beforeA (agree a'.val)
      have readyKBcurve : KB.Ready (B'.test a').path (Y.point i).re := by
        rw [testAt']
        exact commonKB.ready_of_same same readyKB
      obtain ⟨s, -, lowerS, sLt, beyond⟩ := slackKB a'
        (max (lower a'.val) ((Pm a'.val).wide.commonStart + lead)) (Y.point i).re
        (by rw [cutEq a']; linarith) (max_lt (by linarith) (by linarith)) readyKBcurve
      have lowerLt : lower a'.val < s := (le_max_left _ _).trans_lt lowerS
      have readsS : (Pm a'.val).wide.commonStart + lead < s := (le_max_right _ _).trans_lt lowerS
      set η : ℝ := ((Y.point i).re - s) / 3 with hη
      have η0 : 0 < η := by rw [hη]; linarith
      have beforePoint : s + 2 * η < (Y.point i).re := by rw [hη]; linarith
      obtain ⟨⟨Mb, startEq, pathMb, rooms⟩, grows⟩ := memberAt a' s η η0 readsS.le lowerLt
        (by change Y.start i ≤ s + 2 * η; linarith) beforePoint beyond readyRead
      have late : Y.start i ≤ Mb.test.geometry.commonStart := by rw [startEq]; linarith
      exact ⟨⟨(Mb.ofEarlier late).ofReindex, rooms.1, rooms.2.1, rooms.2.2.1, rooms.2.2.2,
        fun step le leads => absurd ⟨step, le, leads⟩ hL, pathMb⟩, grows⟩
  refine ⟨farAll, Kgr, Dfin, commonAll, Kgr0, Dfin0, fun κ index ready => ?_, fun i served => (choice i served).2⟩
  have bound0 : 0 < Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1 := by positivity
  rw [← cP]
  obtain ⟨serving, testEq⟩ := WindowFrameServing.exists_ofMembers Y index
    (by rw [cW]; exact (le_max_left _ _).trans wReq) bound0
    (fun a => (choice (index a) (ready a)).1.choose)
    (fun a => (parts (ready a).1).2.2.2.2.1)
    Kgr Kgr0 (fun a => (choice (index a) (ready a)).2)
  refine ⟨serving, ⟨fun a => ?_, fun a => ?_, fun a u hu => ?_, fun a sign j hj u hu => ?_⟩, fun a => ?_, ?_⟩
  · rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.1
  · rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.2.1
  · rw [testEq a] at hu ⊢
    exact (choice (index a) (ready a)).1.choose_spec.2.2.1 u hu
  · rw [testEq a] at hu ⊢
    exact (choice (index a) (ready a)).1.choose_spec.2.2.2.1 sign j hj u hu
  · rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.2.2.2.2.2
  · intro step leadLe a leads
    rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.2.2.2.2.1 step leadLe leads

/-- An estimate at all admitted cuts supplies the particular provisional cut. -/
theorem roomChart_windowServesAt (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (Wq : PacketRequest m n k b) {V : Set (Space n)} {sideG : ℝ} {joinG : Fin m → ℝ} {jetsG : ℕ} {lead : ℝ}
    (lead0 : 0 ≤ lead) (joinG0 : ∀ j, 0 < joinG j ∧ (j ∈ Finset.univ → 4 * Wq.maximumJoinEpsilon j ≤ joinG j))
    (gapsAt : G.RoomWindowSolvedGapsLed σ ((roomOldRequest Wq).withBackstep (Wq.backstep + lead + 2)
      (roomOldRequest_backstep_le Wq lead0)) (max G.order (max 24 Wq.taylorOrder)) (max 24 Wq.taylorOrder)
      (Wq.backstep + lead + 1) V sideG joinG jetsG lead)
    {ρ : ℝ} (ρ0 : 0 < ρ)
    (roomInside : ∀ x : Space n, complexify x ∈ (concentricRoom b ρ0).larger → x ∈ V ∩ σ.ordinary)
    {nearP : Set (ComplexSpace n)}
    (slowP : JointGrowth.WindowBackgroundsIn Z nearP
      (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7 + 1)) :
    ∃ side : ℝ, WindowServesGrowingRoomsAt Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
      basePower (nearP ∩ (concentricRoom b ρ0).larger) (G.firstRayDepth Z)
      (max (max slowP.jets 2) (max 2 (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7)))
      Wq side (lead + 1) := by
  have atCut : G.RoomWindowGapsAtCut σ ((roomOldRequest Wq).withBackstep (Wq.backstep + lead + 2)
      (roomOldRequest_backstep_le Wq lead0)) (max G.order (max 24 Wq.taylorOrder)) (max 24 Wq.taylorOrder)
      (Wq.backstep + lead + 1) V sideG joinG jetsG lead := by
    intro Q ι A side joins joinsOld jet taylor eq short family explicit floor fit
    exact gapsAt A side joins joinsOld jet taylor eq.le short family explicit floor fit
  exact G.roomChart_windowServesAtCut anchors weight0 σ slot bgCover logCover baseGt baseLe Wq
    lead0 joinG0 atCut ρ0 roomInside slowP

/-- Choose the longer provisional family before taking its shorter reading
cut. The offered lead includes the prepared reserve. -/
theorem roomChart_windowServesAtPreparedCut (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (Wq : PacketRequest m n k b) {V : Set (Space n)} {sideG : ℝ} {joinG : Fin m → ℝ} {jetsG : ℕ} {lead : ℝ}
    (lead0 : 0 ≤ lead) (joinG0 : ∀ j, 0 < joinG j ∧ (j ∈ Finset.univ → 4 * Wq.maximumJoinEpsilon j ≤ joinG j))
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (gapsAt : G.PreparedRoomWindowGapsAtCut σ ((roomOldRequest Wq).withBackstep (Wq.backstep + (lead + reserve + 1) + 2)
      (roomOldRequest_backstep_le Wq (by linarith))) (max G.order (max 24 Wq.taylorOrder)) (max 24 Wq.taylorOrder)
      (Wq.backstep + lead + 2) V sideG joinG jetsG lead reserve nonnegative)
    {ρ : ℝ} (ρ0 : 0 < ρ)
    (roomInside : ∀ x : Space n, complexify x ∈ (concentricRoom b ρ0).larger → x ∈ V ∩ σ.ordinary)
    {nearP : Set (ComplexSpace n)}
    (slowP : JointGrowth.WindowBackgroundsIn Z nearP
      (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7 + 1)) :
    ∃ side : ℝ, WindowServesGrowingRoomsAt Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
      basePower (nearP ∩ (concentricRoom b ρ0).larger) (G.firstRayDepth Z)
      (max (max slowP.jets 2) (max 2 (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7)))
      Wq side (lead + reserve + 1 + 1) := by
  have effective0 : 0 ≤ lead + reserve + 1 := by linarith
  have readCut0 : 0 < Wq.backstep + lead + 2 := by linarith [Wq.backstep_positive]
  have cutEq : Wq.backstep + lead + 2 + reserve = Wq.backstep + (lead + reserve + 1) + 1 := by ring
  have atCut : G.RoomWindowGapsAtCut σ
      ((roomOldRequest Wq).withBackstep (Wq.backstep + (lead + reserve + 1) + 2)
        (roomOldRequest_backstep_le Wq effective0))
      (max G.order (max 24 Wq.taylorOrder)) (max 24 Wq.taylorOrder)
      (Wq.backstep + lead + 2 + reserve) V sideG joinG jetsG (lead + reserve + 1) :=
    fun {R ι} A => PreparedRoomWindowGapsAtCut.onLonger (G := G) readCut0 lead0 gapsAt (R := R) (ι := ι) A
  rw [cutEq] at atCut
  exact G.roomChart_windowServesAtCut anchors weight0 σ slot bgCover logCover baseGt baseLe Wq
    effective0 joinG0 atCut ρ0 roomInside slowP

end SheetGraph

#print axioms SheetGraph.roomChart_windowServesAtCut
#print axioms SheetGraph.roomChart_windowServesAt
#print axioms SheetGraph.roomChart_windowServesAtPreparedCut

end Hilbert16.CleanRoom
