import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.FittedNativeMemberReply
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.PreparedOldMemberFrames
import Hilbert16.CleanRoom.Calculus.ReservedMemberRepliesAtCompactCaller
/-! # The fitted numerical schedule of a prepared old reply -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g) (a : law.Answer)

/-- The trial room uses only the fixed comparison order, the real
branch neighborhood and the terminal radius. -/
def memberTrialArea (Gx : SheetGraph Xw L weight) (one : Xw.square.OneRoomReads)
    (anchors : PacketRegimeWitness C₀) (order : ℕ) {U : Set (Space n)} (openU : IsOpen U) (inU : b ∈ U)
    {ρ : ℝ} (ρ0 : 0 < ρ) : Set (ComplexSpace n) :=
  let probe := Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors Gx.wideSheetRoom order
  let realPart : ComplexSpace n → Space n := fun z j => (z j).re
  (((exists_preparedMemberRoomBox Gx openU inU).choose ∩
    (ball (Blueprint.complexify b) probe.choose ∩ L.complexDomain)) ∩
    realPart ⁻¹' probe.choose_spec.choose) ∩ (exists_preparedTerminalNeighbourhood Gx ρ0).choose

/-- The sum of the reference allowances uses only the frame lead
and the numerical reserves of the two trials. -/
def memberReferenceLimit (root step cutoff padding frameLead r : ℝ) : ℝ :=
  let work := max step frameLead
  let cut := max cutoff (work + 1 + work + 3)
  max root (max (work + (max cut r + padding) + 4) (16 + work + r))

set_option maxHeartbeats 4800000 in
/-- A common frame and the selected cleanup plans serve a compact
caller inside the fixed trial room. The old answer may carry the
original transitions and request only the deleted child jets.
Source: `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.preparedMemberSchedule_fromPlans
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (short : law.ShortWindows)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {order J broad d : ℕ} (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    (orderLarge : m + 6 ≤ order)
    (rootWord : d + 1 ≤ J + 3)
    {ρ : ℝ} (ρ0 : 0 < ρ)
    {depth : RayDepth V.chart}
    {cleanPower : ℝ} (power : V.power < cleanPower)
    {C' : PacketCore Gx.graph.Lift F n b} (V' : ServedChart C')
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (less : V'.power < V.power)
    (markNames : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    {clean : Bool} (e : Fin v) (equations : Fin q → Fin v)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (K : CleanupMember q clean → PacketCore Tag F (n + q) (Fin.append b u))
    (atlas : ∀ i, (K i).toPacketAtlas = (i.core S (old e).core).toPacketAtlas)
    (D : ∀ i : CleanupMember q clean, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (reserveBounded : Prop)
    (receipts : ∀ i, DatumReceipts (D i))
    (carried : ∀ i (plan : PacketRequest m (n + q) k (Fin.append b u)) {ν : Type}
        (U : ControlledPacketTests F (Fin.append b u)
          (((D i).plan plan).working.familyAdmission ((D i).familyReserve plan)
            ((D i).familyReserve_nonnegative plan)) ν),
      ChartCarries V.chart cleanPower U → (D i).carrier.Carries U)
    (background : ∀ i : CleanupMember q clean, (K i).background = V.chart.background)
    (logarithm : ∀ i : CleanupMember q clean, (K i).logarithm = V.chart.logarithm)
    {capRoot : Fin m → ℝ} {reserveRoot : ℝ} {rootsRoom U : Set (Space n)}
    {rootJets branchJets : ℕ} (root0 : 0 ≤ reserveRoot) (capRoot0 : ∀ j, 0 < capRoot j)
    (openU : IsOpen U) (inU : b ∈ U) (rootRoom : U ⊆ rootsRoom)
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U branchJets ρ)
    (rootAt : ∀ W : PacketRequest m (n + q) k (Fin.append b u), (∀ j, W.maximumJoinEpsilon j ≤ capRoot j) →
      ∃ side : ℝ, ∀ cut : ℝ, Gx.PreparedRoomWindowSheetsAtCutWithReference Gx.wideSheetRoom W (J + 3)
        broad cut rootsRoom side capRoot rootJets ρ 0 reserveRoot root0)
    (cleanupJets : CleanupMember q clean → ℕ)
    (cleanupNear : CleanupMember q clean → Set (ComplexSpace (n + q)))
    (cleanupRoom : CleanupMember q clean → OrdinaryRoom (n + q) (Fin.append b u))
    (capClean : Fin m → ℝ) (lead cleanupFrameLead : CleanupMember q clean → ℝ)
    (cleanStep cutoff paddingBound : ℝ)
    (cleanupDomains : ∀ i, IsOpen (cleanupNear i) ∧ Blueprint.complexify (Fin.append b u) ∈ cleanupNear i)
    (capClean0 : ∀ j, 0 < capClean j) (cleanStep0 : 0 ≤ cleanStep)
    (time : ∀ i, lead i ≤ cleanStep ∧ cleanupFrameLead i ≤ cleanStep)
    (permitted : law.Answer → Prop)
    (select : ∀ a : law.Answer, permitted a → ∀ primary : ℝ, cutoff ≤ primary →
      let W := (law.working a).controls
      (∀ j, 4 * W.maximumJoinEpsilon j ≤ capClean j) →
      ∃ (plan : CleanupMember q clean → ChildCut m k (Fin.append b u))
        (ask : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
        (padding : ℝ) (padding0 : 0 ≤ padding) (side : CleanupMember q clean → ℝ) (sideFloor : ℝ),
        (reserveBounded → padding ≤ paddingBound) ∧ ∀ i,
          let O := (plan i).working
          (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
          W.backstep + primary + padding ≤ (O.familyAdmission padding padding0).backstep ∧
          (plan i).reserve ≤ padding ∧
          cleanupNear i ∩ (cleanupRoom i).larger ⊆ O.ordinary.larger ∧ side i ≤ sideFloor ∧
          WindowServesRoomsAt V.chart V.mark order cleanPower (cleanupNear i) depth (cleanupJets i)
            (O.familyAdmission padding padding0) (side i) (cleanupFrameLead i) ∧
          (∀ w : List (ComplexDerivativeSlot (n + q + k)), w.length ≤ d → w ∈ (ask i).derivatives) ∧
          TrialCleanupInput (law := law) a (i.oldIndex e equations) (i.cuts need e equations)
            (supply i) (plan i) (ask i) d (lead i) cleanPower)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) :
    let near := memberTrialArea Gx one anchors order openU inU ρ0
    let N := ∑ i : CleanupMember q clean, cleanupJets i
    let baseJets := max rootJets (max (max branchJets (J + 2)) (order + 4))
    let rootCleanupCap := fun j => min (capRoot j) (capClean j / 4)
    (∀ j, 0 < rootCleanupCap j) ∧ IsOpen near ∧ Blueprint.complexify b ∈ near ∧
    ∀ template frameCap frameNear frameJets frameLead,
      PreparedOldMemberFrameService law (depth := depth) (order := order) template N frameCap frameNear frameJets frameLead →
    ∃ (jets : ℕ) (ambient : Set (ComplexSpace (n + q)))
      (reserveLimit : ℝ → ℝ),
      ambient = ((((frameNear ∩ template.ordinary.larger) ∩ ball (Blueprint.complexify (Fin.append b u)) ρ) ∩
        {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}) ∩
        ⋂ i, cleanupNear i ∩ (cleanupRoom i).larger) ∧
      IsOpen ambient ∧ Blueprint.complexify (Fin.append b u) ∈ ambient ∧
      jets ≤ max baseJets frameJets ∧
      (∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
        Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      reserveLimit = memberReferenceLimit reserveRoot cleanStep cutoff paddingBound frameLead ∧
      Monotone reserveLimit ∧ (∀ r, 0 ≤ reserveLimit r) ∧
      ∀ a : law.Answer, law.On a univ → permitted a → template.SameBeforeCeiling ((law.working a).controls.withItems template) →
        (law.working a).controls.safeIntervalLength ≤ 1 →
        (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ min (frameCap j) (rootCleanupCap j)) →
          ∃ (reserve side : ℝ), 13 ≤ reserve ∧
            (reserveBounded → reserve ≤ reserveLimit (law.reserve a)) ∧
            ∀ c : PacketRequest m n k b, TrialControls Gx.graph near (law.working a).controls side jets c →
              closure (convexHull ℝ (L.complexInput '' closure c.ordinary.larger)) ⊆ ambient →
              c.backstep + 13 ≤ (law.working a).controls.backstep → c.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
              ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
                SheetPreparedAdmission A reserve →
                law.WithTrialControls a scheduled fun floor =>
                  ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1),
                    ReservedMemberReplies law short Y clean e equations need floor := by
  classical
  let cleanupOrder := ∑ i : CleanupMember q clean, cleanupJets i
  have cleanupBound (i : CleanupMember q clean) : cleanupJets i ≤ cleanupOrder :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (cleanupJets j)) (Finset.mem_univ i)
  obtain ⟨κ, curveRoom, room', κ0, openCurve, curveGerm, openRoom, germRoom, radEq, curveEq, boxEq, prepared⟩ :=
    Gx.exists_reservedMemberReplies_atCompactCaller_of_cleanupAtlases law cleanupOrder short oldMark one anchors
      (d := d) (ρ := ρ) (order := order) (J := J) (depth := depth) (rootJets := rootJets)
      (rootReserve0 := root0) (rootCap := capRoot)
      branch orders rootOrder orderLarge rootWord rootRoom le_rfl V' slot powerFit less openU inU
      e equations need power K atlas D supply cleanupJets cleanupNear cleanupFrameLead lead receipts carried background logarithm
      scheduled
  let geomRoom := ball (Blueprint.complexify b) κ ∩ L.complexDomain
  have inBase : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have openGeom : IsOpen geomRoom := isOpen_ball.inter L.complex_open
  have geomGerm : Blueprint.complexify b ∈ geomRoom := ⟨mem_ball_self κ0, L.complex_contains⟩
  let realPart : ComplexSpace n → Space n := fun z j => (z j).re
  have realContinuous : Continuous realPart :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  have realComplexify (x : Space n) : realPart (Blueprint.complexify x) = x := by
    funext j
    exact Complex.ofReal_re (x j)
  have curveContains : Blueprint.complexify b ∈ realPart ⁻¹' curveRoom := by
    change realPart (Blueprint.complexify b) ∈ curveRoom
    rwa [realComplexify]
  let terminalRoom := (exists_preparedTerminalNeighbourhood Gx ρ0).choose
  obtain ⟨openTerminal, terminalGerm, fits⟩ := (exists_preparedTerminalNeighbourhood Gx ρ0).choose_spec
  let near := ((room' ∩ geomRoom) ∩ realPart ⁻¹' curveRoom) ∩ terminalRoom
  have openNear : IsOpen near :=
    ((openRoom.inter openGeom).inter (openCurve.preimage realContinuous)).inter openTerminal
  have eq : memberTrialArea Gx one anchors order openU inU ρ0 = near := by
    unfold memberTrialArea near geomRoom
    rw [radEq, curveEq, boxEq]
  dsimp only
  rw [eq]
  refine ⟨fun j => lt_min (capRoot0 j) (div_pos (capClean0 j) four_pos), openNear,
    ⟨⟨⟨germRoom, geomGerm⟩, curveContains⟩, terminalGerm⟩, ?_⟩
  intro template frameCap frameNear frameJets frameLead settings
  obtain ⟨openFrame, germ, lead0, frames⟩ := settings
  let step := max cleanStep frameLead
  let span := step + 1
  obtain ⟨jets', exactOrder, prepare⟩ := @prepared frameNear frameJets frameLead frameLead span
  let cleanupCut := max cutoff (span + step + 3)
  have step0 : 0 ≤ step := cleanStep0.trans (le_max_left _ _)
  have baseCut : cutoff ≤ cleanupCut := le_max_left _ _
  have baseMargin : span + step + 3 ≤ cleanupCut := le_max_right _ _
  let oldBase := Blueprint.complexify (Fin.append b u)
  let oldRealPart : ComplexSpace (n + q) → Space (n + q) := fun z j => (z j).re
  have oldRealContinuous : Continuous oldRealPart :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  let cleanupDomain := ⋂ i, cleanupNear i ∩ (cleanupRoom i).larger
  let ambient := (((frameNear ∩ template.ordinary.larger) ∩ ball oldBase ρ) ∩
    oldRealPart ⁻¹' V.chart.ordinaryDomain) ∩ cleanupDomain
  have ambientOpen : IsOpen ambient :=
    ((((openFrame.inter template.ordinary.larger_open).inter isOpen_ball).inter
      (V.chart.ordinaryDomain_open.preimage oldRealContinuous)).inter
      (isOpen_iInter_of_finite fun i => (cleanupDomains i).1.inter (cleanupRoom i).larger_open))
  have realGerm : oldRealPart oldBase ∈ V.chart.ordinaryDomain := by
    simpa [oldRealPart, oldBase, Blueprint.complexify] using V.chart.ordinary_contains
  have ambientGerm : oldBase ∈ ambient :=
    ⟨⟨⟨⟨germ, template.ordinary.closure_inside (subset_closure template.ordinary.contains_germ)⟩,
      mem_ball_self ρ0⟩, realGerm⟩,
      mem_iInter.mpr fun i => ⟨(cleanupDomains i).2,
        (cleanupRoom i).closure_inside (subset_closure (cleanupRoom i).contains_germ)⟩⟩
  have spanLarge : step < span := by dsimp [span]; linarith
  have stepMain : frameLead ≤ step := le_max_right _ _
  let reserveLimit (r : ℝ) :=
    max reserveRoot (max (step + (max cleanupCut r + paddingBound) + 4) (16 + step + r))
  have limitMono : Monotone reserveLimit := by
    intro x y le
    exact max_le_max le_rfl (max_le_max
      (add_le_add (add_le_add le_rfl (add_le_add (max_le_max le_rfl le) le_rfl)) le_rfl)
      (add_le_add le_rfl le))
  have limit0 (r : ℝ) : 0 ≤ reserveLimit r := root0.trans (le_max_left _ _)
  refine ⟨jets', ambient, reserveLimit, rfl, ambientOpen, ambientGerm,
    ?_, fun t h => fits t h.2, rfl, limitMono, limit0, ?_⟩
  · rw [exactOrder]
    omega
  intro a onU allowed same safe below
  let pairedReserve := law.reserve a
  have pairedReserve0 := law.reserve_nonnegative a
  let primary := max cleanupCut pairedReserve
  have cutLe : cutoff ≤ primary := baseCut.trans (le_max_left _ _)
  have primary0 : 0 ≤ primary := pairedReserve0.trans (le_max_right _ _)
  let W := (law.working a).controls
  have rootAngles j := (below j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have frameAngles j := (below j).trans (min_le_left _ _)
  have cleanAngles (j : Fin m) : 4 * W.maximumJoinEpsilon j ≤ capClean j := by
    have le := (below j).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨plan, ask, padding, padding0, cleanupSide, sideFloor, paddingLe, planPaid⟩ := select a allowed primary cutLe cleanAngles
  let earlierReserve := primary + padding
  have earlierReserve0 : 0 ≤ earlierReserve := add_nonneg primary0 padding0
  have oldEnough : pairedReserve ≤ earlierReserve := (le_max_right _ _).trans (le_add_of_nonneg_right padding0)
  have cleanupEnough : span + padding + step + 3 ≤ earlierReserve := by
    have := baseMargin.trans (le_max_left cleanupCut pairedReserve)
    dsimp [earlierReserve, primary]
    linarith
  let reserve := max reserveRoot (max (step + earlierReserve + 4) (16 + step + pairedReserve))
  have reserveLe (bounded : reserveBounded) : reserve ≤ reserveLimit pairedReserve := by
    exact max_le_max le_rfl (max_le_max
      (add_le_add (add_le_add le_rfl (add_le_add le_rfl (paddingLe bounded))) le_rfl) le_rfl)
  have reserve0 : 0 ≤ reserve := root0.trans (le_max_left _ _)
  have reserveMain : step + earlierReserve + 4 ≤ reserve := (le_max_left _ _).trans (le_max_right _ _)
  have pairedEnough : 16 + step + pairedReserve ≤ reserve := (le_max_right _ _).trans (le_max_right _ _)
  have reserveColumns : 16 + step ≤ reserve :=
    (le_add_of_nonneg_right pairedReserve0).trans pairedEnough
  obtain ⟨rootSide, root⟩ := rootAt W rootAngles
  obtain ⟨side, sideColumns, service, columns⟩ :=
    frames a same frameAngles earlierReserve pairedReserve sideFloor earlierReserve0 pairedReserve0 le_rfl
  let high := W.forSweepOrder cleanupOrder
  let earlier := (high.raiseSideWeight sideFloor).withBackstep (W.backstep + earlierReserve) (le_add_of_nonneg_right earlierReserve0)
  have fitBack : high.Refines earlier :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_max_left _ _, fun _ => le_rfl, fun _ h => h,
      subset_rfl, le_rfl, le_rfl, le_add_of_nonneg_right earlierReserve0, subset_rfl, subset_rfl, fun _ h => h⟩
  have jet (i : CleanupMember q clean) : cleanupJets i ≤ earlier.jetOrder := (cleanupBound i).trans (le_max_left _ _)
  have taylor (i : CleanupMember q clean) : cleanupJets i ≤ earlier.taylorOrder := (cleanupBound i).trans (le_max_left _ _)
  have commonRoom : template.ordinary = (law.working a).controls.ordinary := same.ordinary.symm
  have ambientFit : ambient ⊆ (((frameNear ∩ W.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
      ball oldBase ρ) ∩ oldRealPart ⁻¹' V.chart.ordinaryDomain := by
    intro z hz
    have ordinary : z ∈ W.ordinary.larger := commonRoom ▸ hz.1.1.1.2
    exact ⟨⟨⟨⟨hz.1.1.1.1, ordinary⟩, short.fits a (subset_closure ordinary)⟩, hz.1.1.2⟩, hz.1.2⟩
  have askWords (i : CleanupMember q clean) := (planPaid i).2.2.2.2.2.2.1
  have extra (i : CleanupMember q clean) : (plan i).reserve ≤ padding := (planPaid i).2.2.1
  have payCleanup {probe : Set (ComplexSpace (n + q))} (inside : probe ⊆ ambient) (i : CleanupMember q clean) :
      let O := (plan i).working
      (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
        earlier.backstep ≤ (O.familyAdmission padding padding0).backstep ∧
        probe ⊆ O.ordinary.larger ∧
        cleanupSide i ≤ sideFloor ∧
        WindowServesRoomsAt V.chart V.mark order cleanPower (cleanupNear i) depth (cleanupJets i)
          (O.familyAdmission padding padding0) (cleanupSide i) (cleanupFrameLead i) ∧
        TrialCleanupInput (law := law) a (i.oldIndex e equations) (i.cuts need e equations)
          (supply i) (plan i) (ask i) d (lead i) cleanPower := by
    obtain ⟨joins, back, _, sameBox, side, serve, _, reply⟩ := planPaid i
    refine ⟨joins, ?_, ?_, side, serve, reply⟩
    · change W.backstep + earlierReserve ≤ _
      dsimp only [earlierReserve]
      linarith only [back]
    · exact fun _ hz => sameBox (mem_iInter.mp (inside hz).2 i)
  refine ⟨reserve, max rootSide (max side sideColumns), by linarith, reserveLe, ?_⟩
  intro c controls hullFit clock collar
  have enoughColumns : (13 : ℝ) + pairedReserve + step + 3 ≤ reserve := by linarith [pairedEnough]
  have fit : TrialControls Gx.graph room' W (max rootSide (max side sideColumns)) jets' c :=
    { controls with close := fun _ h => (controls.close h).1.1.1 }
  have callerFit : closure c.ordinary.larger ⊆ geomRoom := fun _ h => (controls.close h).1.1.2
  let image := L.complexInput '' closure c.ordinary.larger
  have imageCompact : IsCompact image := c.ordinary.larger_compact_closure.image_of_continuousOn
    (L.complex_analytic.continuousOn.mono fun _ h => (callerFit h).2)
  have imageGerm : oldBase ∈ image := by
    change Blueprint.complexify (Fin.append b u) ∈ image
    rw [← inBase]
    exact mem_image_of_mem _ (subset_closure (c.ordinary.closure_inside (subset_closure c.ordinary.contains_germ)))
  obtain ⟨probe, imageFit, closureFit⟩ :=
    (cleanupProbeRoom_exists_iff_closedConvexHull_subset imageCompact imageGerm ambientOpen).mpr hullFit
  have probeFit : probe.larger ⊆ ambient := subset_closure.trans closureFit
  have probeCaller : closure c.ordinary.larger ⊆
      ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' probe.larger) := by
    intro t ht
    exact ⟨(callerFit ht).1, (callerFit ht).2,
      probe.closure_inside (subset_closure (imageFit (mem_image_of_mem _ ht)))⟩
  have fitCurve (x : Space n) (hx : Blueprint.complexify x ∈ c.ordinary.larger) : x ∈ curveRoom := by
    have read := (controls.close (subset_closure hx)).1.2
    change realPart (Blueprint.complexify x) ∈ curveRoom at read
    rwa [realComplexify] at read
  intro ι A angular inChart admitted
  have trial := prepare (ambient := probe.larger) probe.larger_open probe.larger_convex
    (fun i z hz => (mem_iInter.mp (probeFit hz).2 i).1)
    step0 stepMain stepMain earlierReserve0 reserve0 padding0 reserveMain reserveColumns
    (le_max_left _ _) spanLarge cleanupEnough
    (fun i => ⟨(time i).1.trans (le_max_left _ _), (time i).2.trans (le_max_left _ _)⟩)
    a onU oldEnough sideFloor fitBack service safe (probeFit.trans ambientFit) (root c.backstep)
    rootAngles jet taylor plan ask askWords extra cleanupSide (payCleanup probeFit)
    probeCaller fitCurve (columns clock enoughColumns) fit rfl (by linarith) collar A angular inChart admitted
  cases scheduled with
  | none =>
    obtain ⟨Y, ready⟩ := trial
    exact ⟨Y.atEqualMarks markNames.symm, ReservedMemberReplies.withEqualMarks law short ready markNames.symm⟩
  | some schedule =>
    intro trialPower precision
    obtain ⟨Y, ready⟩ := trial trialPower precision
    exact ⟨Y.atEqualMarks markNames.symm, ReservedMemberReplies.withEqualMarks law short ready markNames.symm⟩

end Hilbert16.CleanRoom.Series
