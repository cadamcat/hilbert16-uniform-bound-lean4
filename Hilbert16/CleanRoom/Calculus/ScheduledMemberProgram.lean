import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FittedNativeMemberReply
import Hilbert16.CleanRoom.Calculus.FittedPreparedMemberScheduleAtCompactCaller
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedMemberCarrier
import Hilbert16.CleanRoom.Calculus.PreparedOldMemberFrames
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledCommonChildren
import Hilbert16.CleanRoom.Calculus.ScheduledCommonRoot
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledMemberCeilings
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPayment
import Hilbert16.CleanRoom.Calculus.ScheduledOldLead
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledTrialImage
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # The common domain of one member of a solved list

Fix the sheet and real branch domains, the old frame room and the
room of the deleted children. Fit the image of the caller into a
ball in their intersection. The angle at a band then pays the
price of just the transitions selected at that band.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,494–537,795–869,971–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth JointGrowth.ReserveDraft
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {t : ℝ} {low : 2 < t} {high : t < V.power}
  (law : PreparedListAnswerData ((V.atPower t low high.le).restrict cut) old g)
  (Gx : SheetGraph Xw L weight) {C' : PacketCore Gx.graph.Lift F n b} (V' : ServedChart C')
  {clean : Bool} (e : Fin v) (equations : Fin q → Fin v)

local notation "primary" => V.atPower t low high.le
local notation "I" => CleanupMember q clean
local notation "K" => (fun i : I => FrameAtom.core (old (CleanupMember.oldIndex e equations i)))

def MemberProgram (short : law.ShortWindows) (ρ : ℝ) (zone : Set (ComplexSpace n))
    (base : Fin m → ℝ) (rate : I → ℝ) : Prop :=
  ∀ (items : MemberKept m v) (Wi : PacketRequest m n k b) (d : ℕ)
    (scheduled : Option (ScheduledReplyControls ((primary).restrict cut))),
    let need := items.request Wi d (concentricRoom (Fin.append b u) one_pos)
    let cap := memberAngle e equations old items base rate Wi
    ∃ readOrder : ℕ → ℕ, ∀ model : PacketRequest m (n + q) k (Fin.append b u),
      ∃ (jets : ℕ) (reserveLimit : ℝ → ℝ),
        (∀ B : ℕ, model.jetOrder ≤ B → model.taylorOrder ≤ B → jets ≤ readOrder B) ∧
        (∀ B : ℕ, model.jetOrder ≤ B → model.taylorOrder ≤ B → reserveLimit B ≤ readOrder B) ∧
        Monotone reserveLimit ∧ (∀ r, 0 ≤ reserveLimit r) ∧
        ∀ a : law.Answer, law.On a univ → (∀ x, DemandsIn (need x) ((law.working a).member x)) →
          model.SameBeforeCeiling ((law.working a).controls.withItems model) →
          (law.working a).controls.safeIntervalLength ≤ 1 →
          (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) →
          law.WithTrialControls a scheduled fun floor =>
            ∃ (reserve side : ℝ), 13 ≤ reserve ∧ reserve ≤ reserveLimit (law.reserve a) ∧
              ∀ c : PacketRequest m n k b, TrialControls Gx.graph zone (law.working a).controls side jets c →
                c.backstep + 13 ≤ (law.working a).controls.backstep →
                c.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
                ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
                  SheetPreparedAdmission A reserve →
                  ∃ Y : WindowSheetService Gx.graph (primary) V'.mark Gx.wide.value (limitJacobian P) ρ
                      (law.working a).controls A (d + 1),
                    ReservedMemberReplies law short Y clean e equations need floor

set_option maxHeartbeats 4200000 in
theorem commonMemberProgram (short : law.ShortWindows) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) {ρ : ℝ} (ρ0 : 0 < ρ) (root : Gx.CommonMemberRoots ρ)
    {order : ℕ} (large : m + 6 ≤ order) {depth : RayDepth V.chart}
    {frameRoom : Set (ComplexSpace (n + q))} (frameOpen : IsOpen frameRoom)
    (frameGerm : Blueprint.complexify (Fin.append b u) ∈ frameRoom)
    {upper : Fin m → ℝ} (upper0 : ∀ j, 0 < upper j)
    (frame : ∀ B, ∃ jets, ∀ Q : PacketRequest m (n + q) k (Fin.append b u),
      Q.jetOrder ≤ B → Q.taylorOrder ≤ B → (∀ j, Q.maximumJoinEpsilon j ≤ upper j) →
      WindowServesRoomsWith V.chart V.mark order t frameRoom depth jets Q)
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (less : V'.power < t)
    (marks : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    (atlas : ∀ i : I, (K i).toPacketAtlas = (i.core S (old e).core).toPacketAtlas)
    (positive : ∀ i : I, (K i).tree.array.IsPositive)
    (D : ∀ i : I, PacketData (K i)) (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (receipts : ∀ i, DatumReceipts (D i)) (carried : ∀ i, CarriedOn (D i) V.chart V.power)
    {childRoom : Set (ComplexSpace (n + q))} (openChildren : IsOpen childRoom)
    (inChildren : Blueprint.complexify (Fin.append b u) ∈ childRoom)
    {childCap : Fin m → ℝ} (positiveCap : ∀ j, 0 < childCap j)
    {rate : I → ℝ} (pos : ∀ i, 0 < rate i)
    (plans : CommonChildPlans V order depth D rate childRoom childCap) :
    ∃ (zone : Set (ComplexSpace n)) (base : Fin m → ℝ),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < base j) ∧
      (∀ z ∈ zone, z ∈ L.complexDomain → L.complexInput z ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      MemberProgram (high := high) law Gx V' e equations short ρ zone base rate := by
  classical
  obtain ⟨capRoot, rootsRoom, U, capRoot0, openU, inU, rootRoom, atOrder⟩ := root
  let base j := min (upper j) (min (capRoot j) (childCap j / 4))
  have base0 j : 0 < base j := lt_min (upper0 j) (lt_min (capRoot0 j) (div_pos (positiveCap j) four_pos))
  let area := memberTrialArea Gx one S.contextData.regime order openU inU ρ0
  let box := concentricRoom (Fin.append b u) one_pos
  let z₀ := Blueprint.complexify (Fin.append b u)
  let real : ComplexSpace (n + q) → Space (n + q) := fun z j => (z j).re
  let ambient := ((frameRoom ∩ ball z₀ ρ) ∩ real ⁻¹' V.chart.ordinaryDomain) ∩ (childRoom ∩ box.larger)
  have cont : Continuous real := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  have ambientOpen : IsOpen ambient :=
    ((frameOpen.inter isOpen_ball).inter (V.chart.ordinaryDomain_open.preimage cont)).inter
      (openChildren.inter box.larger_open)
  have ambientGerm : z₀ ∈ ambient := by
    refine ⟨⟨⟨frameGerm, mem_ball_self ρ0⟩, ?_⟩, inChildren, box.closure_inside (subset_closure box.contains_germ)⟩
    simpa [real, z₀, Blueprint.complexify] using V.chart.ordinary_contains
  obtain ⟨r, r0, small⟩ := Metric.isOpen_iff.mp ambientOpen _ ambientGerm
  let zone := area ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ball z₀ (r / 2))
  have areaFacts : IsOpen area ∧ Blueprint.complexify b ∈ area ∧
      ∀ z ∈ area, z ∈ L.complexDomain → L.complexInput z ∈ ball z₀ ρ := by
    let probe := Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore)
      one S.contextData.regime Gx.wideSheetRoom order
    obtain ⟨κ0, op, mem, _⟩ := probe.choose_spec.choose_spec
    obtain ⟨boxOpen, boxGerm, _⟩ := (exists_preparedMemberRoomBox Gx openU inU).choose_spec
    obtain ⟨terminalOpen, terminalGerm, fit⟩ := (exists_preparedTerminalNeighbourhood Gx ρ0).choose_spec
    have continuous : Continuous (fun z : ComplexSpace n => fun j => (z j).re) :=
      continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
    exact ⟨((boxOpen.inter (isOpen_ball.inter L.complex_open)).inter (op.preimage continuous)).inter terminalOpen,
      ⟨⟨⟨boxGerm, mem_ball_self κ0, L.complex_contains⟩, mem⟩, terminalGerm⟩, fun z hz => fit z hz.2⟩
  have zoneOpen : IsOpen zone := areaFacts.1.inter
    (L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball)
  have zoneGerm : Blueprint.complexify b ∈ zone := by
    refine ⟨areaFacts.2.1, L.complex_contains, ?_⟩
    change L.complexInput (fun j => (b j : ℂ)) ∈ ball z₀ (r / 2)
    rw [L.reality b L.real_contains, L.real_base]
    exact mem_ball_self (by positivity)
  refine ⟨zone, base, zoneOpen, zoneGerm, base0, fun z hz => areaFacts.2.2 z hz.1, ?_⟩
  intro items Wi d scheduled need cap
  let J := order + Gx.order + Gx.centre.broad + d + 6
  have mid : Gx.order + 3 < J + 3 := by unfold J; omega
  obtain ⟨reserveRoot, root0, rootJets, branchJets, branch, rootAt⟩ := atOrder J mid (by unfold J; omega)
  obtain ⟨childJets, lead, frameLead, step, padding, padding0, step0, time, select⟩ := plans d
  let allowed (a : law.Answer) := (∀ x, DemandsIn (need x) ((law.working a).member x)) ∧
    ∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j
  have schedule := Gx.preparedMemberSchedule_fromPlans (V := primary) law oldMark short one S.contextData.regime
    (show order + 3 ≤ J by unfold J; omega) mid large (show d + 1 ≤ J + 3 by unfold J; omega)
    ρ0 high V' slot powerFit less marks e equations need K atlas D supply True receipts
    (fun i _ {_} _ held => (carried i).carries held)
    (fun i => (old _).background_frame.trans (cut.background.trans V.background.symm))
    (fun i => (old _).logarithm_frame.trans (cut.logarithm.trans V.logarithm.symm))
    root0 capRoot0 openU inU rootRoom branch rootAt childJets (fun _ => childRoom) (fun _ => box)
    childCap lead frameLead step 0 padding (fun _ => ⟨openChildren, inChildren⟩) positiveCap step0 time allowed (by
      intro a ok distance _ W capped
      obtain ⟨plan, ask, side, sideFloor, pay⟩ := select W distance capped
      refine ⟨plan, ask, padding, padding0, side, sideFloor, fun _ => le_rfl, fun i => ?_⟩
      obtain ⟨angle, back, extra, fit, weight, frame, words, reply⟩ := pay i
      exact ⟨angle, back, extra, inter_subset_left.trans fit, weight, frame, words,
        memberAngle_payment e equations items Wi d a base pos ok.1 ok.2 i (positive i) (supply i) (carried i) reply⟩) scheduled
  obtain ⟨_, _, _, atModel⟩ := schedule
  let N := ∑ i, childJets i
  let limit := max rootJets (max (max branchJets (J + 2)) (order + 4))
  let frameJets B := (frame (max N B)).choose
  let frameBox := frameRoom ∩ box.larger
  have leads (B : ℕ) :
      ∃ lead : ℝ, 0 ≤ lead ∧ ∀ model : PacketRequest m (n + q) k (Fin.append b u),
        model.jetOrder ≤ B → model.taylorOrder ≤ B →
        PreparedOldMemberFrameService law (depth := depth) (order := order) model N
          upper frameBox (frameJets B) lead := by
    refine preparedOldMemberFrameSettings_at_bounded_orders law N B short upper upper0
      (frameOpen.inter box.larger_open)
      ⟨frameGerm, box.closure_inside (subset_closure box.contains_germ)⟩ box inter_subset_right ?_
    intro Q jet taylor angles
    obtain ⟨lead, low, serve⟩ := (frame (max N B)).choose_spec Q jet taylor angles
    refine ⟨lead, low, fun W same small => ?_⟩
    obtain ⟨side, paid⟩ := serve W same small
    exact ⟨side, WindowServesRoomsAt.raiseLead paid le_rfl inter_subset_left⟩
  let credit j := memberReferenceLimit reserveRoot step 0 padding (leads j).choose
  let charge (B j : ℕ) := max (frameJets j) ⌈credit j B⌉₊
  refine ⟨fun B => max limit ((Finset.range (B + 1)).sup (charge B)), fun model => ?_⟩
  let key := max model.jetOrder model.taylorOrder
  have frames := (leads key).choose_spec.2 model (le_max_left _ _) (le_max_right _ _)
  obtain ⟨jets, room, reserveLimit, exactRoom, _, _, bound, _, eq, mono, nonneg, read⟩ :=
    atModel model _ _ _ _ frames
  have paid (B : ℕ) (j : model.jetOrder ≤ B) (t : model.taylorOrder ≤ B) :
      charge B key ≤ (Finset.range (B + 1)).sup (charge B) :=
    Finset.le_sup (f := charge B) (Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le j t)))
  refine ⟨jets, reserveLimit, ?_, ?_, mono, nonneg, ?_⟩
  · intro B jet taylor
    exact bound.trans (max_le_max le_rfl ((le_max_left _ _).trans (paid B jet taylor)))
  · intro B jet taylor
    rw [eq]
    exact (Nat.le_ceil (credit key B)).trans (Nat.cast_le.mpr
      (((le_max_right _ _).trans (paid B jet taylor)).trans (le_max_right _ _)))
  intro a on covered same safe below
  have pay : allowed a := ⟨covered, below⟩
  obtain ⟨reserve, side, enough, bounded, reply⟩ := read a on pay same safe
    (fun j => (below j).trans (items.memberCap_base _ _ _ _ j))
  have hull (c : PacketRequest m n k b)
      (controls : TrialControls Gx.graph zone (law.working a).controls side jets c) :
      closure (convexHull ℝ (L.complexInput '' closure c.ordinary.larger)) ⊆ room := by
    have imageFit : L.complexInput '' closure c.ordinary.larger ⊆ closedBall z₀ (r / 2) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ball_subset_closedBall (controls.close hy).2.2
    have hullFit := (closure_minimal (convexHull_min imageFit (convex_closedBall _ _)) isClosed_closedBall).trans
      (closedBall_subset_ball (show r / 2 < r by linarith))
    have image : GraphBoxFits Gx c (law.working a).controls := controls.room
    rw [exactRoom]
    intro z hz
    have h := small (hullFit hz)
    have oldRoom : z ∈ model.ordinary.larger := by rw [← same.ordinary]; exact image.hull hz
    exact ⟨⟨⟨⟨⟨h.1.1.1, h.2.2⟩, oldRoom⟩, h.1.1.2⟩, h.1.2⟩, mem_iInter.mpr fun _ => h.2⟩
  let serve (c : PacketRequest m n k b)
      (controls : TrialControls Gx.graph zone (law.working a).controls side jets c) :=
    reply c { controls with close := fun _ h => (controls.close h).1 } (hull c controls)
  cases scheduled with
  | none => exact ⟨reserve, side, enough, bounded trivial, serve⟩
  | some schedule =>
    intro trialPower precision
    exact ⟨reserve, side, enough, bounded trivial, fun c controls clock collar ι A angular carried admitted =>
      serve c controls clock collar ι A angular carried admitted trialPower precision⟩

#print axioms commonMemberProgram

end Hilbert16.CleanRoom.Series
