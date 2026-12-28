import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FittedCentralInitialBuilder
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.PreparedFittedInitial
import Hilbert16.CleanRoom.Calculus.PreparedFittedLaterProgram
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnSelectedSlot
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledZeroReserve
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The fitted numerical construction of a prepared solved list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswers (V.restrict frameCut) old g)
  (services : PreparedListAnswerData (V.restrict frameCut) old g)
  {short : law.ShortWindows} (Gx : SheetGraph Xw L weight)
  {C' : PacketCore Gx.graph.Lift F n b} (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')

local notation "Jacobian" => limitJacobian P
local notation "pathMarks" => fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j
local notation "SolvedMembersHere" => X.withOperandRoot true

/-- The selected old answer serves the fixed working class and its
announced solved precision. -/
def PreparedCentralWorkingSelection {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (part : Set (Fin v)) (bounded : Bool)
    (items : Fin v → PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (level : ℕ) (powers : List ℕ) (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut))) (sourceFloor : ℝ) : Prop :=
    ∀ (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
      ∃ (near : Set (ComplexSpace n)) (jets : ℕ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧
          (bounded = true → model.jetOrder ≤ bound → model.taylorOrder ≤ bound → jets ≤ readOrder bound) ∧
          ∀ a₀ : law.Answer, law.On a₀ univ → Contains (law.working a₀) need univ level powers →
            (law.working a₀).controls.jetOrder ≤ bound → (law.working a₀).controls.taylorOrder ≤ bound →
            model.SameBeforeCeiling ((law.working a₀).controls.withItems model) →
            (law.working a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap (key bound model) j) →
            law.answerData.WithTrialControls a₀ scheduled fun _ =>
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls Gx.graph near (law.working a₀).controls side jets c →
              c.backstep + 13 ≤ (law.working a₀).controls.backstep →
              ∀ (_ : ∀ e ∈ part, ClosedItems ((SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) e).core (items e))
                (_ : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                  t ∈ ((SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) e).core.ordinaryDomain)
                (_ : ∀ e ∈ part, OrdinaryRoomFits ((SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) e).core (PacketRequest.empty c.ordinary)
                  { c.withItems (items e) with ordinaryDomainRequirements := [] })
                (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : law.On a₀ univ)
                (_ : (law.working a₀).controls.retainedJoins = c.retainedJoins)
                (_ : ∀ x I, kept.Asked items part x I → I.In ((law.working a₀).items x)),
              ∃ a : PreparedFittedSolvedAnswer law X V' g' kept near,
                a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧
                match scheduled with
                | none => 13 ≤ a.reserve
                | some _ => 13 ≤ a.reserve ∧ a.sourceFloor = sourceFloor

/-- The working class of a fixed joint demand has a positive angle
ceiling and pays its scheduled cutoff floor. -/
def PreparedCentralWorkingClass {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (part : Set (Fin v)) (bounded : Bool)
    (items : Fin v → PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (level : ℕ) (powers : List ℕ) (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ)
    (lower : Fin m → ℝ) (scheduled : Option (ScheduledReplyControls (V.restrict frameCut))) : Prop :=
  (∀ t j, 0 < cap t j) ∧ (∀ t j, lower j ≤ cap t j) ∧
    match scheduled with
    | none => PreparedCentralWorkingSelection law Gx X V' key g' kept part bounded items need level powers cap readOrder none 0
    | some controls => ∃ sourceFloor : ℝ, 0 < sourceFloor ∧
        PreparedCentralWorkingSelection law Gx X V' key g' kept part bounded items need level powers cap readOrder
          (some controls) sourceFloor

/-- The selected working model announces a reserve bound for the
joint answer before the old working answer is supplied. -/
def PreparedCentralWorkingSelectionWithReserve {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (part : Set (Fin v)) (bounded : Bool)
    (items : Fin v → PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (level : ℕ) (powers : List ℕ) (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ)
    (reserveBounded : Prop) (scheduled : Option (ScheduledReplyControls (V.restrict frameCut))) (sourceFloor : ℝ)
    (inner : Set (ComplexSpace n) := ∅) (outer : Set (ComplexSpace n) := univ)
    (uniform : Prop := False) : Prop :=
    ∀ bound : ℕ, ∃ zone : Set (ComplexSpace n), IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ inner ⊆ zone ∧
    ∀ model : PacketRequest m (n + q) k (Fin.append b u),
      ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (reserveLimit : ℝ → ℝ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧ near ⊆ outer ∧
          (reserveBounded → model.jetOrder ≤ bound → model.taylorOrder ≤ bound →
            zone ∩ (L.complexDomain ∩ L.complexInput ⁻¹' model.ordinary.larger) ⊆ near) ∧
          (bounded = true → model.jetOrder ≤ bound → model.taylorOrder ≤ bound → jets ≤ readOrder bound) ∧
          (uniform → model.jetOrder ≤ bound → model.taylorOrder ≤ bound →
            reserveLimit bound ≤ (v : ℝ) * readOrder bound) ∧
          Monotone reserveLimit ∧ (∀ r, 0 ≤ reserveLimit r) ∧
          ∀ a₀ : services.Answer, services.On a₀ univ → Contains (services.working a₀) need univ level powers →
            (services.working a₀).controls.jetOrder ≤ bound → (services.working a₀).controls.taylorOrder ≤ bound →
            model.SameBeforeCeiling ((services.working a₀).controls.withItems model) →
            (services.working a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (services.working a₀).controls.maximumJoinEpsilon j ≤ cap (key bound model) j) →
            services.WithTrialControls a₀ scheduled fun _ =>
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls Gx.graph near (services.working a₀).controls side jets c →
              c.backstep + 13 ≤ (services.working a₀).controls.backstep →
              ∀ (_ : ∀ e ∈ part, ClosedItems ((SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) e).core (items e))
                (_ : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                  t ∈ ((SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) e).core.ordinaryDomain)
                (_ : ∀ e ∈ part, OrdinaryRoomFits ((SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) e).core (PacketRequest.empty c.ordinary)
                  { c.withItems (items e) with ordinaryDomainRequirements := [] })
                (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : services.On a₀ univ)
                (_ : (services.working a₀).controls.retainedJoins = c.retainedJoins)
                (_ : ∀ x I, kept.Asked items part x I → I.In ((services.working a₀).items x)),
              ∃ a : ScheduledFittedAnswer services X V' g' kept near,
                a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧
                (reserveBounded → a.reserve ≤ reserveLimit (services.reserve a₀)) ∧
                match scheduled with
                | none => 13 ≤ a.reserve
                | some _ => 13 ≤ a.reserve ∧ a.sourceFloor = sourceFloor

/-- The working class of a fixed joint demand has a positive angle
ceiling and pays its scheduled cutoff floor. -/
def PreparedCentralWorkingClassWithReserve {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (part : Set (Fin v)) (bounded : Bool)
    (items : Fin v → PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (level : ℕ) (powers : List ℕ) (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ)
    (lower : Fin m → ℝ) (reserveBounded : Prop) (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)))
    (inner : Set (ComplexSpace n) := ∅) (outer : Set (ComplexSpace n) := univ)
    (uniform : Prop := False) : Prop :=
  (∀ t j, 0 < cap t j) ∧ (∀ t j, lower j ≤ cap t j) ∧
    match scheduled with
    | none => PreparedCentralWorkingSelectionWithReserve services Gx X V' key g' kept part bounded items need level powers cap readOrder reserveBounded none 0 inner outer uniform
    | some controls => ∃ sourceFloor : ℝ, 0 < sourceFloor ∧
        PreparedCentralWorkingSelectionWithReserve services Gx X V' key g' kept part bounded items need level powers cap readOrder
          reserveBounded (some controls) sourceFloor inner outer uniform


/-- Project the same working selection to the interface for readers
that only use the geometric margin and source floor. -/
theorem PreparedCentralWorkingClassWithReserve.toWorkingClass {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T} {growth : Fin v → PacketRequest m n k b → ℝ}
    {kept : KeptItems m v} {part : Set (Fin v)} {bounded : Bool}
    {items : Fin v → PacketRequest m n k b} {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    {level : ℕ} {powers : List ℕ} {cap : T → Fin m → ℝ} {readOrder : ℕ → ℕ}
    {lower : Fin m → ℝ} {reserveBounded : Prop} {scheduled : Option (ScheduledReplyControls (V.restrict frameCut))}
    (working : PreparedCentralWorkingClassWithReserve law.answerData Gx X V' key growth kept part bounded items need level powers
      cap readOrder lower reserveBounded scheduled) :
    PreparedCentralWorkingClass law Gx X V' key growth kept part bounded items need level powers cap readOrder lower
      scheduled := by
  have forget (schedule : Option (ScheduledReplyControls (V.restrict frameCut))) (sourceFloor : ℝ)
      (select : PreparedCentralWorkingSelectionWithReserve law.answerData Gx X V' key growth kept part bounded items need level powers
        cap readOrder reserveBounded schedule sourceFloor) :
      PreparedCentralWorkingSelection law Gx X V' key growth kept part bounded items need level powers
        cap readOrder schedule sourceFloor := by
    intro bound model
    obtain ⟨_, _, _, _, atModel⟩ := select bound
    obtain ⟨near, jets, _, opened, germ, _, _, orders, _, _, _, atAnswer⟩ := atModel model
    refine ⟨near, jets, opened, germ, orders, fun a on contains jet taylor cls safe capped => ?_⟩
    apply law.answerData.withTrialControls_of_paid a schedule
    intro paid
    obtain ⟨side, serve⟩ := (atAnswer a on contains jet taylor cls safe capped).read paid
    refine ⟨side, fun c follows clock closed ordinary fits roomIn onU joins asked => ?_⟩
    obtain ⟨next, oldEq, workingEq, partEq, _, facts⟩ :=
      serve c follows clock closed ordinary fits roomIn onU joins asked
    exact ⟨next, oldEq, workingEq, partEq, facts⟩
  obtain ⟨positive, capLower, chooseClass⟩ := working
  refine ⟨positive, capLower, ?_⟩
  cases scheduled with
  | none => exact forget none 0 chooseClass
  | some controls =>
    obtain ⟨floor, floor0, select⟩ := chooseClass
    exact ⟨floor, floor0, forget (some controls) floor select⟩

/-- A finite demand fixes the member items and announces the solved
precision before the old working answer is selected. -/
def PreparedCentralWorkingConstructionBy {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (g' : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (part : Set (Fin v)) (bounded : Bool := false)
    (lower : (Fin v → PacketRequest m n k b) → Fin m → ℝ := fun _ _ => 0)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b,
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
        (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ),
      (∀ x, kept.Holds items part x (need x)) ∧
      PreparedCentralWorkingClass law Gx X V' key g' kept part bounded items need level powers cap readOrder
        (lower items) scheduled

/-- The solved selector asks for the fixed geometric time margin.
The prepared answer chooses its own admission reserve after the old
answer is selected. -/
theorem PreparedCentralWorkingConstructionBy.atWorkingClass {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v} {part : Set (Fin v)} {bounded : Bool}
    {lower : (Fin v → PacketRequest m n k b) → Fin m → ℝ}
    (build : PreparedCentralWorkingConstructionBy law Gx X V' key growth kept part bounded lower) :
    NativeFittedCentralWorkingConstructionAt law X V' growth kept (fun _ => 13) part := by
  intro items
  obtain ⟨need, level, powers, cap, _, holds, positive, _, prepare⟩ := build items
  refine ⟨need, level, powers, holds, fun B model => ?_⟩
  obtain ⟨near, jets, opened, germ, _, atAnswer⟩ := prepare B model
  refine ⟨near, jets, cap (key B model), 13, opened, germ, positive (key B model), le_rfl, ?_⟩
  intro a on contains jet taylor cls length capped
  obtain ⟨side, read⟩ := atAnswer a on contains jet taylor cls length capped
  refine ⟨side, fun c follows clock closed ordinary fits roomIn onU joins asked => ?_⟩
  obtain ⟨a', oldEq, working, partEq, _⟩ := read c follows clock closed ordinary fits roomIn onU joins asked
  exact ⟨a', oldEq, working, partEq, rfl⟩

/-- The same fitted construction supplies the initial selected answer. -/
theorem PreparedCentralWorkingConstructionBy.initial {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v} {bounded : Bool}
    {lower : (Fin v → PacketRequest m n k b) → Fin m → ℝ}
    (build : PreparedCentralWorkingConstructionBy law Gx X V' key growth kept univ bounded lower) :
    NativeFittedCentralInitialConstructionAt law X V' growth kept (fun _ => 13) := by
  intro items
  obtain ⟨need, level, powers, cap, _, holds, positive, _, prepare⟩ := build items
  refine ⟨need, level, powers, holds, fun B model => ?_⟩
  obtain ⟨near, jets, opened, germ, _, atAnswer⟩ := prepare B model
  refine ⟨near, jets, cap (key B model), 13, opened, germ, positive (key B model), by norm_num, ?_⟩
  intro a on contains jet taylor cls length capped
  obtain ⟨side, read⟩ := atAnswer a on contains jet taylor cls length capped
  refine ⟨side, fun c follows clock closed ordinary fits roomIn onU joins asked => ?_⟩
  obtain ⟨a', oldEq, working, partEq, _⟩ := read c follows clock.le closed ordinary fits roomIn onU joins asked
  exact ⟨a', oldEq, working, partEq, rfl⟩

/-- Combine the fitted member replies of the requested part on the
same selected old answer and its pulled sweeps.
Source: `04-calculus.tex:101–127,223–241,927–1105`. -/
theorem preparedCentralBuilder_atSettings {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (short : services.ShortWindows)
    (ρ : ℝ)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    {bounded : Bool} (reserveBounded : Prop) (memberFloor : Fin v → PacketRequest m n k b → Fin m → ℝ)
    (usePrimary : Prop) (M : ∀ e, MemberSetting SolvedMembersHere e)
    {η : ℝ} (η0 : 0 < η) (regular : ∀ e, RegularBelow S (limitJacobian P) (M e).c₀ η)
    (inner outer : Set (ComplexSpace n))
    (sweepRooms : ∀ bound, ∃ U, IsOpen U ∧ Blueprint.complexify b ∈ U ∧ inner ⊆ U ∧
      SlotSweeps Gx V' U bound) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      (SymbolKeepsEntry (contextSymbols S) → kept.PreservesEntry k b) ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        ∀ (floor : (Fin v → PacketRequest m n k b) → Fin m → ℝ),
          (∀ items e, e ∈ part → ∀ j, floor items j ≤ memberFloor e (items e) j) →
          ∀ items : Fin v → PacketRequest m n k b,
            ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
              (∀ x, kept.Holds items part x (need x)) ∧
              ∀ scheduled : Option (ScheduledReplyControls (V.restrict frameCut)),
                (∀ e Wi d, PreparedMemberClass services (short := short) Gx X V' key ρ equations ctx
                  reserveBounded bounded memberFloor scheduled usePrimary inner outer e (M e) Wi d) →
                ∃ (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ),
                  PreparedCentralWorkingClassWithReserve services Gx X V' key g' kept part bounded items need level powers
                    cap readOrder (floor items) reserveBounded scheduled inner outer usePrimary := by
  classical
  have erased (φ sign j) : Gx.graph.erase (V'.mark φ sign j) = V.mark φ sign j := by
    rw [markNames]
    change Gx.old φ sign j = V.mark φ sign j
    rw [oldMark]
  have domain : V'.chart.realDomain ⊆ Gx.wideChartCore.realDomain :=
    fun _ h => Gx.wideSheetRoom.wide (slot.room h)
  let g' (e : Fin v) := (M e).solvedPrice equations ctx g
  let K (e : Fin v) := (M e).entryKept equations ctx
  let kept := KeptItems.ofMembers K
  refine ⟨g', kept, fun e _ _ same => (M e).solvedPrice_sameShape equations ctx g same,
    KeptItems.preservesEntry_of_members M equations ctx, fun part nonempty floor floorLe items => ?_⟩
  choose need level powers depth holds covers plan using fun e => (M e).memberFittedPlanOfReplies (law := services) (short := short) (V' := V') (g' := g') equations ctx ρ
    (fun c => c.safeIntervalLength / 3) gShape (fun _ => rfl) recordedGraph_rules erased markNames background domain
    firstMarks atlasE Dc ctxCore η0 (regular e) ρ0 limitMargin items
  let members := (List.finRange v).filter (fun e => decide (e ∈ part))
  have inMembers (e : Fin v) : e ∈ members ↔ e ∈ part := by
    simp [members]
  let active := Finset.univ.filter (fun e => e ∈ part)
  have inActive (e : Fin v) : e ∈ active ↔ e ∈ part := by simp [active]
  have activeNonempty : active.Nonempty := by
    obtain ⟨e, he⟩ := nonempty
    exact ⟨e, (inActive e).mpr he⟩
  let base : OrdinaryRoom (n + q) (Fin.append b u) := concentricRoom (Fin.append b u) one_pos
  let jointNeed : Fin v → PacketRequest m (n + q) k (Fin.append b u) := fun x =>
    members.foldr (fun e acc => joinDemands (need e x) acc) (PacketRequest.empty base)
  let jointLevel := members.foldr (fun e acc => max (level e) acc) 0
  let jointPowers := members.flatMap powers
  refine ⟨jointNeed, jointLevel, jointPowers,
    fun x => holds_foldr_join K items part x (fun e => need e x) (fun e => (M e).entryHolds equations ctx (holds e x)) base members (fun e he => (inMembers e).mp he),
    ?_⟩
  intro scheduled prepares
  choose bandFloor bandPositive pay using fun e => plan e scheduled
  let commonBandFloor := active.inf' activeNonempty bandFloor
  have commonBandPositive (positive : 0 < (scheduled.map ScheduledReplyControls.sourcePrecision).getD 0) :
      0 < commonBandFloor := (Finset.lt_inf'_iff activeNonempty).mpr fun e _ => bandPositive e positive
  let sourceFloor := match scheduled with
    | none => 0
    | some _ => min (commonBandFloor / 2) 1
  choose cap readOrder cap0 capLower atClass using fun e => prepares e (items e) (depth e)
  let classCap (t : T) (j : Fin m) := active.inf' activeNonempty (fun e => cap e t j)
  let sweepOrder (B : ℕ) := max B 2
  let jointReadOrder (B : ℕ) := max (m + 3) (max (sweepOrder B) (Finset.univ.sup fun e => max (readOrder e B) (m + 6)))
  refine ⟨classCap, jointReadOrder,
    fun t j => (Finset.lt_inf'_iff activeNonempty).mpr fun e _ => cap0 e t j,
    fun t j => (Finset.le_inf'_iff activeNonempty (fun e => cap e t j)).mpr fun e he =>
      (floorLe items e ((inActive e).mp he) j).trans (capLower e t j), ?_⟩
  suffices build : PreparedCentralWorkingSelectionWithReserve services Gx X V' key g' kept part bounded items jointNeed jointLevel
      jointPowers classCap jointReadOrder reserveBounded scheduled sourceFloor inner outer usePrimary by
    cases scheduled with
    | none => exact build
    | some controls =>
      exact ⟨sourceFloor, lt_min (div_pos (commonBandPositive controls.sourcePrecision_positive) two_pos) one_pos, build⟩
  intro bound
  choose memberZone zoneOpen zoneGerm zoneLow atModel using fun e => atClass e bound
  obtain ⟨sweepZone, openSweep, centreSweep, sweepLow, sweepAt⟩ := sweepRooms bound
  let zone := sweepZone ∩ ⋂ e : part, memberZone e.val
  refine ⟨zone, openSweep.inter (isOpen_iInter_of_finite fun e : part => zoneOpen e.val),
    ⟨centreSweep, mem_iInter.mpr fun e : part => zoneGerm e.val⟩,
    subset_inter sweepLow (subset_iInter fun e : part => zoneLow e.val), fun model => ?_⟩
  choose jets near memberReserveLimit opened germ roomHigh roomFit jetsBound graphNear reserveBound reserveMono reserveLimit0 prepare
    using fun e => atModel e model
  have modelGerm : Blueprint.complexify (Fin.append b u) ∈ model.ordinary.larger :=
    model.ordinary.closure_inside (subset_closure model.ordinary.contains_germ)
  obtain ⟨sweepRoom, sweepOpen, sweepGerm, sweepFit, sweepsAt⟩ :=
    sweepAt model.ordinary.larger_open model.ordinary.larger_convex modelGerm
  let sweepJets := sweepOrder bound
  let _ : Fintype part := Fintype.ofFinite part
  let reserveLimit (r : ℝ) := ∑ e : part, memberReserveLimit e.val r
  have jointReserveMono : Monotone reserveLimit :=
    fun _ _ le => Finset.sum_le_sum fun e _ => reserveMono e.val le
  have jointReserve0 (r : ℝ) : 0 ≤ reserveLimit r :=
    Finset.sum_nonneg fun e _ => reserveLimit0 e.val r
  let classNear := sweepRoom ∩ ⋂ e : part, near e.val
  let classJets := max (m + 3) (max sweepJets (Finset.univ.sup fun e => max (jets e) (m + 6)))
  have capLe (e : Fin v) (he : e ∈ part) (j : Fin m) : classCap (key bound model) j ≤ cap e (key bound model) j := Finset.inf'_le _ ((inActive e).mpr he)
  have jetsLe (e : Fin v) : max (jets e) (m + 6) ≤ classJets := by
    have bound : max (jets e) (m + 6) ≤ Finset.univ.sup (fun i => max (jets i) (m + 6)) :=
      Finset.le_sup (f := fun i => max (jets i) (m + 6)) (Finset.mem_univ e)
    exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))
  have sweepJetsLe : sweepJets ≤ classJets := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨classNear, classJets, reserveLimit, sweepOpen.inter (isOpen_iInter_of_finite fun e : part => opened e.val),
    ⟨sweepGerm, mem_iInter.mpr fun e : part => germ e.val⟩, ?_, ?_, ?_, ?_, jointReserveMono, jointReserve0, ?_⟩
  · obtain ⟨e, he⟩ := nonempty
    exact fun _ h => roomHigh e (mem_iInter.mp h.2 ⟨e, he⟩)
  · intro paid jet taylor z hz
    exact ⟨sweepFit ⟨hz.1.1, hz.2⟩, mem_iInter.mpr fun e : part =>
      roomFit e.val paid jet taylor (mem_iInter.mp hz.1.2 e)⟩
  · intro isBounded jet taylor
    refine max_le_max le_rfl (max_le_max le_rfl ?_)
    exact Finset.sup_le fun e he =>
      (max_le_max (jetsBound e isBounded jet taylor) le_rfl).trans (Finset.le_sup (f := fun i => max (readOrder i bound) (m + 6)) he)
  · intro direct jet taylor
    have le (e : part) : memberReserveLimit e.val bound ≤ (jointReadOrder bound : ℝ) := by
      refine (reserveBound e.val direct jet taylor).trans (Nat.cast_le.mpr ?_)
      exact (le_max_left _ _).trans ((Finset.le_sup (f := fun i => max (readOrder i bound) (m + 6))
        (Finset.mem_univ e.val)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have num : Fintype.card part ≤ v := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun i : part => i.val) Subtype.val_injective
    calc
      _ ≤ ∑ _ : part, (jointReadOrder bound : ℝ) := Finset.sum_le_sum fun e _ => le e
      _ = (Fintype.card part : ℝ) * jointReadOrder bound := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) (by positivity)
  intro a₀ on₀ contains orderJ orderT fitsClass oldSafe capped
  apply services.withTrialControls_of_paid a₀ scheduled
  intro paid
  let W := (services.working a₀).controls
  have sweepOrder : (services.good a₀).sweeps.order ≤ bound := (short.orders a₀).1.trans orderJ
  have wide : model.ordinary.larger ⊆ (services.good a₀).sweeps.near :=
    fun z h => short.fits a₀ (subset_closure (fitsClass.ordinary.symm ▸ h))
  obtain ⟨sweeps, sweepNearEq, sweepJetsEq, value, owner, offset, period⟩ :=
    sweepsAt (services.good a₀) wide sweepOrder
  have memberContains (e : Fin v) (he : e ∈ part) : Contains (services.working a₀) (need e) univ (level e) (powers e) := by
    have le : level e ≤ jointLevel := le_foldr_max level members e ((inMembers e).mpr he)
    exact ⟨fun x _ => (demandsIn_foldr_join (fun e => need e x) _ members e ((inMembers e).mpr he)).trans
        (contains.demands x (mem_univ x)),
      (Nat.cast_le.mpr le).trans contains.side, le.trans contains.jet, le.trans contains.taylor,
      fun p hp => contains.buffers p (List.mem_flatMap.mpr ⟨e, (inMembers e).mpr he, hp⟩)⟩
  choose reserve sideTrial reserveEnough reservePaid trial using fun e : part =>
    (prepare e.val a₀ on₀ fitsClass sweepOrder oldSafe
      (fun j => (capped j).trans (capLe e.val e.property j))
      (fun _ x => by
        have h := (covers e.val x).trans ((memberContains e.val e.property).demands x (mem_univ x))
        exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩)).read paid
  have reserve0 (e : part) : 0 ≤ reserve e := by linarith [reserveEnough e]
  let classReserve := ∑ e, reserve e
  have classReserveLe (h : reserveBounded) : classReserve ≤ reserveLimit (services.reserve a₀) :=
    Finset.sum_le_sum fun e _ => reservePaid e h
  have reserveLe (e : part) : reserve e ≤ classReserve :=
    Finset.single_le_sum (f := reserve) (fun d _ => reserve0 d) (Finset.mem_univ e)
  have classReserveEnough : 13 ≤ classReserve := by
    obtain ⟨e, he⟩ := nonempty
    exact (reserveEnough ⟨e, he⟩).trans (reserveLe ⟨e, he⟩)
  have classReserve0 : 0 ≤ classReserve := by linarith
  let admissible (e : Fin v) (Wi : PacketRequest m n k b) (d B : ℕ) (a : services.Answer) (c : PacketRequest m n k b) : Prop :=
    Wi = items e ∧ d = depth e ∧ B = bound ∧ a = a₀ ∧
      c.backstep + 13 ≤ W.backstep ∧ c.collarWindowConstant ≤ W.collarWindowConstant
  have payAt (e : part) := pay e.val (fun _ _ _ _ => near e.val) (fun _ _ _ _ => jets e.val) (admissible e.val)
    (fun _ _ _ _ {_ _} A => SheetPreparedAdmission A (reserve e))
    (fun Wi d B a _ _ _ => ⟨sideTrial e, by
      intro c fit settled ι A angular carried admitted
      obtain ⟨rfl, rfl, rfl, rfl, clock, collar⟩ := settled
      exact trial e c fit clock collar ι A angular carried admitted⟩)
    (fun _ _ _ _ => graphNear e.val)
  choose side reply using fun e : part => payAt e bound a₀ on₀ (memberContains e.val e.property) orderJ orderT
  let commonSide : ℝ := ∑ e, |side e|
  have sideLe (e : part) : side e ≤ commonSide := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |side e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  refine ⟨commonSide, fun c follows clock closed ordinary fits roomIn onU joins asked => ⟨
    { old := a₀
      on := onU
      working := ⟨c, items⟩
      part := part
      closed := closed
      ordinary := ordinary
      fits := fits
      roomIn := roomIn
      side := commonSide
      jets := classJets
      follows := follows
      joins := joins
      asked := asked
      reserve := classReserve
      nonnegative := classReserve0
      sweeps := sweeps
      sweepRoom := by rw [sweepNearEq]; exact inter_subset_left
      sweepOrder := by rw [sweepJetsEq]; exact sweepJetsLe
      sourceFloor := sourceFloor
      reply := ?_ }, rfl, rfl, rfl, classReserveLe, ?_⟩⟩
  swap
  · cases scheduled
    · exact classReserveEnough
    · exact ⟨classReserveEnough, rfl⟩
  dsimp only
  intro w index sub ι A angular carries admitted seed lifts δ hδ
  have columnNear : closure c.ordinary.larger ⊆ sweeps.near := by
    rw [sweepNearEq]
    exact follows.close.trans inter_subset_left
  have columnOrder : sweeps.order ≤ classJets := by rw [sweepJetsEq]; exact sweepJetsLe
  obtain ⟨H, common, cofinal⟩ := cofinal_graph_columns_of_sweeps (services.good a₀) W.safeIntervalLength W.safeIntervalLength_positive sweeps value offset period A carries columnNear
    (columnOrder.trans follows.jets_le) (columnOrder.trans follows.taylor_le) follows.safe
  have order : m + 3 ≤ c.taylorOrder := (le_max_left _ _).trans follows.taylor_le
  have memberReply (p : Fin (w + 1)) :=
    let e := index p
    let h : e ∈ part := sub (mem_range_self p)
    let ep : part := ⟨e, h⟩
    let adjusted : FollowsControls Gx.graph (near e) W (side ep) (max (jets e) (m + 6)) c :=
      { follows with
        side_le := (sideLe ep).trans follows.side_le
        jets_le := (jetsLe e).trans follows.jets_le
        taylor_le := (jetsLe e).trans follows.taylor_le
        close := fun _ h => mem_iInter.mp (follows.close h).2 ep }
    reply ep c adjusted ⟨rfl, rfl, rfl, rfl, clock, follows.collar.le⟩
      (solvedLists SolvedMembersHere kept) index p rfl (fun p => closed (index p) (sub (mem_range_self p)))
      (fun p => ordinary (index p) (sub (mem_range_self p))) (fun p => fits (index p) (sub (mem_range_self p)))
      (fun p => solvedLists_background_fits SolvedMembersHere kept _ c _ (fits (index p) (sub (mem_range_self p)))) ι A angular carries
      (admitted.smaller (reserve0 ep) (reserveLe ep)) seed lifts (fun h => h.elim) δ hδ
  let request : ListRequest m n k (w + 1) b := ⟨c, fun p => items (index p)⟩
  let atoms := fun p => (SolvedMembersHere).atom (solvedLists SolvedMembersHere kept) (index p)
  let cutsAt := fun p => (closed (index p) (sub (mem_range_self p))).cuts c
  let pulledGood := fun (_ : Bool → Fin m → Gx.graph.Lift) o =>
    {y | realOrdinaryGraphInput y (Gx.wide.value y) ∈ (services.good a₀).sets δ o}
  have jointReply : ∃ J : OwnEstimates request A atoms, (∀ p, sourceFloor ≤ (J.bounds p).sourcePrecision) ∧
      ListReplyWithinAt request A atoms cutsAt seed (fun p => g' (index p)) pulledGood (c.safeIntervalLength / 3) J := by
    cases scheduled with
    | none =>
      obtain ⟨J, read⟩ := listReplyWithin_of_memberReplies (W := request) A atoms cutsAt seed _ pulledGood
        angular order common cofinal memberReply
      exact ⟨J, fun p => (J.bounds p).sourcePrecision_positive.le, read⟩
    | some controls =>
      obtain ⟨J, floor, read⟩ := listReplyWithin_of_memberReplies_withPrecisions (W := request) A atoms cutsAt seed _ pulledGood
        angular order (commonBandPositive controls.sourcePrecision_positive) common cofinal fun p => by
          obtain ⟨E, H, K, band, collar, M, N, rule, floorLe, positive, bounds⟩ := memberReply p
          have commonLe : commonBandFloor ≤ bandFloor (index p) :=
            Finset.inf'_le bandFloor ((inActive (index p)).mpr (sub (mem_range_self p)))
          exact ⟨E, H, K, band, collar, M, N, rule, commonLe.trans floorLe, positive, bounds⟩
      exact ⟨J, fun p => (floor p).1.ge, read⟩
  obtain ⟨J, floorPaid, read, cutoff, cuts, back, grows, far, numerical, ready, columns⟩ := jointReply
  have goodAt (o : Option (Fin m)) :
      (⟨(services.good a₀).index, (services.good a₀).finite, sweeps⟩ : GoodSweeps V'.chart).sets δ o =
        {y | realOrdinaryGraphInput y (Gx.wide.value y) ∈ (services.good a₀).sets δ o} := by
    ext y
    cases o <;> simp only [GoodSweeps.sets, CurveSweeps.SafeFor, mem_setOf_eq, value, owner, offset, period]
  exact ⟨J, floorPaid, read, cutoff, cuts, back, grows, far, numerical, ready, fun e i u past target win =>
    columns e i u past target (win.mono fun o => (goodAt o).subset)⟩

theorem exists_preparedCentralWorkingBuilder_ofReplies_by_class_above_withReserveBound {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (short : services.ShortWindows)
    (ρ : ℝ)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    {bounded : Bool} (reserveBounded : Prop) (memberFloor : Fin v → PacketRequest m n k b → Fin m → ℝ)
    (usePrimary : Prop := False) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      (SymbolKeepsEntry (contextSymbols S) → kept.PreservesEntry k b) ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        ∀ (floor : (Fin v → PacketRequest m n k b) → Fin m → ℝ),
          (∀ items e, e ∈ part → ∀ j, floor items j ≤ memberFloor e (items e) j) →
          ∀ items : Fin v → PacketRequest m n k b,
            ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
              (∀ x, kept.Holds items part x (need x)) ∧
              ∀ scheduled : Option (ScheduledReplyControls (V.restrict frameCut)),
                PreparedCentralPreparationsWithRepliesAndReserveBy services (short := short) Gx X V' key ρ equations ctx
                  reserveBounded bounded memberFloor scheduled usePrimary →
                ∃ (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ),
                  PreparedCentralWorkingClassWithReserve services Gx X V' key g' kept part bounded items need level powers
                    cap readOrder (floor items) reserveBounded scheduled (uniform := usePrimary) := by
  obtain ⟨M, η, η0, regular⟩ := exists_solved_settings frameCut SolvedMembersHere
  obtain ⟨growth, kept, shape, entries, build⟩ :=
    preparedCentralBuilder_atSettings services Gx X V' key short ρ gShape equations ctx atlasE Dc ctxCore
      oldMark markNames background slot firstMarks ρ0 limitMargin reserveBounded memberFloor usePrimary M η0 regular
      ∅ univ (bounded := bounded) (fun B => by
        obtain ⟨U, opened, centre, sweep⟩ := solvedGoodSweeps_of_wideSlot_onPreimage Gx one V' slot B
        exact ⟨U, opened, centre, empty_subset _, sweep⟩)
  refine ⟨growth, kept, shape, entries, fun part nonempty floor benefit items => ?_⟩
  obtain ⟨need, level, powers, holds, prepare⟩ := build part nonempty floor benefit items
  exact ⟨need, level, powers, holds, fun schedule prepares =>
    prepare schedule (fun e => prepares e (M e))⟩

#print axioms preparedCentralBuilder_atSettings

/-- The fixed joint demand supplies its class at the chosen scheduled controls. -/
theorem exists_preparedCentralWorkingBuilder_ofReplies_by_class_above {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (short : law.ShortWindows)
    (ρ : ℝ)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    {bounded : Bool} (memberFloor : Fin v → PacketRequest m n k b → Fin m → ℝ) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        ∀ (floor : (Fin v → PacketRequest m n k b) → Fin m → ℝ),
          (∀ items e, e ∈ part → ∀ j, floor items j ≤ memberFloor e (items e) j) →
          ∀ items : Fin v → PacketRequest m n k b,
            ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
              (∀ x, kept.Holds items part x (need x)) ∧
              ∀ scheduled : Option (ScheduledReplyControls (V.restrict frameCut)),
                PreparedCentralPreparationsWithRepliesBy law.answerData (short := short.answerData) Gx X V' key ρ equations ctx
                  bounded memberFloor scheduled →
                ∃ (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ),
                  PreparedCentralWorkingClass law Gx X V' key g' kept part bounded items need level powers
                    cap readOrder (floor items) scheduled := by
  obtain ⟨growth, kept, shape, _, demand⟩ :=
    exists_preparedCentralWorkingBuilder_ofReplies_by_class_above_withReserveBound law.answerData Gx X V' key short.answerData ρ gShape
      equations ctx atlasE Dc ctxCore oldMark markNames background slot one firstMarks ρ0 limitMargin
      (bounded := bounded) False memberFloor
  refine ⟨growth, kept, shape, fun part nonempty floor floorLe items => ?_⟩
  obtain ⟨need, level, powers, holds, atControls⟩ := demand part nonempty floor floorLe items
  refine ⟨need, level, powers, holds, fun scheduled prepares => ?_⟩
  obtain ⟨cap, order, working⟩ := atControls scheduled (prepares.withoutReserveBound law.answerData Gx X V')
  exact ⟨cap, order, working.toWorkingClass law Gx X V'⟩

/-- Combine the selected old trial estimates of all requested members. -/
theorem exists_preparedCentralWorkingBuilder_by_class_above {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (short : law.ShortWindows)
    (ρ : ℝ) (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    {bounded : Bool} (memberFloor : Fin v → PacketRequest m n k b → Fin m → ℝ)
    (prepares : PreparedCentralPreparationsBy law.answerData (short := short.answerData) Gx X V' key ρ equations ctx bounded memberFloor) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        ∀ (floor : (Fin v → PacketRequest m n k b) → Fin m → ℝ),
          (∀ items e, e ∈ part → ∀ j, floor items j ≤ memberFloor e (items e) j) →
          PreparedCentralWorkingConstructionBy law Gx X V' key g' kept part bounded floor := by
  obtain ⟨growth, kept, shape, demand⟩ :=
    exists_preparedCentralWorkingBuilder_ofReplies_by_class_above law Gx X V' key short ρ gShape equations ctx
      atlasE Dc ctxCore oldMark markNames background slot one firstMarks ρ0 limitMargin (bounded := bounded) memberFloor
  have replies := PreparedCentralPreparationsBy.withReplies law.answerData Gx X V' anchors markNames prepares
  refine ⟨growth, kept, shape, fun part nonempty floor floorLe items => ?_⟩
  obtain ⟨need, level, powers, holds, atControls⟩ := demand part nonempty floor floorLe items
  obtain ⟨cap, order, working⟩ := atControls none replies
  exact ⟨need, level, powers, cap, order, holds, working⟩

/-- The selected old trial estimates without a prescribed lower bound
for the cap. -/
theorem exists_preparedCentralWorkingBuilder_by_class {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T) (short : law.ShortWindows)
    (ρ : ℝ) (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlasE : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    (oldMark : Gx.old = V.mark) (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (one : Xw.square.OneRoomReads)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    {bounded : Bool}
    (prepares : PreparedCentralPreparationsBy law.answerData (short := short.answerData) Gx X V' key ρ equations ctx bounded) :
    ∃ (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q') ∧
      ∀ (part : Set (Fin v)), part.Nonempty →
        PreparedCentralWorkingConstructionBy law Gx X V' key g' kept part bounded := by
  obtain ⟨growth, kept, shape, assemble⟩ :=
    exists_preparedCentralWorkingBuilder_by_class_above law Gx X V' key short ρ anchors gShape equations ctx
      atlasE Dc ctxCore oldMark markNames background slot one firstMarks ρ0 limitMargin (fun _ _ _ => 0) prepares
  exact ⟨growth, kept, shape, fun part nonempty => assemble part nonempty (fun _ _ => 0) (fun _ _ _ _ => le_rfl)⟩

#print axioms PreparedCentralWorkingConstructionBy.atWorkingClass
#print axioms PreparedCentralWorkingConstructionBy.initial
#print axioms PreparedCentralWorkingClassWithReserve.toWorkingClass
#print axioms exists_preparedCentralWorkingBuilder_ofReplies_by_class_above_withReserveBound
#print axioms exists_preparedCentralWorkingBuilder_ofReplies_by_class_above
#print axioms exists_preparedCentralWorkingBuilder_by_class_above
#print axioms exists_preparedCentralWorkingBuilder_by_class

end Hilbert16.CleanRoom.Series
