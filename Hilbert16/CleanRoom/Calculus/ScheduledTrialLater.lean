import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.NativePreparedSolvedAnswerAssembly
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedFittedLaterProgram
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFullLater
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledTrialImage
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInitial
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The fitted continuation on the selected trial answer

Collect all old items for a later request before fixing the source
floor. Each old reply uses its own working order and its own ordinary
neighbourhood. On each fixed inventory there are only finitely
many possible orders, so a single minimum of their ceilings suffices.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:34–77,223–241,795–869,943–996,1011–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}

local notation "OldRequest" => PacketRequest m (n + q) k (Fin.append b u)
local notation "Answer" => ScheduledFittedSelection D X V' growth kept
local notation "data" => scheduledSolvedAnswerData D X V' growth kept
local notation "atoms" => SolvedMembers.atom (X.withOperandRoot true) (solvedLists (X.withOperandRoot true) kept)

/-- The selected old answer covers the class ceiling and the caller's
ordinary box whenever its new listed items fit. -/
def TrialRoomPaid (a : Answer) (part : Set (Fin v)) (R : ListRequest m n k v b)
    (cap : ℕ → Fin m → ℝ) (zone : Set (ComplexSpace n)) (x : D.Answer) : Prop :=
  let O := (D.working x).controls
  (∀ j, O.maximumJoinEpsilon j ≤ cap (max O.jetOrder O.taylorOrder) j) ∧
  ((∀ e ∈ part, OrdinaryRoomFits (atoms e).core
    ((a.2.working.member e).withRoom R.controls.ordinary) (R.member e)) →
    closure R.controls.ordinary.larger ⊆ zone)

set_option maxHeartbeats 5600000 in
theorem settleScheduledTrial
    (a : Answer) (part : Set (Fin v)) (nonempty : part.Nonempty) (on : part ⊆ a.2.part)
    (R : ListRequest m n k v b)
    (later : ∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (R.member e))
    (items : Fin v → PacketRequest m n k b)
    (agree : ∀ e ∈ part, items e = closeChildren (atoms e).core (R.items e))
    (need : Fin v → OldRequest) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds items part x (need x))
    (cap : ℕ → Fin m → ℝ) (readOrder : ℕ → ℕ)
    (r : ℝ) (positive : 0 < r) (floor : ℝ) (floor0 : 0 < floor)
    (ok : Answer → Prop) (inner outer : Set (ComplexSpace n))
    (verify : ∀ y : Answer, closure y.2.working.controls.ordinary.larger ⊆ outer →
      y.2.working.items = items → (∃ i, ∀ j, (D.working y.2.old).controls.maximumJoinEpsilon j ≤ cap i j) → ok y)
    {uniform : Prop} (prepare : PreparedCentralWorkingSelectionWithReserve D Gx X V'
      (fun _ Q => max Q.jetOrder Q.taylorOrder) growth kept part true items need level powers
        cap readOrder True (some ⟨r, positive, V.power, V.room, le_rfl⟩) floor inner outer uniform)
    (B : ℕ) :
    ((∀ ask : ListRequest m (n + q) k v (Fin.append b u),
        ask.controls.retainedJoins = R.controls.retainedJoins →
        ask.items = kept.laterItems (D.working a.2.old) items part need →
        ask.controls.jetOrder ≤ max (D.working a.2.old).controls.jetOrder level →
        ask.controls.taylorOrder ≤ max (D.working a.2.old).controls.taylorOrder level →
        (∀ x ∈ (univ : Set (Fin v)), LaterRequestExtension ((D.working a.2.old).member x) (ask.member x)) →
        ∃ x, D.FittedLater a.2.old univ ask x ∧ D.FullFloor x univ r positive ∧
          TrialRoomPaid a part R cap (prepare B).choose x ∧
          ((D.working x).controls.jetOrder ≤ B ∧ (D.working x).controls.taylorOrder ≤ B) ∧ D.reserve x ≤ B) →
      ∃ next : Answer, (data).FittedLater a part R next ∧ (data).FullFloor next part floor floor0 ∧
        (next.2.working.controls.jetOrder ≤ max R.controls.jetOrder (readOrder B) ∧
          next.2.working.controls.taylorOrder ≤ max R.controls.taylorOrder (readOrder B)) ∧ (uniform → next.2.reserve ≤ (v : ℝ) * readOrder B) ∧ ok next) := by
  classical
  choose near jets credit opened germ sub cover orders charge mono _ select using fun x : D.Answer =>
    (prepare B).choose_spec.2.2.2 (D.working x).controls
  intro read
  let plan (y : Answer) : RootSolvedAnswerPlanFor X D.working D.On true univ kept :=
    { y.2.toRootSolvedAnswerPlanFor with follows := { y.2.follows with close := fun _ _ => mem_univ _ } }
  let paidPlan (y : {y : Answer // y.2.sourceFloor = floor ∧ (uniform → y.2.reserve ≤ (v : ℝ) * readOrder B) ∧ ok y}) := plan y.val
  let chosen (x : D.Answer) := TrialRoomPaid a part R cap (prepare B).choose x ∧
    D.FullFloor x univ r positive ∧ D.reserve x ≤ B
  obtain ⟨next, onNext, paid, joinsNext, room, x, jet, taylor, _⟩ :=
    solved_laterAt_rootClock_for_oldControls X D.working D.On true paidPlan (plan a) part R nonempty on later items
      agree need level powers holds 13 (by norm_num) (fun _ => readOrder B) (fun _ => B) chosen
      (fun x ⟨⟨capped, coverage⟩, receipt, creditPaid⟩ active contains jet taylor safe => by
        have same : (D.working x).controls.SameBeforeCeiling
            ((D.working x).controls.withItems (D.working x).controls) :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨side, settle⟩ := select x x active contains jet taylor same safe capped le_rfl receipt
        have order := orders x rfl jet taylor
        refine ⟨side, fun c follows clock keepClosed closed ordinary fits roomIn onU join asked => ?_⟩
        have controls : FollowsControls Gx.graph univ (D.working x).controls side (jets x) c :=
          { follows with jets_le := order.trans follows.jets_le, taylor_le := order.trans follows.taylor_le }
        obtain ⟨result, room, oldEq, working, samePart, _, smaller, larger, keep, floorPaid⟩ :=
          settle_nativeFittedLaterTrialRoomWithReceipt D X V' growth kept (fun _ => 13) items part
            (fun result => result.sourceFloor = floor ∧ (uniform → result.reserve ≤ (v : ℝ) * readOrder B))
            (fun c follows clock closed ordinary fits roomIn onU join asked => by
              obtain ⟨result, oldEq, working, partEq, allowance, _, floorEq⟩ :=
                settle c follows clock closed ordinary fits roomIn onU join asked
              exact ⟨result, oldEq, working, partEq, rfl, floorEq, fun h =>
                (allowance trivial).trans ((mono x creditPaid).trans (charge x h jet taylor))⟩)
            controls clock.le (opened x) (germ x)
            (fun h => by
              have fit := controls.room
              rw [keepClosed h] at fit ⊢
              have image : GraphBoxFits Gx R.controls (D.working x).controls := fit
              exact (subset_inter (coverage h) image.preimage).trans (cover x trivial jet taylor))
            closed ordinary fits roomIn onU join asked
        let y : Answer := ⟨⟨near x, opened x, germ x⟩, result⟩
        have checked : ok y := by
          apply verify y (result.follows.close.trans (sub x)) (congrArg ListRequest.items working)
          refine ⟨max (D.working x).controls.jetOrder (D.working x).controls.taylorOrder, ?_⟩
          change ∀ j, (D.working result.old).controls.maximumJoinEpsilon j ≤ _
          rw [oldEq]
          exact capped
        exact ⟨⟨y, floorPaid.1, floorPaid.2, checked⟩,
          room, oldEq, working, samePart, smaller, larger, keep⟩)
      (fun ask joins same jet taylor prev => by
        obtain ⟨x, ⟨onNext, payment, joined, room⟩, floorPaid, coverage, bounded, cost⟩ :=
          read ask joins (funext same) jet taylor prev
        exact ⟨x, ⟨coverage, floorPaid, cost⟩, onNext, payment, joined, room, bounded⟩)
  exact ⟨next.val, ⟨onNext, paid, joinsNext, room⟩,
    scheduledSolvedAnswerData_repliesAtControls D X V' growth kept next.val part
      ⟨floor, floor0, V'.power, V'.room, le_rfl⟩ next.property.1.ge, ⟨jet, taylor⟩, next.property.2⟩

#print axioms settleScheduledTrial

end Hilbert16.CleanRoom.Series
