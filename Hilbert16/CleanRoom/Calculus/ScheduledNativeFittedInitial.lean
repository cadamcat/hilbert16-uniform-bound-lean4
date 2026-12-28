import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.NativePreparedSolvedAnswerAssembly
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedFittedInitial
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledInitialCapped
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedInitialFitted
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # The initial fitted solve with scheduled derivative words -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswers (V.restrict frameCut) old g) {G : LiftedImplicitGraph S R B}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v)

/-- The native fitted construction reads the old list at the derivative
class of this solved request, including the words reserved for its
finite continuations. The old working-class selection pays both sets
before the new retained angles are chosen.
Source: `03-separation.tex:133–147,191–205`;
`04-calculus.tex:34–77,827–869,1011–1050,1086–1093`. -/
theorem selectedNativeFittedInitial_of_scheduledSelection [NeZero v]
    (oldInitial : ∀ Q, Nonempty (ScheduledInitialClass law.answerData Q))
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    (build : NativeFittedCentralInitialConstructionAt law X V' g' kept marginOf)
    (R : PacketRequest m n k b)
    (reserved : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) (closed : SublistClosed reserved) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∃ (room : Set (ComplexSpace n)), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
        ∃ (bound : ℕ) (model : PacketRequest m n k b),
          ∀ Q : PacketRequest m n k b, R.SameBeforeCeiling Q →
            (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ ceiling j) →
            ∃ (a : SelectedNativeFittedAnswer law X V' g' kept) (W : PacketRequest m n k b),
              univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension Q W ∧
              W.retainedJoins = Q.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
              W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W ∧
              a.2.working.controls.backstep = Q.backstep ∧
              Q.backstep + marginOf a.2 < (law.working a.2.old).controls.backstep ∧
              (law.working a.2.old).controls.safeIntervalLength ≤ 1 ∧
              (law.working a.2.old).controls.retainedJoins = Q.retainedJoins ∧
              (∀ j ∈ Q.retainedJoins, (law.working a.2.old).controls.maximumJoinEpsilon j = 4 * Q.maximumJoinEpsilon j) ∧
              ∀ x, reserved ⊆ ((law.working a.2.old).member x).derivatives := by
  let lists := solvedLists (X.withOperandRoot true) kept
  let items := fun _ : Fin v => closeDemands (fun i => ((X.withOperandRoot true).atom lists i).core) R
  apply solved_initialFitted_of_scheduledSelection (V := V) (frameCut := frameCut) X law.answerData
    oldInitial true (kept := kept) lists (Answer := SelectedNativeFittedAnswer law X V' g' kept)
    (fun a => a.2.old) (fun a => a.2.working) (fun a => a.2.part) (fun a => marginOf a.2) R reserved closed
  obtain ⟨need, level, powers, holds, pay⟩ := build items
  refine ⟨need, level, powers, holds, fun B model => ?_⟩
  obtain ⟨near, jets, cap, reserve, opened, germ, cap0, reserve0, solve⟩ := pay B model
  refine ⟨near, jets, cap, reserve, opened, germ, cap0, fun j => (cap0 j).le, reserve0, ?_⟩
  intro a₀ on contains orderJ orderT cls safe capped
  obtain ⟨side, later⟩ := solve a₀ on contains orderJ orderT cls safe capped
  refine ⟨side, fun c follows clock closed ordinary fits roomIn onU joins asked => ?_⟩
  obtain ⟨a, proofs⟩ := later c follows clock closed ordinary fits roomIn onU joins asked
  exact ⟨⟨⟨near, opened, germ⟩, a⟩, proofs⟩

#print axioms selectedNativeFittedInitial_of_scheduledSelection

section Precise

variable (services : PreparedListAnswerData (V.restrict frameCut) old g) {T : Type} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (Gx : SheetGraph Xw L weight) {C₁ : PacketCore Gx.graph.Lift F n b}
  (X₁ : SolvedMembers Gx.graph old C₁) (V₁ : ServedChart C₁)

local notation "lists₁" => solvedLists (X₁.withOperandRoot true) kept
local notation "atoms₁" => SolvedMembers.atom (SolvedMembers.withOperandRoot X₁ true) lists₁
local notation "Answer₁" => ScheduledFittedSelection services X₁ V₁ g' kept
local notation "D₁" => scheduledSolvedAnswerData services X₁ V₁ g' kept

/-- The old word class announces its controls at the exact demand of
the initial solve. The fitted class then announces the solved source
floor and reserve bound before selecting angles. The selected reply
pays the announced floor and fits that reserve bound.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,223–241,827–869,1068–1093`. -/
theorem selectedNativeFittedInitial_atControls [NeZero v]
    (measured : services.UniformFloors)
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T} {bounded : Bool}
    (R : PacketRequest m n k b)
    (reserved : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) (closed : SublistClosed reserved)
    (ok : Answer₁ → Prop) (inner outer : Set (ComplexSpace n))
    (build : let items := fun _ : Fin v => closeDemands (fun i => (atoms₁ i).core) R
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
        (∀ x, kept.Holds items univ x (need x)) ∧
        ∀ controls : ScheduledReplyControls (V.restrict frameCut),
          ∃ (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ),
            PreparedCentralWorkingClassWithReserve services Gx X₁ V₁ key g' kept univ bounded items need level powers
              cap readOrder (fun _ => 0) True (some controls) inner outer ∧
            ∀ (a : Answer₁), closure a.2.working.controls.ordinary.larger ⊆ outer →
              a.2.working.items = items → (∃ i, ∀ j, (services.working a.2.old).controls.maximumJoinEpsilon j ≤ cap i j) →
              ok a) :
    ∃ (oldControls : ScheduledReplyControls (V.restrict frameCut)) (controls : ScheduledReplyControls V₁)
      (fitted : ScheduledInitialClass D₁ R), V₁.power ≤ controls.power ∧
        fitted.SelectsWhen False (fun a =>
          (D₁).FullFloor a univ controls.sourcePrecision controls.sourcePrecision_positive ∧ ok a) ∧
          ∀ Q : PacketRequest m n k b, R.SameBeforeCeiling Q →
            (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ fitted.ceiling j) →
            ∃ (a : Answer₁) (W : PacketRequest m n k b),
              univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension Q W ∧
              W.retainedJoins = Q.retainedJoins ∧ fitted.room ⊆ W.ordinary.larger ∧
              W.jetOrder ≤ fitted.orderBound ∧ W.taylorOrder ≤ fitted.orderBound ∧ fitted.model.SameBeforeCeiling W ∧
              a.2.working.controls.backstep = Q.backstep ∧
              Q.backstep + 13 < (services.working a.2.old).controls.backstep ∧
              (services.working a.2.old).controls.safeIntervalLength ≤ 1 ∧
              (services.working a.2.old).controls.retainedJoins = Q.retainedJoins ∧
              (∀ j ∈ Q.retainedJoins, (services.working a.2.old).controls.maximumJoinEpsilon j = 4 * Q.maximumJoinEpsilon j) ∧
              (∀ x, reserved ⊆ ((services.working a.2.old).member x).derivatives) ∧
              (∀ family, services.RepliesAtControls a.2.old univ family oldControls) ∧
              a.2.reserve ≤ fitted.reserveBound ∧ (∀ family, (D₁).RepliesAtControls a univ family controls) := by
  let items := fun _ : Fin v => closeDemands (fun i => (atoms₁ i).core) R
  obtain ⟨need, level, powers, holds, atControls⟩ := build
  let template := solvedInitialOldTemplate kept items R.retainedJoins R need level powers reserved closed
  obtain ⟨cls, precision, positive, selectOld⟩ := measured.initial template
  let oldControls : ScheduledReplyControls (V.restrict frameCut) :=
    ⟨precision, positive, V.power, V.room, le_rfl⟩
  have oldPower : (V.restrict frameCut).power ≤ oldControls.power := le_rfl
  obtain ⟨cap, readOrder, ⟨cap0, _, floor, floor0, prepare⟩, verify⟩ := atControls oldControls
  obtain ⟨_, _, _, _, atModel⟩ := prepare cls.orderBound
  obtain ⟨near, jets, reserveLimit, opened, germ, nearSub, _, _, _, reserveMono, reserve0, solve⟩ :=
    atModel cls.model
  let reserveBound := reserveLimit cls.reserveBound
  let OldAnswer := {a : services.Answer // (∀ family, services.RepliesAtControls a univ family oldControls) ∧
    services.reserve a ≤ cls.reserveBound}
  let oldWorking (a : OldAnswer) := services.working a.val
  let oldOn (a : OldAnswer) (part : Set (Fin v)) := services.On a.val part
  let ReplyAnswer := {a : Answer₁ //
    ((∀ family, services.RepliesAtControls a.2.old univ family oldControls) ∧ services.reserve a.2.old ≤ cls.reserveBound) ∧
    a.2.sourceFloor = floor ∧ a.2.reserve ≤ reserveBound ∧ ok a}
  let oldOf (a : ReplyAnswer) : OldAnswer := ⟨a.val.2.old, a.property.1⟩
  have oldClass : FittedOldWordSelection oldWorking oldOn template cls.ceiling cls.room cls.orderBound cls.model := by
    refine ⟨cls.room_open, cls.room_contains, ?_⟩
    intro angles positive padding padding0 Q same small
    obtain ⟨a, W, on, common, advance, joins, angle, clock, _, cover, jet, taylor, model, upper, receipt⟩ :=
      cls.selectCappedWithReceipt (Receipt := fun a => ∀ family, services.RepliesAtControls a univ family oldControls)
        same angles positive padding padding0 (fun T shape _ _ under => by
          obtain ⟨x, P, on, same, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ :=
            selectOld T shape under
          exact ⟨x, P, on, same, advance, joins, fits, jet, taylor, shaped, reserve, floor False.elim⟩) small
    rw [← common 0] at angle clock jet taylor cover
    exact ⟨⟨a, receipt, upper⟩, W, on, common, advance, joins, (common 0).symm ▸ model,
      angle, clock, jet, taylor, cover⟩
  have pay : FittedInitialWordPaymentAtModel X₁ oldWorking oldOn true kept lists₁ oldOf
      (fun a => a.val.2.working) (fun a => a.val.2.part) (fun _ => 13) items (fun _ => 0)
      need level powers cls.orderBound cls.model := by
    refine ⟨near, jets, cap (key cls.orderBound cls.model), 13, opened, germ, cap0 _,
      fun j => (cap0 _ j).le, by norm_num, ?_⟩
    intro a₀ on contains jet taylor sameClass safe capped
    obtain ⟨side, read⟩ := solve a₀.val on contains jet taylor sameClass safe capped oldPower a₀.property.1
    refine ⟨side, fun c follows clock closed ordinary fits roomIn onU joins asked => ?_⟩
    obtain ⟨a, oldEq, working, part, upper, _, floorEq⟩ :=
      read c follows clock.le closed ordinary fits roomIn onU joins asked
    have receipt : (∀ family, services.RepliesAtControls a.old univ family oldControls) ∧ services.reserve a.old ≤ cls.reserveBound := by
      rw [oldEq]
      exact a₀.property
    have reserveLe : a.reserve ≤ reserveBound := (upper trivial).trans (reserveMono a₀.property.2)
    let y : Answer₁ := ⟨⟨near, opened, germ⟩, a⟩
    have validated : ok y := by
      apply verify y (a.follows.close.trans nearSub) (congrArg ListRequest.items working)
      refine ⟨key cls.orderBound cls.model, ?_⟩
      change ∀ j, (services.working a.old).controls.maximumJoinEpsilon j ≤ _
      rw [oldEq]
      exact capped
    exact ⟨⟨y, receipt, floorEq, reserveLe, validated⟩,
      Subtype.ext oldEq, working, part, rfl⟩
  obtain ⟨wordCap, wordCap0, room, opened, centre, bound, model, select⟩ :=
    solved_initialFitted_atClassModel X₁ oldWorking oldOn true lists₁ oldOf (fun a => a.val.2.working)
      (fun a => a.val.2.part) (fun _ => 13) R R (PacketRequest.SameItems.refl R) (fun _ => 0)
      reserved closed need level powers holds cls.ceiling cls.room cls.orderBound cls.model oldClass pay
  let controls : ScheduledReplyControls V₁ := ⟨floor, floor0, V₁.power, V₁.room, le_rfl⟩
  have paysFloor (a : ReplyAnswer) : ∀ family, (D₁).RepliesAtControls a.val univ family controls :=
    scheduledSolvedAnswerData_repliesAtControls services X₁ V₁ g' kept a.val univ controls a.property.2.1.ge
  let fitted : ScheduledInitialClass D₁ R :=
    { ceiling := fun j => min (cls.ceiling j / 4) (wordCap j)
      ceiling_positive := fun j => lt_min (div_pos (cls.ceiling_positive j) four_pos) (wordCap0 j).1
      room := room
      room_open := opened
      room_contains := centre
      orderBound := bound
      model := model
      reserveBound := reserveBound
      reserve_nonnegative := reserve0 cls.reserveBound
      select := fun Q same small => by
        obtain ⟨a, W, on, common, advance, joins, cover, jet, taylor, before, _⟩ := select Q same small
        exact ⟨a.val, W, on, common, advance, joins, cover, jet, taylor, before, a.property.2.2.1⟩ }
  refine ⟨oldControls, controls, fitted, le_rfl, ?_, ?_⟩
  · intro Q same small
    obtain ⟨a, W, on, common, advance, joins, cover, jet, taylor, before, _⟩ := select Q same small
    exact ⟨a.val, W, on, common, advance, joins, cover, jet, taylor, before, a.property.2.2.1, fun _ => ⟨paysFloor a, a.property.2.2.2⟩⟩
  intro Q same small
  obtain ⟨a, W, on, common, advance, joins, cover, jet, taylor, before, clock, margin, safe, oldJoins, angles, words⟩ :=
    select Q same small
  exact ⟨a.val, W, on, common, advance, joins, cover, jet, taylor, before, clock, margin, safe, oldJoins,
    angles, words, a.property.1.1, a.property.2.2.1, paysFloor a⟩

#print axioms selectedNativeFittedInitial_atControls

end Precise

end Hilbert16.CleanRoom.Series
