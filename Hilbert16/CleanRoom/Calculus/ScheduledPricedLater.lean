import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.NativePreparedSolvedAnswerAssembly
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFullLater
import Hilbert16.CleanRoom.Calculus.ScheduledHeldTrial
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledTrialLater
import Hilbert16.CleanRoom.Calculus.ScheduledTrialPrices
import Hilbert16.CleanRoom.Calculus.ScheduledTrialReceipt
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Continuation on the common trials of the solved list

On each active part, choose the order bound and the precision
before the new angles. The recorded old angles already pay all the
active prices at their own bands. The closure of the caller room
fits the same ordinary region even when its word orders increase.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,223–231,943–1075`. -/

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
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v} {A : TrialPrices m k v b}

local notation "Answer" => ScheduledFittedSelection D X V' growth kept
local notation "data" => pricedAnswers D X V' growth kept A
local notation "atoms" => SolvedMembers.atom (X.withOperandRoot true) (solvedLists (X.withOperandRoot true) kept)

local notation "record" => TrialPrices.receipt D X V' growth kept A

set_option maxHeartbeats 5500000 in
theorem CommonTrialBuilder.later (build : CommonTrialBuilder D Gx X V' growth kept A)
    (measured : D.UniformFloors) (preserve : kept.PreservesEntry k b) :
    (data).EntryContinuations := by
  intro a part some on R₀ T
  classical
  let items (e : Fin v) := closeChildren (atoms e).core (R₀.items e)
  obtain ⟨need, level, powers, holds, atControls⟩ := build part some items
  let O := (D.working a.2.old).controls
  let asks : ListRequest m (n + q) k v (Fin.append b u) :=
    ⟨{ O with retainedJoins := R₀.controls.retainedJoins },
      kept.laterItems (D.working a.2.old) items part need⟩
  let oldOrder := max (max O.jetOrder level) (max O.taylorOrder level)
  obtain ⟨B, r, pos, select⟩ :=
    measured.laterAtCap a.2.old univ (some.mono (subset_univ _)) a.2.on asks oldOrder
  obtain ⟨readOrder, floor, positive, prepare⟩ := atControls ⟨r, pos, V.power, V.room, le_rfl⟩
  let upper := A.ceiling some items
  have low := A.ceiling_pos some items
  let upperOrder := max (max T (readOrder B)) (v * readOrder B)
  refine ⟨upperOrder, floor, positive, ?_⟩
  intro R joins same jet taylor advance itemGuard entries
  obtain ⟨closed, held⟩ := TrialPrices.inheritAt some on same advance
  have guarded := heldTrialInput a on.1 (fun _ => preserve) same itemGuard entries holds
  have later := settleScheduledTrial a part some on.1 R advance items (fun e he => by simp only [items, same e he])
    need level powers holds (fun _ => upper) readOrder r pos floor positive
    (fun y => ∀ e ∈ part, record e y) A.area A.area
    (fun y fit eq h => TrialPrices.pays (A := A) some y fit eq h.choose_spec) prepare B
  obtain ⟨next, fitted, precision, bounds, charge, ok⟩ := later fun ask keptJoins demand j t prev => by
    obtain ⟨x, selected, receipt, angles, orders⟩ :=
      select upper low ask (keptJoins.trans joins) (fun x _ => congrFun demand x)
        (j.trans (le_max_left _ _)) (t.trans (le_max_right _ _)) prev
        (fun x _ => by
          change HeldItemsCovered _ (ask.controls.withItems (ask.items x))
          rw [demand]
          exact (guarded x).1.reitem ask.controls)
        (fun x _ => by
          change HeldEntryPrefixes _ (ask.controls.withItems (ask.items x))
          rw [demand]
          exact fun j hj => (guarded x).2 j hj) held
    exact ⟨x, selected, receipt, ⟨angles, fun _ => closed.trans (prepare B).choose_spec.2.2.1⟩, orders⟩
  refine ⟨next, ⟨⟨fitted.1, ok⟩, fitted.2⟩,
    fun family _ index active => precision family index active.1,
    ⟨bounds.1.trans ((max_le_max jet le_rfl).trans (le_max_left _ _)),
     bounds.2.trans ((max_le_max taylor le_rfl).trans (le_max_left _ _))⟩, ?_⟩
  have large : (v : ℝ) * readOrder B ≤ upperOrder := by
    exact_mod_cast (show v * readOrder B ≤ upperOrder from le_max_right _ _)
  exact (charge trivial).trans large

theorem CommonTrialBuilder.measured [NeZero v]
    (build : CommonTrialBuilder D Gx X V' growth kept A)
    (measured : D.UniformFloors) (preserve : kept.PreservesEntry k b) :
    (data).ShortWindows ∧ (data).MeasuredFirst ∧ (data).EntryContinuations :=
  ⟨pricedAnswers_short D X V' growth kept A, build.initial measured, build.later measured preserve⟩

#print axioms CommonTrialBuilder.later
#print axioms CommonTrialBuilder.measured

end Hilbert16.CleanRoom.Series
