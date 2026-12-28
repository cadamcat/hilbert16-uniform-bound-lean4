import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ScheduledLabelSeed
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInitial
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The fitted schedule on each retained word of a marked datum

Select the finite prefix and all sibling answers before choosing the
common box and contour vector. The native histories register the actual
answers of this schedule in a single datum.
Source: `03-separation.tex:91–112,142–147,1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,407–432,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- Fitted schedules of a selected occurrence on its marked chart have
the corresponding history store. -/
def PreparedListAnswerData.FittedNativeHistoryStores (S : PreparedListAnswerData V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (depth : RayDepth chart.chart) : Prop :=
  ∀ (near : Set (ComplexSpace n)) (O : OrdinaryRoom n b) (jets : ℕ) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j),
    let original := S.scheduledScalar shape e
    let scalar := original.withCarrier chart.carrier room background power
    let P := scalar.withAngularCap (shape e) cap positive
    ∀ (seed : P.Answer) (ell : Space m) (p : Fin m) (a : ℝ)
      (schedule : ScheduledNegativeLabel P seed ell p a),
      RealNeighbourhood chart.chart near → WindowBackgroundsIn chart.chart near chart.order → O.larger ⊆ near →
      (P.working seed).retainedJoins = ∅ → 10 ≤ (P.admission seed).taylorOrder →
      (∀ h ∈ schedule.answers, (P.working h).ordinary = O ∧
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets (P.admission h)) →
      ScheduledHistoryStore chart near P seed schedule depth jets

set_option maxHeartbeats 6500000 in
/-- Fit the finite negative-label schedule to one chart window and attach
the native histories of the selected answers. -/
theorem PreparedListAnswerData.labelHistory_of_fittedNativeHistories
    (S : PreparedListAnswerData V L G)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (choices : (S.scheduledScalar shape e).GuardedLater ∨ S.InitialWithNames)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix (L e).core.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) {depth : RayDepth chart.chart}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood chart.chart U ∧ WindowBackgroundsIn chart.chart U chart.order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood chart.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power U depth jets Q)
    (native : S.FittedNativeHistoryStores shape e chart room background samePower depth) :
    S.ScheduledLabelHistory shape e chart room background samePower p α := by
  obtain ⟨ν, neg, prefixEq, earlier, U, O, jets, cap, cap0, seed, schedule, _, _, neighbourhood,
    within, bounds, joins, order, serves⟩ :=
    S.exists_fittedNegativeLabelSchedule initial shape e (.unit m b) choices chart room background samePower sign p hp α reachable negative backgrounds windows
  let original := S.scheduledScalar shape e
  let scalar := original.withCarrier chart.carrier room background samePower
  let P := scalar.withAngularCap (shape e) cap cap0
  have store := native U O jets cap cap0 seed (exponentCoordinates m ν) p (α (Fin.last p.val)) schedule
    neighbourhood bounds within joins order serves
  have roomWithin : (P.admission seed).ordinary.larger ⊆ U := by
    change (P.working seed).ordinary.larger ⊆ U
    rw [(serves seed schedule.seed_mem).1]
    exact within
  exact ⟨ν, neg, prefixEq, earlier, U, cap, cap0, seed, schedule, depth, jets, neighbourhood, roomWithin,
    bounds, joins, store⟩

#print axioms PreparedListAnswerData.labelHistory_of_fittedNativeHistories

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}

/-- The retained words keep their original answer data when fitted
to the schedule of the selected chart. -/
def ScheduledWordStores (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain)
    (hm : 0 < m) (D : PacketData C) (depth : RayDepth V.chart) : Prop :=
  ∀ w : List (ComplexDerivativeSlot (n + k)),
    let word := scheduledWordData hm D M w
    let chart := scheduledWordChart M inside hm D w
    word.answers.FittedNativeHistoryStores word.shapes word.selected chart rfl rfl rfl depth

/-- Only the windows of the chosen chart and the stores on its
actual retained-word lists are required for the native read. -/
theorem ScheduledMarkedNativeHistories.of_windows (hm : 0 < m)
    (M : ScheduledWordData V C) (selected : M.Selected) (inside : C.realDomain ⊆ K.realDomain)
    (side : D.carrier.sidePower ≤ V.power) (service : ChartWindowService V)
    (native : ∀ depth : RayDepth V.chart,
      (∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
        RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
        ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
          (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
          WindowServesRoomsWith V.chart V.mark V.order V.power U depth jets Q) →
      ScheduledWordStores M inside hm D depth) :
    ScheduledMarkedNativeHistories V D hm := by
  obtain ⟨backgrounds, depth, cap, positive, rooms⟩ := service
  have windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith V.chart V.mark V.order V.power U depth jets Q := by
    intro bound
    obtain ⟨U, jets, real, serve⟩ := rooms bound
    exact ⟨U, cap bound, jets, real, positive bound, serve V.power V.room le_rfl⟩
  refine ⟨side, M, inside, selected, ?_⟩
  intro w sign p nonterminal α word chart reachable negative
  have choices : (word.answers.scheduledScalar word.shapes word.selected).GuardedLater ∨ word.answers.InitialWithNames := by
    cases w with
    | nil =>
      left
      obtain ⟨S, same, _⟩ := selected
      change (M.answers.scheduledScalar M.shapes M.selected).GuardedLater
      rw [← same]
      exact S.scalarLater M.shapes M.selected
    | cons slot w => exact Or.inr (M.initial_word_withNames selected D hm slot w)
  exact word.answers.labelHistory_of_fittedNativeHistories (M.initial_word selected D hm w)
    word.shapes word.selected chart rfl rfl rfl choices sign p nonterminal α reachable negative
    (backgrounds V.order) windows (native depth windows w)

#print axioms ScheduledMarkedNativeHistories.of_windows

end Hilbert16.CleanRoom.Route
