import Hilbert16.Blueprint.Controls
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.RootSeriesReads
import Hilbert16.CleanRoom.Calculus.SolvedCoresCoherence
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.SolvedBoundedRoomCompatibility
import Hilbert16.CleanRoom.Tools.JointLawOfListLaw
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.CleanRoom.Calculus.RestrictedSlotAtMarks
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
/-! # Recorded lists with reserved replies

A recorded list keeps the selected members and their prepared replies.
The admission request retains the reserve of the selected answer; the
list bounds are read on its literal working restriction.
Source: `04-calculus.tex:42–77,223–241,407–429`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Y : Fin s → FrameAtom C}

section Records

variable {t : ℕ} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

/-- A finite order bound fixes its ordinary room and angle cap before a
working request is read on the chart's selected side power. -/
def PreparedRoomServices (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) : Prop :=
  ∀ bound : ℕ, ∃ (cap : Fin m → ℝ) (depth : RayDepth V.chart),
    (∀ j, 0 < cap j) ∧ RealNeighbourhood V.chart (near bound) ∧
      SlowBackgroundsIn V.chart (near bound) V.order ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
        ∃ jets : ℕ, ServesRoomsWith V.chart V.mark V.order V.power (near bound) depth jets Q

/-- An old fixed room can be used at each finite bound. -/
theorem PreparedRoomServices.of_fixed {ordinary : Set (ComplexSpace n)} (service : RoomService V ordinary) :
    PreparedRoomServices V (fun _ => ordinary) := by
  intro bound
  exact ⟨service.oneCeiling, service.depth, service.ceiling_positive bound,
    service.neighbourhood, service.slow V.order, fun Q jet taylor capped =>
    ⟨service.jets bound, service.servesRoomsWith bound Q jet taylor capped⟩⟩

/-- The listed members use one chart and identifying order. Each selected
answer retains its reserved reply and its short sweep windows. -/
structure PreparedFiniteListLaw (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (Y : Fin s → FrameAtom C) : Prop where
  service : PreparedRoomServices V near
  background_marks : ∀ l, TerminalMarksFree (C.backgroundAtlas l)
  marks : ∀ e, TerminalMarksFree (Y e).core.toPacketAtlas
  reads : ReadsAtMarks V.carrier V.mark C ∧ ∀ e, ReadsAtMarks V.carrier V.mark (Y e).core
  coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (Y e).core R,
    PacketCoherence (Y e).core order plan
  answered : ∃ growth : Fin s → PacketRequest m n k b → ℝ,
    (∀ e P Q, P.SameGrowthShape Q → growth e P = growth e Q) ∧
      ∃ answers : PreparedListAnswers V Y growth, answers.ShortWindows
  inside : ∀ e, (Y e).core.realDomain ⊆ C.realDomain
  zero_pruned : ∀ e, ZeroPrefixPruned (Y e).core

def PreparedListedLaw (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    PreparedFiniteListLaw V near order Y ∧ Nonempty (PacketRegimeWitness C) ∧ ∃ c₀ : Fin s, (Y c₀).core = C

def PreparedRecutsListed (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∀ (U : Set (Space n)) (W : Set (Space k)) (context : Inside C U W) (inside : ∀ e, Inside (Y e).core U W),
    W.Nonempty → Nonempty (PacketRegimeWitness (recut C U W context)) →
      PreparedListedLaw (recut C U W context) fun e => recutAtom (Y e) context (inside e)

/-- The visible cores select occurrences of one reserved listed law,
with its literal recuts and its reserved joint law. -/
def PreparedRecorded (C : PacketCore Tag F n b) (X : Fin t → PacketCore Tag F n b) : Prop :=
  ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧
      PreparedListedLaw C Y ∧ PreparedRecutsListed C Y ∧ PreparedJointLaw C Y

def PreparedListed (C : PacketCore Tag F n b) (X : Fin t → PacketCore Tag F n b) : Prop :=
  ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ PreparedJointLaw C Y

theorem PreparedListedLaw.of_unreserved (old : SweptListedLaw C Y) : PreparedListedLaw C Y := by
  obtain ⟨V, near, order, law, _, regime, head, growth, shape, answer, short⟩ := old
  exact ⟨V, (fun _ => near), order,
    ⟨PreparedRoomServices.of_fixed law.service, law.background_marks, law.marks, law.reads, law.coherent,
      ⟨growth, shape, ListAnswers.withPreparedReply answer, ListAnswers.ShortWindows.withPreparedReply short⟩,
      law.inside, law.zero_pruned⟩,
    regime, head⟩

theorem PreparedRecorded.listed {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) :
    PreparedListed C X := by
  obtain ⟨u, Y, index, same, room, _, _, joint⟩ := h
  exact ⟨u, Y, index, same, room, joint⟩

theorem PreparedListed.uniform {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    UniformDatumLaw (X e) := by
  obtain ⟨_, Y, index, same, _, D, receipts, _⟩ := h
  exact same e ▸ (show UniformDatumLaw (Y (index e)).core from ⟨D (index e), receipts (index e)⟩)

theorem PreparedListed.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.uniform e
  exact ⟨datum, path, start, rebase, growth⟩

theorem PreparedRecorded.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) :=
  h.listed.complex e

end Records

section Recuts

/-- The same short sweep windows certify the literal reading on a real
product recut. -/
theorem PreparedListAnswers.ShortWindows.recut {S : PreparedListAnswers V L G} (short : S.ShortWindows)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    (S.recut context inside nonempty).ShortWindows where
  fits a := short.fits a.1
  orders a := short.orders a.1
  reply a _ index on ι reference angular carried seed marks δ positive := by
    let room (e : Fin v) : ProductRoom (L e).core := productOfInside (inside e) nonempty
    have old := short.reply a.1 index on ι reference angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) marks δ positive
    exact old.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

theorem PreparedFiniteListLaw.recut {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (law : PreparedFiniteListLaw V near order L)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    PreparedFiniteListLaw (V.recut context) near order fun e => recutAtom (L e) context (inside e) := by
  obtain ⟨growth, shape, answers, short⟩ := law.answered
  exact ⟨law.service, law.background_marks, law.marks,
    ⟨ReadsAtMarks.recut law.reads.1 context context nonempty,
      fun e => ReadsAtMarks.recut (law.reads.2 e) context (inside e) nonempty⟩,
    fun e => recutCoherence_of_allPlans (inside e) order (law.coherent e),
    ⟨growth, shape, answers.recut context inside nonempty, short.recut context inside nonempty⟩,
    fun _ => subset_rfl, fun e => law.zero_pruned e⟩

theorem PreparedListedLaw.recuts (law : PreparedListedLaw C Y) : PreparedRecutsListed C Y := by
  intro U X context inside nonempty regime
  obtain ⟨V, near, order, finite, _, e, head⟩ := law
  have same : ∀ (K : PacketCore Tag F n b) (hK : Inside K U X), K = C →
      recut K U X hK = recut C U X context := by
    intro K hK h
    subst h
    rfl
  exact ⟨V.recut context, near, order, finite.recut context inside nonempty, regime, e, same _ (inside e) head⟩

/-- The unreserved recorded witnesses with their selected swept answers
give the reserved record at reserve zero. -/
theorem PreparedRecorded.of_unreserved {t : ℕ} {X : Fin t → PacketCore Tag F n b}
    (old : ∃ (u : ℕ) (Z : Fin u → FrameAtom C) (index : Fin t → Fin u),
      (∀ e, (Z (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Z e).core.realDomain) ∧
      SweptListedLaw C Z ∧ JointLaw C Z) : PreparedRecorded C X := by
  obtain ⟨u, Z, index, same, room, swept, joint⟩ := old
  have listed := PreparedListedLaw.of_unreserved swept
  exact ⟨u, Z, index, same, room, listed, listed.recuts, jointLaw_zero joint⟩

end Recuts

section JointRecut

open Hilbert16.InversePackets.DatumEstimates
open private frame_recut_regime from Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw
open private fullForward_freeData from Hilbert16.CleanRoom.Tools.JointLawFreeRecut

end JointRecut

section Fitted

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

end Fitted

section SolvedMembersLaw

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {graph : LiftedImplicitGraph S R₀ branch}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom K}
  {C₀ : PacketCore graph.Lift F n b} (members : SolvedMembers graph old C₀)
  (lists : Fin v → ItemDomainLists m n b) [NeZero v]
  (domain : (members.atom lists 0).core.realDomain ⊆ C₀.realDomain)

end SolvedMembersLaw

section NativeFitted

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph square limit weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldNear : Set (ComplexSpace (n + q))} {oldOrder : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (oldChart.restrict cut) oldNear oldOrder fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (kept : KeptItems m v)

end NativeFitted

section NativeService

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {L : OrdinaryImplicitLimit P} {weight : ℝ}

end NativeService

section NativeWideService

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {W : WideChart S.context} {X₀ : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The native frame classes give the actual wide solved chart, with its
path marks and identifying order fixed before the request. The ordinary
neighbourhood in the frame service may depend on the order bound.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,199–241,663–694,905–1004`. -/
theorem preparedWideServedChart_of_nativeReplies (H : SheetGraph X₀ L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W H.old H.order H.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W H.old H.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) :
    ∃ wide : ServedChart H.wideChartCore, wide.chart = H.wideChartCore ∧
      wide.mark = (fun φ sign j => pathMark H.old S.context.firstBand φ sign j) ∧
        wide.order = 7 ∧ wide.power = 2 + (min 4 H.outer - 2) / 3 := by
  let mark := fun φ sign j => pathMark H.old S.context.firstBand φ sign j
  let upper := 2 + (min 4 H.outer - 2) / 3
  have room : 2 < upper := by
    have outer : 2 < min 4 H.outer := lt_min (by norm_num) H.outer_large
    change 2 < 2 + (min 4 H.outer - 2) / 3
    linarith
  have serves : ServesFramePowers H.wideChartCore mark 7 upper := by
    intro power low high bound
    obtain ⟨cap, near, positive, neighbourhood, _, read⟩ :=
      H.wideChartCore_servesThroughOrders low high weight0 frame native old bound
    refine ⟨cap, positive, fun request hj ht below => ?_⟩
    obtain ⟨jets, service⟩ := read request hj ht below
    exact service.servesFrameAt neighbourhood.opened neighbourhood.contains
  have first : FirstMarks H.wideChartCore mark :=
    H.roomSlot_firstMarks H.wideSheetRoom H.wideChartCore_roomSlot
  let wide : ServedChart H.wideChartCore := {
    chart := H.wideChartCore
    background := rfl
    logarithm := rfl
    lift := fun _ _ => rfl
    level := H.level
    level_nonneg := H.level_nonneg
    region := by rw [H.wideChartCore_freeDomain]
    slow := H.wideChartCore_slow S.contextData.regime
    served := ⟨mark, 7, upper, room, serves, first⟩
    mark := mark
    order := 7
    power := upper
    room := room
    serves_at_power := serves
    first_mark := first }
  exact ⟨wide, rfl, rfl, rfl, rfl⟩

end NativeWideService

section SolvedAnswerConstructor

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R₀.problem}
  {V₀ : ServedChart S.context} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {oldGrowth : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (oldAnswers : ListAnswers (V₀.restrict cut) old oldGrowth)
  {graph : LiftedImplicitGraph S R₀ B} {C₀ : PacketCore graph.Lift F n b}
  (members : SolvedMembers graph old C₀) (slot : ServedChart C₀) (branch : Space (n + k) → Space q)
  {near : Set (ComplexSpace n)} {growth : Fin v → PacketRequest m n k b → ℝ}
  (kept : KeptItems m v) [NeZero v]
  {reserve : ℝ} (nonnegative : 0 ≤ reserve)

end SolvedAnswerConstructor

section PreparedDatums

open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

end PreparedDatums

section NativeFittedAnswers

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph square limit weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldNear : Set (ComplexSpace (n + q))} {oldOrder : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (oldChart.restrict cut) oldNear oldOrder fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (kept : KeptItems m v)

end NativeFittedAnswers

section CentralRootRecord

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph square limit weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldNear : Set (ComplexSpace (n + q))} {oldOrder : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (oldChart.restrict cut) oldNear oldOrder fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)

/-- The selected item domains of the actual cut, with the common central
representative of the solved first band.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:905–922,998–1004`. -/
def frameCutCentralAtoms : Fin v → FrameAtom (frameCutSlot H cut listed clean positive 0) :=
  ((frameCutMembers H cut listed clean positive tag direction).withOperandRoot true).atom lists

/-- The central first-band atoms have the frame of the served first slot. -/
theorem frameCutCentralFrame :
    Series.SameFrame (frameCutSlot H cut listed clean positive 0)
      ((frameCutCentralAtoms H cut listed clean positive tag direction lists 0).core) :=
  ((frameCutMembers H cut listed clean positive tag direction).withOperandRoot true).sameFrame lists subset_rfl

local notation "atoms" => frameCutCentralAtoms H cut listed clean positive tag direction lists
local notation "frame" => frameCutCentralFrame H cut listed clean positive tag direction lists

local notation "centralMembers" => SolvedMembers.withOperandRoot
  (frameCutMembers H cut listed clean positive tag direction) true

end CentralRootRecord

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
