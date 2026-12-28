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
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledNativeFittedInitial
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledTrialPrices
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The recorded room and band prices of the selected solve

The ordinary closure lies in the common region. Each retained angle
of the old list is paid by each active member. Refining the ordinary
room keeps the first property. At a retained join the later
transitions have exactly the same membership, so their price is unchanged.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:34–77,417–429,494–537,943–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context K}
  {old : Fin v → FrameAtom K} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Gx : SheetGraph Xw L weight} (D : PreparedListAnswerData (V.restrict cut) old g)
  {C' : PacketCore Gx.graph.Lift F n b} (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')
  (growth : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v) (A : TrialPrices m k v b)

local notation "Answer" => ScheduledFittedSelection D X V' growth kept
local notation "atoms" => SolvedMembers.atom (X.withOperandRoot true) (solvedLists (X.withOperandRoot true) kept)

def TrialPrices.receipt (e : Fin v) (a : Answer) : Prop :=
  closure a.2.working.controls.ordinary.larger ⊆ A.area ∧
  ∀ j ∈ (D.working a.2.old).controls.retainedJoins,
    (D.working a.2.old).controls.maximumJoinEpsilon j ≤ A.cost e (a.2.working.items e) j

def pricedAnswers : PreparedListAnswerData V' atoms growth :=
  (scheduledSolvedAnswerData D X V' growth kept).guarded (TrialPrices.receipt D X V' growth kept A)

theorem pricedAnswers_short : (pricedAnswers D X V' growth kept A).ShortWindows :=
  (scheduledSolvedAnswerData_shortWindows D X V' growth kept).guarded _

variable {D X V' growth kept A}

local notation "data" => pricedAnswers D X V' growth kept A
local notation "paid" => TrialPrices.receipt D X V' growth kept A

theorem TrialPrices.pays {part : Set (Fin v)} (active : part.Nonempty)
    {items : Fin v → PacketRequest m n k b} (y : Answer)
    (close : closure y.2.working.controls.ordinary.larger ⊆ A.area) (equal : y.2.working.items = items)
    (capped : ∀ j, (D.working y.2.old).controls.maximumJoinEpsilon j ≤ A.ceiling active items j) :
    ∀ e ∈ part, paid e y := by
  intro e he
  refine ⟨close, fun j _ => ?_⟩
  rw [equal]
  exact (capped j).trans (A.ceiling_le active items e he j)

theorem TrialPrices.inheritAt {part : Set (Fin v)} (active : part.Nonempty)
    {a : Answer} (on : (data).On a part)
    {R₀ R : ListRequest m n k v b} (same : ∀ e ∈ part, R.items e = R₀.items e)
    (later : ∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (R.member e)) :
    closure R.controls.ordinary.larger ⊆ A.area ∧
    ∀ j ∈ (D.working a.2.old).controls.retainedJoins, (D.working a.2.old).controls.maximumJoinEpsilon j ≤
      A.ceiling active (fun e => closeChildren (atoms e).core (R₀.items e)) j := by
  constructor
  · obtain ⟨e, he⟩ := active
    exact (closure_mono (refines_iff.mp (later e he).1).1.larger).trans (on.2 e he).1
  intro j hj
  apply A.le_ceiling
  intro e he
  have move := (later_iff.mp (later e he)).2
  have held : j ∈ (a.2.working.member e).retainedJoins := a.2.joins ▸ hj
  rw [← same e he, A.same e (R := closeChildren (atoms e).core (R.items e)) (Q := a.2.working.items e)
    (fun t band => ⟨fun mem => move.joined t mem (band.symm ▸ held), move.transitions t⟩)]
  exact (on.2 e he).2 j hj

set_option maxHeartbeats 2700000 in
theorem CommonTrialBuilder.initial [NeZero v]
    (build : CommonTrialBuilder D Gx X V' growth kept A) (measured : D.UniformFloors)
    (R : PacketRequest m n k b) :
    ∃ (cls : ScheduledInitialClass (data) R) (r : ℝ) (positive : 0 < r),
      cls.SelectsWhen False (fun a => (data).FullFloor a univ r positive) := by
  let items := fun _ : Fin v => closeDemands (fun i => (atoms i).core) R
  have active : (univ : Set (Fin v)).Nonempty := ⟨0, mem_univ _⟩
  obtain ⟨need, level, powers, holds, atControls⟩ := build univ active items
  obtain ⟨_, controls, cls, _, read, _⟩ :=
    selectedNativeFittedInitial_atControls (services := D) (Gx := Gx) (V₁ := V') (X₁ := X)
      (g' := growth) (kept := kept) (key := fun _ Q => max Q.jetOrder Q.taylorOrder) (bounded := true)
      measured R ∅ (by intro w h; exact (Finset.notMem_empty w h).elim)
      (fun a => ∀ e, paid e a) A.area A.area (by
        refine ⟨need, level, powers, holds, fun ctrl => ?_⟩
        obtain ⟨order, floor, floor0, prepare⟩ := atControls ctrl
        refine ⟨fun _ => A.ceiling active items, order, ⟨fun _ => A.ceiling_pos active items,
          fun _ j => (A.ceiling_pos active items j).le, floor, floor0, prepare.narrow False.elim (fun _ _ => le_rfl)⟩, ?_⟩
        rintro a closed equal ⟨_, capped⟩ e
        exact TrialPrices.pays (A := A) active a closed equal capped e (mem_univ _))
  obtain ⟨main, selected⟩ := PreparedListAnswerData.initial_guarded paid cls read
  exact ⟨main, controls.sourcePrecision, controls.sourcePrecision_positive, selected⟩

#print axioms pricedAnswers_short
#print axioms TrialPrices.pays
#print axioms TrialPrices.inheritAt
#print axioms CommonTrialBuilder.initial

end Hilbert16.CleanRoom.Series
