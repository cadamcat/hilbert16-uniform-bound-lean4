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
import Hilbert16.CleanRoom.Calculus.NativePreparedSolvedAnswerAssembly
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledHeldTrial
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInitial
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common order in a joinless continuation of a solve

The demand on the old list is fixed by the new member inventory.
The old answer is joinless, so its bounded selector takes every new
word and supplies one order bound. The minimum over the possible
orders is taken before the angles of the next answer are selected.
Source: `03-separation.tex:91–112,142–147,191–205`,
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

local notation "Answer" => ScheduledFittedSelection D X V' growth kept
local notation "data" => scheduledSolvedAnswerData D X V' growth kept
local notation "atoms" => SolvedMembers.atom (X.withOperandRoot true) (solvedLists (X.withOperandRoot true) kept)

set_option maxHeartbeats 5500000 in
theorem ScheduledTrialBuilder.joinless (build : ScheduledTrialBuilder D Gx X V' growth kept)
    (measured : D.UniformFloors) (a : Answer) (part : Set (Fin v)) (some : part.Nonempty)
    (on : part ⊆ a.2.part) (free : a.2.working.controls.retainedJoins = ∅)
    (R₀ : ListRequest m n k v b) (T : ℕ) :
    ∃ (bound : ℕ) (floor : ℝ) (positive : 0 < floor) (zone : Set (ComplexSpace n)),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (R.member e)) →
        ((∀ e ∈ part, OrdinaryRoomFits (atoms e).core
          ((a.2.working.member e).withRoom R.controls.ordinary) (R.member e)) →
          closure R.controls.ordinary.larger ⊆ zone) →
        ∃ next : Answer, (data).FittedLater a part R next ∧ (data).FullFloor next part floor positive ∧
          next.2.working.controls.jetOrder ≤ bound ∧ next.2.working.controls.taylorOrder ≤ bound := by
  obtain ⟨B, r, pos, zone, _, opened, centre, _, read⟩ := build.bounded measured a part some on
    (fun fixed => (fixed free).elim) R₀
  refine ⟨max T B, r, pos, zone, opened, centre, fun R joins same jet taylor advance covers => ?_⟩
  obtain ⟨next, selected, floor, orders⟩ := read R joins same advance
    (fun _ _ => HeldItemsCovered.of_joinless free)
    (fun _ _ j hj => (Finset.notMem_empty j (free ▸ hj)).elim)
    (fun j hj => (Finset.notMem_empty j ((a.2.joins.trans free) ▸ hj)).elim) covers
  exact ⟨next, selected, floor, orders.1.trans (max_le_max jet le_rfl),
    orders.2.trans (max_le_max taylor le_rfl)⟩

#print axioms ScheduledTrialBuilder.joinless

end Hilbert16.CleanRoom.Series
