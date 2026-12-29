import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
/-! # The common chart after a regular square -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n}
  {u : Space q} {C : PacketCore Tag F (n + q) (Fin.append b u)} {V : ServedChart C}
  {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ} {X : Fin v → PacketCore Tag F (n + q) (Fin.append b u)}

/-- The selected old occurrences supply the geometry of the common
cut and the actual determinations of each input.
Source: `04-calculus.tex:90–109,223–241,905–953`. -/
theorem ScheduledPreparedListedOn.occurrenceGeometry (listed : ScheduledPreparedListedOn V near order X) :
    (∀ i, FrameOf C (X i)) ∧ (∀ i, C.realDomain ⊆ (X i).realDomain) ∧
      ∀ i, ReadsAtMarks V.carrier V.mark (X i) := by
  obtain ⟨_, members, index, same, room, law⟩ := listed
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← same i]
    exact FrameOf.ofAtom (members (index i))
  · rw [← same i]
    exact room (index i)
  · rw [← same i]
    exact law.reads.2 (index i)

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Route
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {wide : WideChart S.context} {square : WideSquare S wide} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldChart : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
  (H : SheetGraph square limit weight) (cut : PacketRestriction S.context (raw 0).core)
  (old : ScheduledPreparedListedOn (oldChart.restrict cut) near order (fun e => (raw e).core))
  (positive : ∀ i, (raw i).Positive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
  (served : ServedChart H.wideChartCore)

local notation "geometry" => old.occurrenceGeometry
local notation "members" => SolvedMembers.withOperandRoot (frameCutMembers_of_occurrences H cut geometry.1 geometry.2.1
  (fun _ => true) (fun e _ => positive e) tag direction) true
local notation "first" => SolvedMembers.sameFrame members lists Subset.rfl
local notation "atoms" => (fun e => SameFrame.atom first (SolvedMembers.atom members lists e))
local notation "slot" => frameCutServedChartOfWide_of_occurrences H cut geometry.1 geometry.2.1
  (fun _ => true) (fun e _ => positive e) tag direction lists served
local notation "headChart" => frameCutHeadServedChart_of_occurrences H cut geometry.1 geometry.2.1
  (fun _ => true) (fun e _ => positive e) tag direction (fun _ => ItemDomainLists.empty) served

end Hilbert16.CleanRoom.Series
