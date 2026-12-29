import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.IndexedCutDatumInputs
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
/-! # The prepared record of the central atoms of an indexed cut -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {wide : WideChart S.context} {square : WideSquare S wide} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

open Set
open Hilbert16.CleanRoom.JointGrowth (ReadsAtMarks)
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

/-- The selected graph's wide service is also the service of the unlisted
first solved core of the indexed cut.
Source: `04-calculus.tex:90–127,223–241,623–652,905–1004`. -/
def frameCutHeadServedChart_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) :
    ServedChart ((frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).core 0) := by
  let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
  let first := members.sameFrame lists Subset.rfl
  let central := frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive tag direction lists served
  exact ServedChart.ofFrame central first.background first.logarithm Subset.rfl
    (fun x _ => congrFun first.realLift x)

end Hilbert16.CleanRoom.Series
