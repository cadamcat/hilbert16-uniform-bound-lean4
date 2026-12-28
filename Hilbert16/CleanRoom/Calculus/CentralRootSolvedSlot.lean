import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.RootSeriesReads
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedCoherence
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedCoresCoherence
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMemberLaws
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The common central function of a restricted solved slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Stage

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph X L weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {near : Set (ComplexSpace (n + q))} {order : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (V.restrict cut) near order fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)

/-- Use the old central representative in the first band on the
actual restricted solved room. The two sides use that common
holomorphic function. The finite formulas give the raw after every
positive-depth prefix.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:905–922,998–1004,1068–1105`.
-/
def frameCutCentralRoot (e : Fin v) : PacketCore H.graph.Lift F n b :=
  seriesCore H.graph (frameCutRoom H cut) H.markPath (rootCore (raw e).core) (clean e) (positive e)
    (frameCutInside H cut listed e) (frameCutMarks H cut listed e)

/-- The central first-band representative satisfies the actual pulled
slot contract used in the simultaneous substitution of old expressions.
Source: `04-calculus.tex:210–241,905–953,1068–1105`.
-/
theorem frameCutCentralRoot_slot (e : Fin v) :
    PulledSlot H.graph (raw e) (frameCutCentralRoot H cut listed clean positive e) :=
  let slot := frameCutSlot_slot H cut listed clean positive e
  ⟨slot.central, slot.background, slot.logarithm, slot.lift, slot.room, slot.cofinal, slot.forget, slot.real,
    slot.zero, slot.leading⟩

/-- The first-band representative retains all calculated scalar coefficients. -/
theorem frameCutCentralRoot_calculated (e : Fin v) :
    CalculatedScalar H.graph (raw e) (frameCutCentralRoot H cut listed clean positive e) :=
  rfl

/-- The dependent backgrounds are those of the same regular square. -/
theorem frameCutCentralRoot_backgrounds :
    CalculatedBackgrounds H.graph (frameCutCentralRoot H cut listed clean positive 0) :=
  frameCutSlot_backgrounds H cut listed clean positive

/-- The common root has the original marks of the first band and uses
the ordinary graph's matching germs at the other labels. -/
theorem frameCutCentralRoot_reads {C' : PacketCore H.graph.Lift F n b} {V' : ServedChart C'}
    (sheets : SheetsAtMarks H.graph V V')
    (context : ReadsAtMarks V.carrier V.mark S.context)
    (equations : ∀ r, ReadsAtMarks V.carrier V.mark (P.equation r))
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) (e : Fin v)
    (read : ReadsAtMarks V.carrier V.mark (raw e).core) :
    ReadsAtMarks V'.carrier V'.mark (frameCutCentralRoot H cut listed clean positive e) :=
  rootSeries_readsAtMarks H sheets context equations symbols (frameCutRoom H cut) H.markPath (raw e).core (clean e) (positive e)
    (frameCutInside H cut listed e) (frameCutMarks H cut listed e) read

/-- The labelwise pull with the common root is coherent at the
recorded graph marks, over any list of item domains. -/
theorem frameCutCentralRoot_coherent (e : Fin v) (tag : H.graph.Lift) (direction : Fin (n + k))
    (lists : ItemDomainLists m n b) (J : ℕ)
    (plan : ∀ R : PacketRequest m n k b,
      PlannedPacketRequest (listedCore (frameCutCentralRoot H cut listed clean positive e) tag direction lists) R) :
    PacketCoherence (listedCore (frameCutCentralRoot H cut listed clean positive e) tag direction lists) J plan := by
  let C := rootCore (raw e).core
  have germs : PathGerms (frameCutCentralRoot H cut listed clean positive e) H.markPath :=
    H.labelCore_pathGerms (frameCutRoom H cut) H.markPath (fun _ _ same => same) C
      (scalarLabels H.graph C.toPacketAtlas (clean e) (positive e)) (backgroundLabels H.graph C)
      (fun sign j l => seriesLabels_zero _ _ H.graph (C.background_positive l) sign j)
      (fun l => solvedArray_positive _ _ H.graph.ordinary (C.background_positive l))
      (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary (C.background_positive l) sign j a h)
      (frameCutInside H cut listed e) (frameCutMarks H cut listed e)
  exact (listedCore_pathGerms germs tag direction lists).coherence
    (fun _ _ same => by have h := congrArg Prod.snd same; exact h) J plan

#print axioms frameCutCentralRoot_slot
#print axioms frameCutCentralRoot_calculated
#print axioms frameCutCentralRoot_backgrounds
#print axioms frameCutCentralRoot_reads
#print axioms frameCutCentralRoot_coherent

end Hilbert16.CleanRoom.Series
