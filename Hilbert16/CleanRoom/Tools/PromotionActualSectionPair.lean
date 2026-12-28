import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSectionComparison
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # The existing immediate sections of matched physical parents

Once the physical parents have been placed on the common selected
clock, their existing zero sections have the matched lower start.
The coordinate embeddings are the literal restrictions of the
physical retained embeddings. Source: `05-elimination.tex:233–269,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J : Endpoint source} (p : Retention X I) {s : ℕ → ℕ}

private theorem section_actual (h : SectionOf X Y) : ActualStep X Y (.restrict Y.n) := by
  obtain ⟨read,prior⟩ := Segment.last_instruction h.2.2.2.1 h.2.2.2.2
  have actual := Y.each_actual _ _ read
  rw [prior,show Y.path.length-1+1 = Y.path.length by
    have := Endpoint.one_step_length h.2.2.2.2
    omega,Y.atStep_length] at actual
  exact actual

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
private theorem actual_pair {i j : Instruction} (old : ActualStep X Y i) (new : ActualStep I J j)
    {a b : ℕ} (kindOld : i = .restrict a) (kindNew : j = .restrict b)
    (chron : p.chronological s)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (oldSec : SectionOf X Y) (newSec : SectionOf I J) :
    ∃ (q : Retention Y J), q.Starts s ∧ q.chronological s ∧ p.sameInsertion q ∧
      (∀ i : Fin Y.n, (p.ordinary (Fin.cast oldSec.1.symm i.castSucc)).val = (q.ordinary i).val) ∧
      (p.ordinary (Fin.cast oldSec.1.symm (Fin.last Y.n))).val = J.n ∧
      ∀ j : Fin Y.k, (p.free (Fin.cast oldSec.2.1.symm j)).val = (q.free j).val := by
  cases old <;> try cases kindOld
  case move =>
    rename_i l c M ok point
    rcases X with ⟨TX,MX,KX,NX,dX,FX,bX,YX,BX,HX⟩
    cases M <;> try cases kindOld
    case «section» =>
      cases new <;> try cases kindNew
      case move =>
        rename_i l' c' N ok' point'
        rcases I with ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩
        cases N <;> try cases kindNew
        case «section» =>
          obtain ⟨q,starts,comp,ins,ordinary,trans⟩ :=
            section_comparison HX HI p ok ok' point point' chron primitive
          refine ⟨q,starts,comp,ins,?_,?_,?_⟩
          · intro i
            exact congrArg Fin.val (ordinary i)
          · exact congrArg Fin.val trans
          · intro j
            have eq : q.free = p.free := eq_of_heq ins.2.1
            rw [eq]
            rfl

/-- The immediate sections need no additional selection when
their parents are already matched on the common clock. -/
theorem actual_section_pair (old : SectionOf X Y) (new : SectionOf I J)
    (chron : p.chronological s)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (q : Retention Y J), q.Starts s ∧ q.chronological s ∧ p.sameInsertion q ∧
      (∀ i : Fin Y.n, (p.ordinary (Fin.cast old.1.symm i.castSucc)).val = (q.ordinary i).val) ∧
      (p.ordinary (Fin.cast old.1.symm (Fin.last Y.n))).val = J.n ∧
      ∀ j : Fin Y.k, (p.free (Fin.cast old.2.1.symm j)).val = (q.free j).val :=
  p.actual_pair (section_actual old) (section_actual new) rfl rfl chron primitive old new

#print axioms actual_section_pair

end Hilbert16.CleanRoom.Retention
