import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PreparedStack
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawPositiveMove
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawSelections
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RawStorage
import Hilbert16.CleanRoom.RawSubsystem
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The finite stack calculation supplies the operations of the chart history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
  {B : PacketRegimeWitness (Y 0).core}

/-- Selecting the equations out of the larger list preserves
the context, the equation data and the limiting equation. The
raw pullbacks are still indexed by the original list.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem StageHistory.regular_of_stack (H : StageHistory source Y B)
    (computed : H.preparedStack.Systems) : H.RegularSystems := by
  apply H.regular_of_raw
  intro idx reg
  have pos := fun i => H.positive (idx i)
  have reduced : Stage.Regular (Stage.subsystem Y idx) Fin.succ := reg
  exact (H.preparedStack.systems_iff.mp computed) idx pos reduced

/-- The arithmetic and ordinary changes also apply before the
first raw slot has been stored. For a regular square use exactly
the graph chosen for its positive subsystem.
Source: `04-calculus.tex:185–241,943–953,1068–1105`,
`05-elimination.tex:48–67,264–293,319–328`. -/
theorem Packages.formulaPacketClosure_iff :
    FormulaPacketClosure source ↔ StackCalculus source.prepared ∧
      ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point := by
  refine ⟨fun h => h.2.2,fun ⟨stack, jets⟩ => ⟨?_,?_,stack,jets⟩⟩
  · intro X
    obtain ⟨arithmetic,ordinary⟩ := stack.1 X.history.preparedStack
    refine ⟨?_,X.history.ordinary_of_moves ?_,X.history.restrictions⟩
    · intro f adm
      exact X.history.formed_of_success f (arithmetic.2.2.2.2 f adm).choose
    · intro l b M
      exact M.calculate_of_pull (ordinary.1 M).choose X.history.positive
  · intro Tag M K l d q G c r Y W H
    exact H.regular_of_stack (stack.2.1 H.preparedStack)

#print axioms StageHistory.regular_of_stack
#print axioms Packages.formulaPacketClosure_iff

end Hilbert16.CleanRoom
