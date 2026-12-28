import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Old raw expressions on a fixed implicit graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

section Library

variable {T : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem T F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}

/-- This is the simultaneous output of the graph calculation,
including old expressions of either sign of order. Neither the
graph nor the old equation has to be chosen again to use a result.
The frame of the new chart is served over a whole far region, as
that of the old chart was. Source: `04-calculus.tex:210–241,663–673,1068–1105`. -/
def RawLibrary (G : LiftedImplicitGraph S R branch)
    (old : Fin (d + 1 + s) → RealPacketField T F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin (d + 1 + s) → PacketCore G.Lift F n b,
    JointGrowth.Recorded (Z 0) Z ∧ SharedFrame Z ∧ (∀ i, PulledSlot G (old i) (Z i)) ∧
      WideFrame (Z 0)

/-- Every regime of a chart, with the unknowns erased, is eventually in the real room of a core.
Source: `04-calculus.tex:210–241,663–694,943–953`. -/
def RoomCofinal {T' : Type} (C : PacketCore T F (n + q) (Fin.append b u)) (Z : PacketCore T' F n b) : Prop :=
  ∀ W : PacketRegimeWitness C, ∀ᶠ a in Filter.atTop, eraseGraphState (W.point a) ∈ Z.realDomain

/-- The stored slots alone on the graph. They have one joint law and the
frame of the graph. The positive ones have the calculated coefficients, and
so have the dependent backgrounds. The frame of the new chart is served
over a whole far region.
Source: `04-calculus.tex:223–241,663–673,1018–1049,1068–1105`. -/
def StoredOn (G : LiftedImplicitGraph S R branch)
    (old : Fin (d + 1) → RealPacketField T F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin (d + 1) → PacketCore G.Lift F n b,
    JointGrowth.Recorded (Z 0) Z ∧ SharedFrame Z ∧ (∀ i, PulledSlot G (old i) (Z i)) ∧
      (∀ i, (old i).Positive → CalculatedScalar G (old i) (Z i)) ∧ CalculatedBackgrounds G (Z 0) ∧
      WideFrame (Z 0) ∧ RoomCofinal (old 0).core (Z 0)

end Library

variable {Tag : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
  (B : PacketRegimeWitness (Y 0).core) (indices : Fin q → Fin (d + 1))
  (ready : Ready Y) (reg : Regular Y indices)

/-- The positive old slots are followed by the results of a finite list
of raw expressions, evaluated once on their last common product.
In particular a differentiated operand is evaluated before imposing
the graph equation. Source: `04-calculus.tex:191–241,1068–1087`. -/
def oldList (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (ok : (evaluateList Y B fs).isSome) :
    Fin (d + 1 + s) → RealPacketField Tag F (n + q) (Fin.append b u) :=
  evaluatedList ((evaluateList Y B fs).get ok)

/-- Every finite list is transported simultaneously on the same
fixed graph. The room may depend on the list.
The old raw inputs have no positivity requirement.
Source: `04-calculus.tex:210–241,971–1105`. -/
def PullsOldOn
    {room : PacketRealImplicitRoom (Stage.system Y indices ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices ready reg) room branch)
    (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (evaluateList Y B fs).isSome) : Prop :=
  RawLibrary graph (oldList Y B fs ok)

/-- All the old expressions are read on this very branch. The
condition is tested at the selection of the graph itself.
Source: `04-calculus.tex:210–241,1068–1105`. -/
def carriesRaws (J : Solution Y indices ready reg) : Prop :=
  ∀ (size : ℕ) (fs : Fin size → PacketFormula (d + 1) (n + q) m k)
    (ok : (evaluateList Y B fs).isSome), PullsOldOn Y B indices ready reg J.2.2.1 fs ok

/-- The solution carries all the old lists. Its own scalars have one joint
law and the calculated coefficients, and the frame of its chart is wide.
Source: `04-calculus.tex:210–241,663–673,1018–1049,1068–1105`. -/
def carriesAll (J : Solution Y indices ready reg) : Prop :=
  carriesRaws Y B indices ready reg J ∧
    JointGrowth.Recorded (J.scalar 0).core (fun i => (J.scalar i).core) ∧ J.CalculatedArrays ∧
    WideFrame (J.scalar 0).core ∧ RoomCofinal (Y 0).core (J.scalar 0).core

open Classical in
def solveWithRaws : Option (Solution Y indices ready reg) :=
  if h : ∃ J, carriesAll Y B indices ready reg J then some h.choose else none

private theorem selected_all (ok : (solveWithRaws Y B indices ready reg).isSome) :
    carriesAll Y B indices ready reg ((solveWithRaws Y B indices ready reg).get ok) := by
  classical
  by_cases h : ∃ J, carriesAll Y B indices ready reg J
  · simpa only [solveWithRaws, dif_pos h, Option.get_some] using h.choose_spec
  · simp [solveWithRaws, h] at ok

theorem selected_raws (ok : (solveWithRaws Y B indices ready reg).isSome) :
    carriesRaws Y B indices ready reg ((solveWithRaws Y B indices ready reg).get ok) :=
  (selected_all Y B indices ready reg ok).1

theorem selected_ready (ok : (solveWithRaws Y B indices ready reg).isSome) :
    Ready ((solveWithRaws Y B indices ready reg).get ok).scalar :=
  ⟨(selected_all Y B indices ready reg ok).2.1,
    ((solveWithRaws Y B indices ready reg).get ok).scalar_ready.2⟩

/-- The selected solution keeps the calculated coefficients.
Source: `04-calculus.tex:233–236,1018–1049,1068–1076`. -/
theorem selected_calculated (ok : (solveWithRaws Y B indices ready reg).isSome) :
    ((solveWithRaws Y B indices ready reg).get ok).CalculatedArrays :=
  (selected_all Y B indices ready reg ok).2.2.1

/-- The frame of the selected solution is served over a whole far region.
Source: `04-calculus.tex:663–673,839–855`. -/
theorem selected_frame (ok : (solveWithRaws Y B indices ready reg).isSome) :
    WideFrame (((solveWithRaws Y B indices ready reg).get ok).scalar 0).core :=
  (selected_all Y B indices ready reg ok).2.2.2.1

/-- Every regime of the stored chart, with the unknowns erased, is eventually in the room of the selected solution.
Source: `04-calculus.tex:210–241,663–694,943–953`. -/
theorem selected_cofinal (ok : (solveWithRaws Y B indices ready reg).isSome) :
    RoomCofinal (Y 0).core (((solveWithRaws Y B indices ready reg).get ok).scalar 0).core :=
  (selected_all Y B indices ready reg ok).2.2.2.2

#print axioms selected_raws
#print axioms selected_ready
#print axioms selected_calculated
#print axioms selected_frame
#print axioms selected_cofinal

end Hilbert16.CleanRoom.Stage
