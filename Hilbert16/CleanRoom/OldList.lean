import Hilbert16.LocalElimination.TestLaws
import Hilbert16.CleanRoom.Store
/-! # A finite old list evaluated once

A finite list of formulas on the independent coordinates is evaluated once, in its order,
from the stored slots of the stage. Every later formula reads the product left by its
predecessors. The stored slots and all results are finally read on the last common product,
so one joint law holds for exactly these cores.
Source: `04-calculus.tex:34–77,210–241,1068–1105`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open PacketFormula

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Evaluate a finite list of formulas once, from the stored slots.
Source: `04-calculus.tex:210–241,1068–1087`. -/
def evaluateList (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)
    (fs : Fin s → PacketFormula (d + 1) n m k) : Option (Arguments (CurrentState.initial Y B) s) :=
  collectCurrent s (fun i => interpretOn Y (fs i)) (CurrentState.initial Y B)

variable {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {fs : Fin s → PacketFormula (d + 1) n m k}

/-- The slot of an entry in the product left by the evaluation. -/
def evaluatedSlot (Z : Arguments (CurrentState.initial Y B) s) :
    Fin (d + 1 + s) → Fin (Z.change.next.count + 1) :=
  Fin.append (fun i : Fin (d + 1) => Z.change.keep i) Z.selected

/-- The stored slots followed by the results of the list, all in the last common product.
Source: `04-calculus.tex:210–241,1068–1087`. -/
def evaluatedList (Z : Arguments (CurrentState.initial Y B) s) (i : Fin (d + 1 + s)) :
    RealPacketField Tag F n b :=
  Z.change.next.field (evaluatedSlot Z i)

end Hilbert16.CleanRoom.Stage
