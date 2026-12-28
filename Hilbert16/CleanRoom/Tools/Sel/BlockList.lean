import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BlockList
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The finite list of stored equation operands, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–269,310–332,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw a s : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {slot : ℕ → ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem blockStoresSel.instructions (stores : R.blockStoresSel fr h W slot pw order accuracy a s []) :
    ∃ fs : ∀ i : Fin s, PacketFormula (E.d + i.val + 1) E.n E.m E.k,
      W.instructions = E.instructions ++ List.ofFn fun i => Instruction.absorb (fs i) := by
  obtain ⟨step, length, all, _⟩ := stores
  choose fs eq using fun i : Fin s => all i.val i.isLt
  have count : W.instructions.length = E.path.length + s := by
    rw [Endpoint.instructions, List.length_map, length]
  refine ⟨fs, ?_⟩
  have tail : W.instructions.drop E.path.length =
      List.ofFn fun i => Instruction.absorb (fs i) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < s
    · rw [List.getElem?_drop, List.getElem?_ofFn, dite_eq_left hi]
      exact eq ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by rw [List.length_drop, count]; omega),
        List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
  rw [← step.instructions_eq, ← tail, List.take_append_drop]

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.blockStoresSel.instructions
