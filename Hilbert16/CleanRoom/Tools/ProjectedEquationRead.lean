import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.WrittenSlot
/-! # The real equation of the regular derivative replacement

The equation slot reads the fresh derivative coordinate minus the
stored old derivative. When the following solve and the zero section
are evaluated, the old derivative is therefore zero at that center.
Source: `05-elimination.tex:710–748,766–780`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U E : Endpoint source}

/-- Read the regular replacement equation at its actual position,
including the real value of the previously stored derivative slot. -/
theorem Earlier.regular_equation_value (h : U.Earlier E) {d a M K : ℕ}
    (read : E.instructions[U.instructions.length]? = some (.absorb (Replacement.regularEquation d a M K)))
    (eqSlot derivSlot : Fin (E.d+1)) (heq : eqSlot.val = d+1) (hderiv : derivSlot.val = d)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots eqSlot).value x = (InputPlace.ordinary a).read (U.inputAt E h x) - (E.slots derivSlot).value x := by
  have writes :=  E.each_write _ _ read (d+1) rfl
  rw [show U.instructions.length = U.path.length from List.length_map _,h.atStep_length] at writes
  obtain ⟨_,_,f,eq,_,_⟩ := writes
  rcases U with ⟨Tag,m',k',n',d',G,c,Y,B,H⟩
  change (.absorb (Replacement.regularEquation d a M K) : Instruction) = .absorb f at eq
  obtain ⟨hd,hn,hm,hk,_⟩ := Instruction.absorb.inj eq
  change d+1 = d'+1 at hd
  change a+2 = n' at hn
  change M = m' at hm
  change K = k' at hk
  obtain rfl := Nat.succ.inj hd
  subst n' M K
  let g := Replacement.regularEquation d a m' k'
  have main := h.stored g read eqSlot heq x hx
  have derivative := h.slot (Fin.last d) derivSlot hderiv x hx
  rw [derivative,main]
  change _ = _
  simp [g,Replacement.regularEquation,PacketFormula.diff,StageHistory.value,PacketFormula.value,PacketFormula.eval,InputPlace.read,Replacement.fresh]
  rw [show Fin.castAdd k' (Fin.last a).castSucc = (⟨a,by omega⟩ : Fin ((a+2)+k')) from Fin.ext (by simp)]
  ring

/-- The selected equation of the actual regular solve is zero at
all real inputs of any later chart. -/
theorem Earlier.solved_single_slot (h : U.Earlier E) {d a : ℕ} {c : Space a} {u : Space 1}
    (read : E.instructions[U.instructions.length]? = some (.solve c u (fun _ : Fin 1 => Fin.last d)))
    (dim : U.d = d) (i : Fin (E.d+1)) (index : i.val = d)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) : (E.slots i).value x = 0 := by
  have zero := h.solved read dim.symm x hx
  let j : Fin (U.d+1) := Fin.cast (congrArg Nat.succ dim.symm) (Fin.last d)
  have same := h.slot j i (by simpa only [j,Fin.val_cast,Fin.val_last] using index) x hx
  rw [same]
  exact congrFun zero 0

#print axioms Earlier.regular_equation_value
#print axioms Earlier.solved_single_slot

end Hilbert16.CleanRoom.Endpoint
