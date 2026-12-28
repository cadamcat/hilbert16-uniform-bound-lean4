import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.UnboundedEquationRead
import Hilbert16.CleanRoom.WrittenSlot
/-! # Reading the actual stored thickness equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U E : Endpoint source}

/-- The selected thickness equation at a later point is the old
transverse coordinate minus the stored width power times the new
parameter. Both coordinates are read at the station of the actual
formula calculation. -/
theorem Earlier.width_equation_read (h : U.Earlier E)
    {d a M K power : ℕ}
    (read : E.instructions[U.instructions.length]? = some (.absorb (Replacement.widthEquation d a M K power)))
    (j : Fin (E.d+1)) (hj : j.val = d+1) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots j).value x = (InputPlace.ordinary (a+1)).read (U.inputAt E h x) -
      (E.slots ⟨d,by have := j.isLt; omega⟩).value x ^ power *
        (InputPlace.ordinary a).read (U.inputAt E h x) := by
  have act := E.each_write _ _ read
  rw [show U.instructions.length = U.path.length from List.length_map _,h.atStep_length] at act
  obtain ⟨hd,_,f,eq,_,_,_⟩ := act (d+1) rfl
  obtain ⟨count,hn,hm,hk,hf⟩ := Instruction.absorb.inj eq
  rcases U with ⟨Tag,NUm,NUk,NU,dU,G,c,Y,B,H⟩
  change d+1 = dU+1 at hd
  have hD : dU = d := by omega
  change a+2 = NU at hn
  change M = NUm at hm
  change K = NUk at hk
  subst dU NU NUm NUk
  obtain rfl : Replacement.widthEquation d a M K power = f := eq_of_heq hf
  have old := h.stored _ read j hj x hx
  have base := h.slot (Fin.last d) ⟨d,by have := j.isLt; omega⟩ rfl x hx
  rw [old,base]
  simp only [StageHistory.value,PacketFormula.value,Replacement.widthEquation,PacketFormula.diff,
    PacketFormula.eval,InputPlace.read]
  have lt : a < a+2 := by omega
  have lt' : a+1 < a+2 := by omega
  rw [dif_pos lt,dif_pos lt',show Replacement.fresh a = ⟨a,lt⟩ from Fin.ext rfl,
    show Fin.last (a+1) = ⟨a+1,lt'⟩ from Fin.ext rfl]
  rw [PacketFormula.eval_power]
  simp only [PacketFormula.eval]
  ring

#print axioms Earlier.width_equation_read

end Hilbert16.CleanRoom.Endpoint
