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
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedEquationRead
import Hilbert16.CleanRoom.WrittenSlot
/-! # The real equation stored at a promoted transverse variable

The promotion equation reads the actual ordinary transverse input
minus the signed stored width. Its subsequent solve forces that
expression to vanish on the real regime of every later chart.
Source: `05-elimination.tex:103–135,334–381,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U E : Endpoint source}

/-- Read the actual stored signed width equation at its own position
of the chronological calculation. -/
theorem Earlier.promotion_equation_value (h : U.Earlier E) {d a M K : ℕ} (sign : Bool)
    (read : E.instructions[U.instructions.length]? = some (.absorb (Replacement.promotionEquation d a M K sign)))
    (eqSlot widthSlot : Fin (E.d+1)) (heq : eqSlot.val = d+1) (hwidth : widthSlot.val = d)
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots eqSlot).value x = (InputPlace.ordinary a).read (U.inputAt E h x) -
      lateralSign sign * (E.slots widthSlot).value x := by
  have writes := E.each_write _ _ read (d+1) rfl
  rw [show U.instructions.length = U.path.length from List.length_map _,h.atStep_length] at writes
  obtain ⟨_,_,f,eq,_,_⟩ := writes
  rcases U with ⟨Tag,m',k',n',d',G,c,Y,B,H⟩
  change (.absorb (Replacement.promotionEquation d a M K sign) : Instruction) = .absorb f at eq
  obtain ⟨hd,hn,hm,hk,_⟩ := Instruction.absorb.inj eq
  change d+1 = d'+1 at hd
  change a+1 = n' at hn
  change M = m' at hm
  change K = k' at hk
  obtain rfl := Nat.succ.inj hd
  subst n' M K
  let g := Replacement.promotionEquation d a m' k' sign
  have main := h.stored g read eqSlot heq x hx
  have previous := h.slot (Fin.last d) widthSlot hwidth x hx
  rw [previous,main]
  simp [g,Replacement.promotionEquation,PacketFormula.diff,StageHistory.value,PacketFormula.value,PacketFormula.eval,InputPlace.read]
  rw [show Fin.castAdd k' (Fin.last a) = (⟨a,by omega⟩ : Fin ((a+1)+k')) from Fin.ext (by simp)]
  ring

#print axioms Earlier.promotion_equation_value

end Hilbert16.CleanRoom.Endpoint
