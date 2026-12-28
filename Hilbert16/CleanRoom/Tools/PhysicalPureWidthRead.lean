import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalWidthEquationRead
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.CleanRoom.WrittenSlot
/-! # Exact readings of a pure width stored after scalar formation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I U E : Endpoint source}

/-- The pure width expression stored at any later actual station
reads the original monomial on the original input map. In particular
any intervening scalar stores and changes of ordinary coordinates do
not create new width factors. -/
theorem Earlier.pure_width_read (before : I.Earlier U) (after : U.Earlier E)
    {d N : ℕ} (w : StageWidth I) (unit : w.unit = .const 1)
    (read : E.instructions[U.instructions.length]? = some (.absorb
      (PacketFormula.mul (PacketFormula.const 1) (.monomial w.exponent) : PacketFormula d N I.m I.k)))
    (j : Fin (E.d+1)) (hj : j.val = d) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots j).value x = w.current I (I.inputAt E (before.trans after) x) := by
  have act := E.each_write _ _ read
  rw [show U.instructions.length = U.path.length from List.length_map _,after.atStep_length] at act
  obtain ⟨hd,_,f,eq,_,_,_⟩ := act d rfl
  obtain ⟨count,hn,hm,hk,hf⟩ := Instruction.absorb.inj eq
  rcases U with ⟨Tag,NUm,NUk,NU,dU,G,c,Y,B,H⟩
  change d = dU+1 at hd
  change N = NU at hn
  change I.m = NUm at hm
  change I.k = NUk at hk
  have hj' : j.val = dU+1 := hj.trans hd
  clear hj
  subst d N NUm NUk
  obtain rfl : (PacketFormula.mul (PacketFormula.const 1) (.monomial w.exponent) :
      PacketFormula (dU+1) NU I.m I.k) = f := eq_of_heq hf
  rw [after.stored _ read j hj' x hx,Width.current_product,unit,Endpoint.inputAt_trans before after,Function.comp_apply]
  simp only [StageHistory.value,PacketFormula.value,PacketFormula.eval,one_mul]
  rw [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
  simpa only [Fin.cast_refl,Function.comp_id,monomialValue,Endpoint.field] using
    (before.read_monomial rfl w.exponent _ (after.inside x hx)).symm

#print axioms Earlier.pure_width_read

end Hilbert16.CleanRoom.Endpoint
