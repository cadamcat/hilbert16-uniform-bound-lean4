import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BoundedCoefficients
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCurveGeometry
/-! # The exact slot of the even sum in the regular coordinate history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z : Endpoint source}

/-- The recorded center is the first actual store following the
normalized directional ancestor. Its slot number persists through
the regular replacement, zero restriction and subsequent selection. -/
theorem projected.center_formula_slot {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) :
    Reached source fun Y => ∃ (z : Fin Y.n) (prior : Y.Earlier Z),
      axis X i p Y z ∧ j.val = Y.d+1 ∧
      Z.instructions[Y.instructions.length]? = some (.absorb
        ((PacketFormula.base (Fin.last Y.d) : Y.Expression).centerSum z p l (p-1))) := by
  obtain ⟨_,_,_,_,_,_,TagY,mY,kY,nY,dY,FY,bY,YY,BY,HY,
    TagW,mW,kW,nW,dW,FW,bW,YW,BW,HW,TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    z,j₀,a,b,u,start,step,pick,axis,center,dim,dimY,slot,slot',steps,sectionSteps,tail,read⟩ := h
  let Y := HY.endpoint
  let f : Y.Expression := (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  obtain ⟨rest,eq,_⟩ := tail
  have stored : Z.instructions[Y.instructions.length]? = some (.absorb f) := by
    rw [eq,sectionSteps,steps]
    simp only [Y,f,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.cons_append,List.nil_append,List.getElem?_cons_zero]
  exact Y.reached _ ⟨z,(start.trans step).trans pick,axis,slot'.trans slot,stored⟩

end Hilbert16.CleanRoom.InductionCases

#print axioms Hilbert16.CleanRoom.InductionCases.projected.center_formula_slot
