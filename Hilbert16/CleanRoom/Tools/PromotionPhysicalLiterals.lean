import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RecursionCenter
/-! # The factors of an actual normalized derivative prefix

The first store divides by the original leading monomial.
The derivative-center polynomial, the regular solve, and the final
selection and correction introduce no other literal monomial.
Source: `05-elimination.tex:264–281,710–748,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {d n m k : ℕ} (f : PacketFormula d n m k)

theorem literalExponents_deriv_iterate (z : Fin n) (p : ℕ) :
    (((PacketFormula.deriv z)^[p]) f).literalExponents = f.literalExponents := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply',literalExponents,ih]

theorem literalExponents_pow_empty (empty : f.literalExponents = []) (p : ℕ) :
    (f.pow p).literalExponents = [] := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [pow,literalExponents,ih,empty,List.nil_append]

theorem literalExponents_centerSum_empty (empty : f.literalExponents = []) (z : Fin n) (p l q : ℕ) :
    (f.centerSum z p l q).literalExponents = [] := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [centerSum,literalExponents,ih,List.nil_append]
    apply literalExponents_pow_empty
    rw [literalExponents_deriv_iterate,empty]

end PacketFormula

namespace InductionCases

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y W U : Endpoint source} {i : Fin (X.d+1)} {p l a : ℕ} {z : Fin Y.n}

/-- Read the sole literal divisor from the three actual parts of
the physical regular prefix. -/
theorem physical_prefix_literals (C : Segment X X U) (axisH : axis X i p Y z)
    (b : Space a) (guess : Space 1)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (physical : U.instructions = W.instructions ++ [.select,.select,.adjust]) :
    ∃ nz : ¬ (X.slots i).core.tree.array.IsZero,
      C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] := by
  obtain ⟨prior,_,_,_,nz,c,L,normalize⟩ := axisH
  refine ⟨nz,?_⟩
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k := .base (Fin.last Y.d)
  let operand : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  have split : C.changes.flatMap Change.instructions =
      [.absorb (X.division i nz),.affine X.b c L] ++
      [.absorb (f.centerSum z p l (p-1))] ++ Replacement.regular b guess 0 operand ++ [.select,.select,.adjust] := by
    apply List.append_cancel_left (as := X.instructions)
    rw [C.expands,physical,stored,normalize]
    simp only [List.append_assoc,f,operand]
  have emptyCenter : (f.centerSum z p l (p-1)).literalExponents = [] :=
    PacketFormula.literalExponents_centerSum_empty f rfl z p l _
  have emptyOperand : operand.literalExponents = [] := by
    rw [show operand = (PacketFormula.deriv (Fin.last a))^[p-1]
      (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k) from rfl,
      PacketFormula.literalExponents_deriv_iterate]
    rfl
  have hm : Y.m = X.m := prior.current.choose
  simp [Segment.literalFactors,split,Instruction.literalExponents,Endpoint.division,
    PacketFormula.literalExponents,Replacement.regular,Replacement.withFresh,Replacement.regularEquation,
    PacketFormula.diff,hm,emptyCenter,emptyOperand]

#print axioms physical_prefix_literals

end InductionCases
end Hilbert16.CleanRoom
