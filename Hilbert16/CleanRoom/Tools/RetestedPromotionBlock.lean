import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRegularChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetestedLogUnit
import Hilbert16.CleanRoom.Tools.RetestedPromotionInstructions
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The stores and solve of a matched promotion

The retest reuses the actual affine logarithm with its original
arguments, the signed transverse equation and the last-coordinate
solve. The numerical width uses the zero extension of the old
logarithmic remainder. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:103–115,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {e M K : ℕ}

/-- Read the literal raised formula and all coordinate embeddings from
an actual pair of stores. The insertion leaves all slot numbers fixed. -/
theorem LiftedInstruction.absorb_retained {d N m k : ℕ} {f : PacketFormula d N m k}
    {j : Instruction} (h : LiftedInstruction source e M K (.absorb f) j) :
    ∃ (o : Fin N ↪ Fin (e+N)) (v : Fin k ↪o Fin K) (z : Fin m ↪o Fin M),
      (∀ i, (o i).val = e+i.val) ∧
      j = .absorb (f.map id o v (extendScaleCoefficient z)) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨g,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d = dU+1 at hd
  change N = NU at hn
  change m = MU at hM
  change k = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  have ord : NV = e+N := by omega
  subst NU MU KU MV KV NV
  have count' : dU = dV := names
  subst dV
  subst d
  have eq := eq_of_heq hf
  subst g
  refine ⟨p.ordinary,p.free,p.node,fun i => (pass.1 i).trans (by rw [size]),?_⟩
  have slot : (p.slot : Fin (dU+1) → Fin (dU+1)) = id := funext fun i => p.slot_eq_cast rfl i
  refine new.trans (congrArg Instruction.absorb ?_)
  unfold Retention.raise
  rw [slot]

/-- The selected positive order remains positive in the enlarged flag. -/
private theorem raised_positive {m M : ℕ} (f : Fin m ↪o Fin M) (v : Space m)
    (pos : 0 < exponentOfCoordinates m v) : 0 < exponentOfCoordinates M (extendScaleCoefficient f v) := by
  have h := raiseExponent_strictMono f pos
  change raiseExponentAdd f 0 < raiseExponent f (exponentOfCoordinates m v) at h
  rw [map_zero,raiseExponent,exponentCoordinates_ofCoordinates] at h
  exact h

/-- Reconstruct the retained promotion, including the exact first
store. The new numerical remainder is the padded affine remainder
of that same store, and the same residual input is assigned to it. -/
theorem LiftedInstruction.promotion_block {d n m k : ℕ} (b : Space n) (p : Promotion n m k)
    (u : RetestedLogUnit (n+1)) (hlinear : u.remainder = p.remainder) (hconstant : u.constant = p.constant)
    (c : Option (PacketFormula d (n+1) m k)) (js : List Instruction)
    (h : List.Forall₂ (LiftedInstruction source e M K) (Replacement.promotionOn d b p u c) js) :
    ∃ (o : Fin (n+1) ↪ Fin ((e+n)+1)) (v : Fin k ↪o Fin K) (z : Fin m ↪o Fin M)
      (q : Promotion (e+n) M K),
      (∀ i, (o i).val = e+i.val) ∧ q.exponent = extendScaleCoefficient z p.exponent ∧
      q.sign = p.sign ∧ q.constant = (u.reindex o).constant ∧
      q.remainder = (u.reindex o).remainder ∧ q.remainder = pad o p.remainder ∧
      (match p.residual, q.residual with
       | .bounded i, .bounded j => j.castSucc = o i.castSucc
       | .free i, .free j => j = v i
       | _, _ => False) ∧
      js = Replacement.promotionOn d (Fin.append (0 : Space e) b) q (u.reindex o)
        (c.map (PacketFormula.map id o v (extendScaleCoefficient z))) := by
  change List.Forall₂ _ [_ ,_,_] js at h
  cases h with
  | cons w tail =>
    cases tail with
    | cons a tail =>
      cases tail with
      | cons s done =>
        cases done
        obtain ⟨o,v,z,shift,width⟩ := w.absorb_retained
        obtain ⟨o',v',z',shift',axis⟩ := a.absorb_retained
        let residual : Residual (e+n) K := match p.residual with
          | .bounded i => .bounded ⟨(o i.castSucc).val,by rw [shift]; exact Nat.add_lt_add_left i.isLt e⟩
          | .free i => .free (v i)
        let q : Promotion (e+n) M K := {
          exponent := extendScaleCoefficient z p.exponent
          strict := raised_positive z p.exponent p.strict
          sign := p.sign
          remainder := (u.reindex o).remainder
          constant := p.constant
          residual := residual }
        refine ⟨o,v,z,q,shift,rfl,rfl,hconstant.symm,rfl,?_,?_,?_⟩
        · rw [← hlinear]
          exact u.remainder_reindex o
        · dsimp only [q,residual]
          cases hp : p.residual <;> simp only [hp] <;> rfl
        · have last : o' (Fin.last n) = Fin.last (e+n) := by
            apply Fin.ext
            rw [shift']
            simp only [Fin.val_last]
          have equation := Replacement.promotion_equation_map (d := d) p.sign o' id v'
            (extendScaleCoefficient z') last rfl
          rw [equation] at axis
          have width' := u.width_formula_reindex o id v (extendScaleCoefficient z) p.exponent p.strict q.strict c
          rw [width'] at width
          have solve := s.last_solve b (0 : Space 1)
          rw [width,axis,solve]
          rfl

#print axioms LiftedInstruction.absorb_retained
#print axioms LiftedInstruction.promotion_block

end Hilbert16.CleanRoom
