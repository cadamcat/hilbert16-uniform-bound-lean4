import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RetestedLogUnit
import Hilbert16.CleanRoom.Tools.RetestedPromotionBlock
import Hilbert16.CleanRoom.Tools.RetestedPromotionInstructions
import Hilbert16.FlagSequences.ExponentTransport
/-! # A promotion retested with unchanged ordinary arity

If the next insertion adds only free inputs, the exact retained
promotion still has the original full ordinary argument list.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–115,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination PacketFormula PacketFormula.RetestedLogUnit

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem RetestedLogUnit.reindex_original_same_size {n N : ℕ}
    (o : Fin n ↪ Fin N) (size : N=n) (indices : ∀ i, (o i).val = i.val) (c : ℝ) (a : Space n) :
    (original c a).reindex o = original c (pad o a) := by
  subst N
  have same : o = Function.Embedding.refl (Fin n) := Function.Embedding.ext fun i => Fin.ext (indices i)
  subst o
  have padded : pad (Function.Embedding.refl (Fin n)) a = a :=
    funext fun i => pad_apply (Function.Embedding.refl (Fin n)) a i
  rw [padded]
  rfl

/-- The stores and solve of a promotion with no extra ordinary
argument can be grouped by the original promotion constructor. -/
theorem Change.replay_free_promotion_with_parameters {d n m k M K : ℕ}
    (b : Space n) (p : Promotion n m k) (c : Option (PacketFormula d (n+1) m k)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) (Replacement.promotion d b p c) js) :
    ∃ (q : Promotion (0+n) M K) (v : Option (PacketFormula d ((0+n)+1) M K)),
      js = (Change.promotion d (Fin.append (0 : Space 0) b) q v).instructions ∧
      q.sign = p.sign ∧ q.constant = p.constant ∧
      ∃ (o : Fin (n+1) ↪ Fin ((0+n)+1)), (∀ i, (o i).val = i.val) ∧
        q.remainder = pad o p.remainder := by
  let u := RetestedLogUnit.original p.constant p.remainder
  have buf : List.Forall₂ (LiftedInstruction source 0 M K) (Replacement.promotionOn d b p u c) js := by
    rw [show u = RetestedLogUnit.original p.constant p.remainder from rfl,Replacement.promotionOn_original]
    exact matched
  obtain ⟨o,f,z,q,shift,exp,sg,constant,read,remainder,slot,formula⟩ :=
    LiftedInstruction.promotion_block b p u (RetestedLogUnit.original_remainder _ _) rfl c js buf
  have same : u.reindex o = RetestedLogUnit.original q.constant q.remainder := by
    have ordinary : (0+n)+1 = n+1 := by omega
    have idxs (i : Fin (n+1)) : (o i).val = i.val := (shift i).trans (Nat.zero_add _)
    have first := RetestedLogUnit.reindex_original_same_size o ordinary idxs p.constant p.remainder
    have const : q.constant = p.constant := constant
    exact first.trans (congrArg₂ RetestedLogUnit.original const.symm remainder.symm)
  rw [same,Replacement.promotionOn_original] at formula
  exact ⟨q,_,formula,sg,constant,o,fun i => (shift i).trans (Nat.zero_add _),remainder⟩

/-- The literal stores and solve of the promotion keep the
ordinary argument count when only free inputs are inserted. -/
theorem Change.replay_promotion_without_ordinary_insertion {d n m k M K : ℕ}
    (b : Space n) (p : Promotion n m k) (c : Option (PacketFormula d (n+1) m k)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) (Replacement.promotion d b p c) js) :
    ∃ (q : Promotion (0+n) M K) (v : Option (PacketFormula d ((0+n)+1) M K)),
      js = (Change.promotion d (Fin.append (0 : Space 0) b) q v).instructions := by
  obtain ⟨q,v,eq,_,_,_,_⟩ := Change.replay_free_promotion_with_parameters b p c js matched
  exact ⟨q,v,eq⟩

#print axioms Change.replay_free_promotion_with_parameters
#print axioms Change.replay_promotion_without_ordinary_insertion

end Hilbert16.CleanRoom
