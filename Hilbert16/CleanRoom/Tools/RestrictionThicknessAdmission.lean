import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.Retest.PrefixSupport
/-! # The width at the actual retested store

Admissibility is read at the corresponding stage of the matched
calculation, before the next coordinate change. The stored formula
identifies the width completely. Source: `05-elimination.tex:233–245,792–816`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

private theorem width_heq_of_store {d n m k d' n' m' k' : ℕ}
    (w : Width d n m k) (v : Width d' n' m' k')
    (eq : Instruction.absorb w.formula = .absorb v.formula) : HEq w v := by
  obtain ⟨hd,hn,hm,hk,formula⟩ := Instruction.absorb.inj eq
  subst d' n' m' k'
  obtain ⟨γ,hγ,u⟩ := w
  obtain ⟨η,hη,v⟩ := v
  have same : u = v ∧ γ = η := by
    simpa [Width.formula] using eq_of_heq formula
  obtain ⟨rfl,rfl⟩ := same
  rfl

/-- Read the matching stages and the raised width at their actual
first store. -/
theorem Retention.StageReceipts.matched_width_at_store {p : Retention E D} {skip : ℕ}
    (receipts : p.StageReceipts skip) {a : ℕ} (inside : a < E.path.length)
    (w : StageWidth (E.atStep a))
    {d n m k : ℕ} (v : Width d n m k)
    (old : E.instructions[a]? = some (.absorb w.formula))
    (new : D.instructions[a+skip]? = some (.absorb v.formula)) :
    ∃ (g : Retention (E.atStep a) (D.atStep (a+skip))) (s : ℕ → ℕ),
      g.SameStage s ∧ p.sameInsertion g ∧ HEq (g.raiseWidth w) v := by
  obtain ⟨g,s,i,j,same,insertion,step,_,_,getOld,getNew⟩ := receipts.adjacent_instructions inside
  have eqOld : i = .absorb w.formula := Option.some.inj (getOld.symm.trans old)
  have eqNew : j = .absorb v.formula := Option.some.inj (getNew.symm.trans new)
  subst i j
  rcases step with ⟨f,eq,read⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  have hf : w.formula = f := eq_of_heq (Instruction.absorb.inj eq).2.2.2.2
  subst f
  refine ⟨g,s,same,insertion,width_heq_of_store _ _ ?_⟩
  exact (congrArg Instruction.absorb (g.raise_width_formula w)).symm.trans read.symm

/-- The width in the actual raised store is regular at the matched
stage itself. -/
theorem Retention.StageReceipts.regular_width_at_store {p : Retention E D} {skip : ℕ}
    (receipts : p.StageReceipts skip) {a : ℕ} (inside : a < E.path.length)
    (w : StageWidth (E.atStep a)) (regular : w.Regular (E.atStep a))
    {d n m k : ℕ} (v : Width d n m k)
    (old : E.instructions[a]? = some (.absorb w.formula))
    (new : D.instructions[a+skip]? = some (.absorb v.formula)) :
    ∃ u : StageWidth (D.atStep (a+skip)), HEq u v ∧ u.Regular (D.atStep (a+skip)) := by
  obtain ⟨g,s,same,_,width⟩ := receipts.matched_width_at_store inside w v old new
  exact ⟨g.raiseWidth w,width,same.raise_width_regular w regular⟩

#print axioms Retention.StageReceipts.matched_width_at_store
#print axioms Retention.StageReceipts.adjacent_instructions
#print axioms Retention.StageReceipts.regular_width_at_store

end Hilbert16.CleanRoom
