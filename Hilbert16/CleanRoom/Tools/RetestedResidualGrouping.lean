import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.PromotionFreeInsertionBlock
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestedFreeRecordLayout
import Hilbert16.Retest.PrefixSupport
/-! # The retained residual positions of grouped free retests

The residual of an earlier promotion belongs to the old inputs
of the further retest. Use its retained position in the grouped
change. Its new position is disjoint from the newly inserted
free input. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:233–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The promoted residual is the same retained input. Its free
position is read from the insertion, and its ordinary index is
unchanged when no ordinary input was inserted. -/
def RetestedResidual {m k M K : ℕ} (f : Fin k ↪o Fin K) : Change m k → Change M K → Prop
  | .promotion _ _ p _, .promotion _ _ q _ =>
    match p.residual, q.residual with
    | .bounded i, .bounded j => i.val = j.val
    | .free i, .free j => f i = j
    | _, _ => False
  | .promotion .., _ | _, .promotion .. => False
  | _, _ => True

/-- The free residual of every promotion belongs to the retained
positions of the original block. -/
theorem RetestedResidual.free_in_range {m k M K : ℕ} {f : Fin k ↪o Fin K}
    {c : Change m k} {d : Change M K} (h : RetestedResidual f c d)
    {l : ℕ} {b : Space l} {q : Promotion l M K} {v j} (eq : d = .promotion v b q j)
    {i : Fin K} (residue : q.residual = .free i) : i ∈ range f := by
  subst d
  cases c <;> try exact False.elim h
  case promotion d b p v =>
    simp only [RetestedResidual,residue] at h
    cases hp : p.residual with
    | bounded a => simp only [hp] at h
    | free a => exact ⟨a,by simpa only [hp] using h⟩

/-- The selected grouped promotion has the original signed
affine remainder at the retained residual position. -/
def RetestedPromotionParameters {m k M K : ℕ} (f : Fin k ↪o Fin K) :
    Change m k → Change M K → Prop
  | .promotion _ _ p _, .promotion _ _ q _ => p.retains q f
  | .promotion .., _ | _, .promotion .. => False
  | _, _ => True

set_option backward.isDefEq.respectTransparency false in
/-- Read the grouped promotion using the same residual coordinate in
the insertion and the actual matched store and solve. -/
theorem Change.replay_free_insertion_with_parameters {m k M K : ℕ} (f : Fin k ↪o Fin K)
    (c : Change m k) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) c.instructions js) :
    ∃ d : Change M K, d.instructions = js ∧ FreeRetestedChange source c d ∧
        RetestedResidual f c d ∧ RetestedPromotionParameters f c d := by
  have other (c : Change m k) (nonpromotion : ∀ {l : ℕ} (d : ℕ) (b : Space l) (q : Promotion l m k) v,
      c ≠ .promotion d b q v)
      (matched : List.Forall₂ (LiftedInstruction source 0 M K) c.instructions js) :
      ∃ d : Change M K, d.instructions = js ∧ FreeRetestedChange source c d ∧
        RetestedResidual f c d ∧ RetestedPromotionParameters f c d := by
    obtain ⟨d,eq,paired⟩ := c.replay_free_insertion js matched
    have kept : RetestedResidual f c d ∧ RetestedPromotionParameters f c d := by
      cases c with
      | promotion d b p v => exact (nonpromotion d b p v rfl).elim
      | _ =>
        cases d <;> first | exact ⟨True.intro,True.intro⟩ | exact Bool.noConfusion (show false = true from paired.2.2.1)
    exact ⟨d,eq,paired,kept⟩
  cases c with
  | @promotion l d b p v =>
    obtain ⟨q,w,eq,sign,constant,o,positions,remainder⟩ := Change.replay_free_promotion_with_parameters b p v js matched
    let residual : Residual (0+l) K := match p.residual with
      | .bounded i => .bounded (Fin.cast (Nat.zero_add _).symm i)
      | .free i => .free (f i)
    let q' : Promotion (0+l) M K := { q with residual := residual }
    let change' := Change.promotion d (Fin.append (0 : Space 0) b) q' w
    have instruction : change'.instructions = js := eq.symm
    refine ⟨change',instruction,⟨instruction.symm ▸ matched,rfl,rfl,Iff.rfl,Or.inr rfl⟩,?_,?_⟩
    · cases hp : p.residual <;> simp [RetestedResidual,change',q',residual,hp]
    · change p.retains q' f
      refine ⟨sign.symm,constant.symm,o,?_,?_,?_,?_⟩
      · intro i
        simpa only [Nat.zero_add,Nat.sub_self] using positions i
      · intro i
        change q.remainder (o i) = p.remainder i
        rw [remainder,PacketFormula.pad_apply]
      · intro j fresh
        change q.remainder j = 0
        rw [remainder,PacketFormula.pad_zero o _ _ fresh]
      · cases hp : p.residual with
        | bounded i =>
          simp only [hp,q',residual]
          apply Fin.ext
          exact positions _
        | free i =>
          simp only [hp,q',residual]
  | _ => exact other _ (fun _ _ _ _ h => by cases h) matched

/-- Group the matched promotion with its prescribed independent
residual. -/
theorem Change.replay_free_insertion_with_residual {m k M K : ℕ} (f : Fin k ↪o Fin K)
    (c : Change m k) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source 0 M K) c.instructions js) :
    ∃ d : Change M K, d.instructions = js ∧ FreeRetestedChange source c d ∧ RetestedResidual f c d := by
  obtain ⟨d,eq,paired,residual,_⟩ := c.replay_free_insertion_with_parameters f js matched
  exact ⟨d,eq,paired,residual⟩

#print axioms Change.replay_free_insertion_with_parameters
#print axioms RetestedResidual.free_in_range
#print axioms Change.replay_free_insertion_with_residual

end Hilbert16.CleanRoom
