import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionSingleChanges
/-! # Reconstructing the stores and solve of a matched regular block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The actual instruction pair on a fixed enlarged flag, with its
unchanged first passive block. -/
def LiftedInstruction (source : RootCertificate P A) (e M K : ℕ) (i j : Instruction) : Prop :=
  ∃ (U V U' V' : Endpoint source) (p : Retention U V),
    p.Passive ∧ V.n-U.n = e ∧ V.m = M ∧ V.k = K ∧
    p.step i j ∧ ActualStep U U' i ∧ ActualStep V V' j ∧ U.d = V.d

variable {source : RootCertificate P A} {e M K : ℕ}

private theorem absorb_retype {d n m k d' n' m' k' : ℕ}
    (f : PacketFormula d n m k) (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k') :
    ∃ f' : PacketFormula d' n' m' k', Instruction.absorb f = Instruction.absorb f' := by
  subst d'
  subst n'
  subst m'
  subst k'
  exact ⟨f,rfl⟩

private theorem solve_retype {n n' q d d' : ℕ}
    (b : Space n) (r : Space q) (idx : Fin q → Fin (d+1))
    (hn : n = n') (hd : d = d') :
    ∃ (b' : Space n') (idx' : Fin q → Fin (d'+1)), Instruction.solve b r idx = Instruction.solve b' r idx' := by
  subst n'
  subst d'
  exact ⟨b,idx,rfl⟩

theorem LiftedInstruction.absorb {d n m k : ℕ} {f : PacketFormula d n m k} {j : Instruction}
    (h : LiftedInstruction source e M K (.absorb f) j) :
    ∃ f' : PacketFormula d (e+n) M K, j = .absorb f' := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f₀,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,_,_,_⟩ := Instruction.absorb.inj old
  have count : V.d+1 = d := by rw [← names,← hd]
  have ord : V.n = e+n := by omega
  obtain ⟨f',eq⟩ := absorb_retype (p.raise f₀) count ord hm hk
  exact ⟨f',new.trans eq⟩

theorem LiftedInstruction.passive {q : ℕ} {u : Space q} {j : Instruction}
    (h : LiftedInstruction source e M K (.passive u) j) : j = .passive u := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,_⟩ := h
  rcases step with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨q',r,old,new⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  exact new.trans old.symm

theorem LiftedInstruction.solve {n q d : ℕ} {b : Space n} {u : Space q} {idx : Fin q → Fin (d+1)}
    {j : Instruction} (h : LiftedInstruction source e M K (.solve b u idx) j) :
    ∃ (c : Space (e+n)) (idx' : Fin q → Fin (d+1)), j = .solve c u idx' := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨l,l',q',c,c',r,idx',hu,hv,old,new,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hl,hq,hd,_,hr,_⟩ := Instruction.solve.inj old
  subst l
  subst q'
  have eq : r = u := eq_of_heq hr.symm
  subst r
  have ord : l' = e+n := by omega
  have count : V.d = d := by rw [← names,← hd]
  obtain ⟨c'',ind,eq⟩ := solve_retype c' u (p.slot ∘ idx') ord count
  exact ⟨c'',ind,new.trans eq⟩

/-- The stores between a passive insertion and the regular solve have
the corresponding enlarged ordinary arity and the identical slot
counts. Hence the matched list is itself a block change. -/
theorem Change.replay_block {n q s d m k : ℕ} (b : Space n) (u : Space q)
    (fs : ∀ j : Fin s, PacketFormula (d+j.val+1) (n+q) m k)
    (idx : Fin q → Fin (d+s+1)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K)
      (Replacement.system d b u fs idx) js) :
    ∃ c : Change M K, c.Structural ∧ c.instructions = js ∧ c.shape.isSome = true ∧
      ∀ a < e, ∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a) := by
  classical
  unfold Replacement.system at matched
  cases matched with
  | cons hp tail =>
    have pass := hp.passive
    subst_vars
    rename_i head rest
    have length := tail.length_eq
    have len : rest.length = s+1 := by
      simpa using length.symm
    let stores := rest.take s
    have dropLen : (rest.drop s).length = 1 := by simp [List.length_drop,len]
    obtain ⟨last,hLast⟩ := List.length_eq_one_iff.mp dropLen
    have restEq : rest = stores ++ [last] := by
      have h := List.take_append_drop s rest
      rw [hLast] at h
      exact h.symm
    have sat := List.forall₂_take s tail
    have lastMatch := List.forall₂_drop s tail
    rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)] at sat
    rw [hLast,List.drop_append_of_le_length (by simp),List.drop_of_length_le (by simp)] at lastMatch
    have oldSolve : LiftedInstruction source e M K (.solve b u idx) last := by
      simpa using lastMatch
    obtain ⟨b',idx',solve⟩ := oldSolve.solve
    have lens : s = stores.length := by simp [stores,len]
    let rel := List.forall₂_iff_get.mp sat
    have store (j : Fin s) : ∃ f' : PacketFormula (d+j.val+1) ((e+n)+q) M K,
        stores[j.val]'(by rw [← lens]; exact j.isLt) = .absorb f' := by
      have pair := rel.2 j.val (by simp) (by rw [← lens]; exact j.isLt)
      have pair' : LiftedInstruction source e M K (.absorb (fs j)) stores[j.val] := by
        simpa [stores] using pair
      obtain ⟨f',read⟩ := pair'.absorb
      obtain ⟨f'',eq⟩ := absorb_retype f' rfl (Nat.add_assoc e n q).symm rfl rfl
      exact ⟨f'',read.trans eq⟩
    choose fs' read using store
    have eqStores : stores = List.ofFn (fun j => Instruction.absorb (fs' j)) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < s
      · rw [List.getElem?_eq_getElem (by rw [← lens]; exact hi),
          List.getElem?_ofFn]
        simp only [hi,dif_pos]
        exact congrArg some (read ⟨i,hi⟩)
      · rw [List.getElem?_eq_none (by rw [← lens]; omega),List.getElem?_ofFn]
        simp [hi]
    refine ⟨.block d b' u fs' idx',trivial,?_,rfl,?_⟩
    · simp [Change.instructions,Replacement.system,restEq,eqStores,solve]
    · intro a ha sh hsh
      obtain rfl : sh = .block b' u := Option.some.inj hsh.symm
      exact ⟨by change a < e+n; omega,rfl⟩

#print axioms LiftedInstruction.absorb
#print axioms LiftedInstruction.solve
#print axioms Change.replay_block

end Hilbert16.CleanRoom
