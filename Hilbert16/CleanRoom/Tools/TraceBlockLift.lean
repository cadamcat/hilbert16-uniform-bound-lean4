import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
/-! # A regular block replayed through a running comparison with more names

A replay through a running comparison whose replaying chart holds more scalar
names than the old chart keeps the difference of the name counts along every
operation other than a section: a store adds one name on each side, every other
such operation none. The replayed operations of a regular block are therefore
its passive insertion, one store for each store, read with as many more names,
and the solve, with indices among the raised names: a regular block of the
replaying chart, on the same inserted point.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,302–318`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- An actual instruction pair on a fixed enlarged flag, with an unchanged
first passive block, whose replaying chart holds a fixed number more names. -/
def RaisedInstruction (source : RootCertificate P A) (e M K δ : ℕ) (i j : Instruction) : Prop :=
  ∃ (U V U' V' : Endpoint source) (p : Retention U V),
    p.Passive ∧ V.n-U.n = e ∧ V.m = M ∧ V.k = K ∧
    p.step i j ∧ ActualStep U U' i ∧ ActualStep V V' j ∧ V.d = U.d + δ

variable {source : RootCertificate P A} {e M K δ : ℕ}

private theorem absorb_retype' {d n m k d' n' m' k' : ℕ}
    (f : PacketFormula d n m k) (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k') :
    ∃ f' : PacketFormula d' n' m' k', Instruction.absorb f = Instruction.absorb f' := by
  subst d'
  subst n'
  subst m'
  subst k'
  exact ⟨f,rfl⟩

private theorem solve_retype' {n n' q d d' : ℕ}
    (b : Space n) (r : Space q) (idx : Fin q → Fin (d+1))
    (hn : n = n') (hd : d = d') :
    ∃ (b' : Space n') (idx' : Fin q → Fin (d'+1)), Instruction.solve b r idx = Instruction.solve b' r idx' := by
  subst n'
  subst d'
  exact ⟨b,idx,rfl⟩

/-- A replayed store reads the raised names. -/
theorem RaisedInstruction.absorb {d n m k : ℕ} {f : PacketFormula d n m k} {j : Instruction}
    (h : RaisedInstruction source e M K δ (.absorb f) j) :
    ∃ f' : PacketFormula (d+δ) (e+n) M K, j = .absorb f' := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f₀,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,_,_,_⟩ := Instruction.absorb.inj old
  have count : V.d+1 = d+δ := by omega
  have ord : V.n = e+n := by omega
  obtain ⟨f',eq⟩ := absorb_retype' (p.raise f₀) count ord hm hk
  exact ⟨f',new.trans eq⟩

/-- A replayed passive insertion inserts the same point. -/
theorem RaisedInstruction.passive {q : ℕ} {u : Space q} {j : Instruction}
    (h : RaisedInstruction source e M K δ (.passive u) j) : j = .passive u := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,_⟩ := h
  rcases step with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨q',r,old,new⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  exact new.trans old.symm

/-- A replayed solve solves for the same point, at raised indices. -/
theorem RaisedInstruction.solve {n q d : ℕ} {b : Space n} {u : Space q} {idx : Fin q → Fin (d+1)}
    {j : Instruction} (h : RaisedInstruction source e M K δ (.solve b u idx) j) :
    ∃ (c : Space (e+n)) (idx' : Fin q → Fin (d+δ+1)), j = .solve c u idx' := by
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
  have count : V.d = d+δ := by omega
  obtain ⟨c'',ind,eq⟩ := solve_retype' c' u (p.slot ∘ idx') ord count
  exact ⟨c'',ind,new.trans eq⟩

/-- A trace without sections, from a replaying chart with a fixed number more
names, is a list of instructions on the fixed enlarged flag with as many more
names. -/
theorem Retention.Trace.raised {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.Trace r is js) (δ : ℕ) :
    (∀ i ∈ is, ∀ l, i ≠ .restrict l) → D.d = E.d + δ →
      List.Forall₂ (RaisedInstruction source (D.n - E.n) D.m D.k δ) is js := by
  induction tr with
  | nil => intro _ _; exact .nil
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro noR count
    have size : D₁.n - E₁.n = D.n - E.n := record.2.2.1.2.2.2.symm
    have counts := record.2.1.counts
    have count' : D₁.d = E₁.d + δ := by
      by_cases hab : ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f
      · obtain ⟨d,N,M,K,f,hf⟩ := hab
        have st := record.1
        rw [hf] at st
        obtain ⟨_,_,_,_,hj⟩ := Retention.step_absorb_map st
        have h₁ := actual.names_absorb hf
        have h₂ := record.2.1.names_absorb hj
        omega
      · have hi : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), i ≠ .absorb f :=
          fun d N M K f h => hab ⟨d,N,M,K,f,h⟩
        have hj : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), j ≠ .absorb f := by
          intro d N M K f h
          obtain ⟨_,_,_,_,f',h'⟩ := Retention.step_absorb_of_new record.1 h
          exact hi _ _ _ _ f' h'
        have h₁ := actual.names_other hi
        have h₂ := record.2.1.names_other hj
        omega
    have tail := ih (fun x hx => noR x (List.mem_cons_of_mem _ hx)) count'
    rw [size, counts.1, counts.2] at tail
    exact .cons ⟨E, D, E₁, D₁, p, passive, rfl, rfl, rfl, record.1, actual, record.2.1, count⟩ tail
  | selected _ _ _ _ _ _ _ _ =>
    intro noR _
    exact (noR _ (List.mem_cons.mpr (Or.inl rfl)) _ rfl).elim

/-- The replayed operations of a regular block, on a replaying chart with a
fixed number more names, are a regular block of the replaying chart on the same
inserted point. -/
theorem Change.replay_raised_block {n q s d m k : ℕ} (b : Space n) (u : Space q)
    (fs : ∀ j : Fin s, PacketFormula (d+j.val+1) (n+q) m k)
    (idx : Fin q → Fin (d+s+1)) (js : List Instruction)
    (matched : List.Forall₂ (RaisedInstruction source e M K δ)
      (Replacement.system d b u fs idx) js) :
    ∃ (b' : Space (e+n)) (fs' : ∀ j : Fin s, PacketFormula (d+δ+j.val+1) ((e+n)+q) M K)
      (idx' : Fin q → Fin (d+δ+s+1)), (Change.block (d+δ) b' u fs' idx').instructions = js := by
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
    have oldSolve : RaisedInstruction source e M K δ (.solve b u idx) last := by
      simpa using lastMatch
    obtain ⟨b',idx₀,solve⟩ := oldSolve.solve
    obtain ⟨b'',idx',solve'⟩ := solve_retype' b' u idx₀ rfl (show d+s+δ = d+δ+s by omega)
    have lens : s = stores.length := by simp [stores,len]
    let rel := List.forall₂_iff_get.mp sat
    have store (j : Fin s) : ∃ f' : PacketFormula (d+δ+j.val+1) ((e+n)+q) M K,
        stores[j.val]'(by rw [← lens]; exact j.isLt) = .absorb f' := by
      have pair := rel.2 j.val (by simp) (by rw [← lens]; exact j.isLt)
      have pair' : RaisedInstruction source e M K δ (.absorb (fs j)) stores[j.val] := by
        simpa [stores] using pair
      obtain ⟨f',read⟩ := pair'.absorb
      obtain ⟨f'',eq⟩ := absorb_retype' (d' := d+δ+j.val+1) (n' := (e+n)+q) f' (by omega)
        (Nat.add_assoc e n q).symm rfl rfl
      exact ⟨f'',read.trans eq⟩
    choose fs' read using store
    have eqStores : stores = List.ofFn (fun j => Instruction.absorb (fs' j)) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < s
      · rw [List.getElem?_eq_getElem (by rw [← lens]; exact hi),
          List.getElem?_ofFn]
        simp only [hi, ↓reduceDIte]
        exact congrArg some (read ⟨i,hi⟩)
      · rw [List.getElem?_eq_none (by rw [← lens]; omega),List.getElem?_ofFn]
        simp [hi]
    refine ⟨b'',fs',idx',?_⟩
    simp [Change.instructions,Replacement.system,restEq,eqStores,solve,solve']

#print axioms RaisedInstruction.absorb
#print axioms RaisedInstruction.passive
#print axioms RaisedInstruction.solve
#print axioms Retention.Trace.raised
#print axioms Change.replay_raised_block

end Hilbert16.CleanRoom
