import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FreeReplayAdvance
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
/-! # Replaying a finite continuation without corrections

A continuation which contains no coordinate correction is replayed in
its actual order from any retained comparison of its start.
Source: `05-elimination.tex:636–659,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I E D J : Endpoint source}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay the entire continuation in its actual order. Each earlier
reference is read through the real index maps of the later operations,
including the tail of every store. -/
theorem replay_free_suffix (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (noAdjust : ∀ c ∈ E.instructions.drop I.path.length, c ≠ .adjust)
    {u v : ℕ → ℕ} (hv : StrictMono v)
    (data : p.FreeReplayData J (I.indexAt E past ∘ v) u) :
    p.FreeAdvance E J v u (E.instructions.drop I.path.length) := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.FreeReplayData J (I.indexAt V atV ∘ v) u →
      p.FreeAdvance V J v u (V.instructions.drop I.path.length)
  have begin : Claims I := by
    intro h r _ known
    have same : I.indexAt I h = id := Endpoint.indexAt_refl h
    rw [same,Function.id_comp] at known
    have none : I.instructions.drop I.path.length = [] :=
      List.drop_of_length_le (by simp [Endpoint.instructions])
    exact D.reached _ ⟨p,id,⟨HEq.rfl,HEq.rfl,known.passive,rfl⟩,known,
      ⟨Or.inl rfl,Endpoint.indexAt_refl _⟩,[],by rw [none]; exact .nil p⟩
  have advance {U V : Endpoint source} {i : Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (step : ActualStep U V i) (noAdj : i ≠ .adjust) (previous : Claims U) : Claims V := by
    intro atV r hr known
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    have earlier : p.FreeReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      have reference := Endpoint.indexAt_trans atU next
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier)
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,js₁,trace₁⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    apply Reached.elim (step.replay_free noAdj calculus arrays next q (hr.comp hA) dataQ)
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,js₂,trace₂⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    have lenU : I.path.length ≤ U.instructions.length := by
      rcases atU with eq | ⟨r,hr,eq⟩
      · subst eq
        simp [Endpoint.instructions]
      · subst eq
        simpa [Endpoint.instructions] using (U.ordered.length_before hr).le
    have drop : V.instructions.drop I.path.length = U.instructions.drop I.path.length ++ [i] := by
      rw [step.instructions,List.drop_append_of_le_length lenU]
    exact Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,⟨front.trans tail,both⟩,
      js₁ ++ js₂,by rw [drop]; exact trace₁.append trace₂⟩
  have path : ∀ j (hj : I.path.length+j ≤ E.path.length),
      Claims (E.atStep (I.path.length+j)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have eq : E.atStep (I.path.length+0) = I := past.atStep_length
      rw [eq]
      exact begin
    | succ j ih =>
      intro hj
      have bound : I.path.length+j < E.path.length := by omega
      have size : I.path.length+j < E.instructions.length := by
        simpa [Endpoint.instructions] using bound
      let i := E.instructions[I.path.length+j]'size
      have read : E.instructions[I.path.length+j]? = some i := List.getElem?_eq_getElem size
      have real := E.each_actual (I.path.length+j) i read
      have next := E.atStep_mono (Nat.le_succ (I.path.length+j)) hj
      have atU : I.Earlier (E.atStep (I.path.length+j)) :=
        past.atStep_after (by simp [Endpoint.instructions]) bound.le
      have noAdj : i ≠ .adjust := by
        apply noAdjust
        have later : (E.instructions.drop I.path.length)[j]? = some i := by
          rw [List.getElem?_drop]
          exact read
        exact List.mem_of_getElem? later
      exact advance atU next real noAdj (ih bound.le)
  let gap := E.path.length - I.path.length
  have le : I.path.length ≤ E.path.length := by
    rcases past with rfl | ⟨p,hp,rfl⟩
    · rfl
    · exact (E.ordered.length_before hp).le
  have size : I.path.length+gap = E.path.length := Nat.add_sub_of_le le
  have full := path gap size.le
  have atEnd : E.atStep (I.path.length+gap) = E := by rw [size,E.atStep_length]
  rw [atEnd] at full
  exact full past v hv data

#print axioms replay_free_suffix

end Hilbert16.CleanRoom.Endpoint.Earlier
