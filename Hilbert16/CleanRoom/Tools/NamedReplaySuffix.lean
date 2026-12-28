import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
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
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
/-! # Replaying the finite continuation of a named history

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
/-- From a specified reached comparison, replay the entire continuation
in its actual order. Each earlier reference is read through the real
index maps of the later operations, including the tail of every store.
A closed pairing of the given comparison passes to the final one. -/
theorem replay_named_suffix_closed (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (first : D.first = J)
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u)
    (g : Retention E.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E) g v u) :
    p.ClosedAdvance E J (I.indexAt E past ∘ v) v u := by
  let Claims (V : Endpoint source) :=
    ∀ (atV : I.Earlier V) (v : ℕ → ℕ), StrictMono v → p.NamedReplayData J (I.indexAt V atV ∘ v) u →
      ∀ (g : Retention V.first J), p.sameInsertion g → FloorPlan.correctedAt (V := V) g v u →
        p.ClosedAdvance V J (I.indexAt V atV ∘ v) v u
  have begin : Claims I := by
    intro h r _ known _ _ _
    have same : I.indexAt I h = id := Endpoint.indexAt_refl h
    rw [same,Function.id_comp] at known ⊢
    exact D.reached _ ⟨p,id,⟨HEq.rfl,HEq.rfl,known.passive,rfl⟩,known,
      ⟨Or.inl rfl,Endpoint.indexAt_refl _⟩,fun _ c => c,fun _ c => c⟩
  have advance {U V : Endpoint source} {i : Instruction} (atU : I.Earlier U) (next : U.Earlier V)
      (step : ActualStep U V i) (previous : Claims U) : Claims V := by
    intro atV r hr known g' place corrections
    rw [show atV = atU.trans next from Subsingleton.elim _ _] at known ⊢
    let tick := U.indexAt V next
    have hTick : StrictMono tick := Endpoint.indexAt_strictMono next
    let left : Retention U.first J := next.first_eq.symm ▸ g'
    have leftPlace := (Retention.sameInsertion_transport_first next.first_eq.symm g' p).mpr place
    have reference := Endpoint.indexAt_trans atU next
    have earlier : p.NamedReplayData J (I.indexAt U atU ∘ (tick ∘ r)) u := by
      rw [reference] at known
      exact known
    apply Reached.elim (previous atU (tick ∘ r) (hTick.comp hr) earlier left leftPlace
      (FloorPlan.correctedAt_prefix next g' corrections))
    rintro W ⟨q,a,sameQ,dataQ,⟨front,time⟩,closedQ⟩
    have hA : StrictMono a := time ▸ Endpoint.indexAt_strictMono front
    have firstQ : W.first = J := front.first_eq.symm.trans first
    have placeQ : q.sameInsertion g' := Retention.sameInsertion_trans sameQ place
    apply Reached.elim (step.replay_named_closed calculus arrays next q (hr.comp hA) dataQ
      firstQ g' placeQ corrections)
    rintro Z ⟨out,c,sameOut,dataOut,⟨tail,endTime⟩,closedOut⟩
    have both : D.indexAt Z (front.trans tail) = a ∘ c := by
      rw [Endpoint.indexAt_trans front tail,time,endTime]
    refine Z.reached _ ⟨out,a ∘ c,Retention.sameInsertion_trans sameOut sameQ,dataOut,
      ⟨front.trans tail,both⟩,fun strict c₀ => closedOut.1 strict (closedQ.1 strict ?_),
      fun strict c₀ => closedOut.2 strict (closedQ.2 strict ?_)⟩
    · rw [reference] at c₀
      exact c₀
    · rw [reference] at c₀
      exact c₀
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
      exact advance atU next real (ih bound.le)
  let gap := E.path.length - I.path.length
  have le : I.path.length ≤ E.path.length := by
    rcases past with rfl | ⟨p,hp,rfl⟩
    · rfl
    · exact (E.ordered.length_before hp).le
  have size : I.path.length+gap = E.path.length := Nat.add_sub_of_le le
  have full := path gap size.le
  have atEnd : E.atStep (I.path.length+gap) = E := by rw [size,E.atStep_length]
  rw [atEnd] at full
  exact full past v hv data g inserted corrected

/-- From a specified reached comparison, replay the entire continuation
in its actual order. Each earlier reference is read through the real
index maps of the later operations, including the tail of every store. -/
theorem replay_named_suffix (past : I.Earlier E) (p : Retention I D)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (first : D.first = J)
    (data : p.NamedReplayData J (I.indexAt E past ∘ v) u)
    (g : Retention E.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E) g v u) : p.NamedAdvance E J v u :=
  (past.replay_named_suffix_closed p calculus arrays hv first data g inserted corrected).named

#print axioms replay_named_suffix_closed
#print axioms replay_named_suffix

end Hilbert16.CleanRoom.Endpoint.Earlier
