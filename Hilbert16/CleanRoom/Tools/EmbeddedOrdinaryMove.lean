import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
/-! # The retained maps after a matched ordinary move

Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {l l' : ℕ} {c : Space l} {c' : Space l'}
  {M : Move E.b c} {N : Move D.b c'} {old : (M.calculate E.slots).isSome}
  {new : (N.calculate D.slots).isSome}
  {oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point)}
  {newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point)}
  {ordinary : Fin l ↪ Fin l'} {base : ∀ i, c' (ordinary i) = c i}

private theorem move_scalarStores {a d : ℕ} {u : Space a} {v : Space d}
    (move : Move u v) : move.instruction.scalarStores = 0 := by
  cases move <;> rfl

local notation "movedRetention" => p.moved M N old new oldSamples newSamples ordinary base

set_option backward.isDefEq.respectTransparency false in
/-- The actual paired moves use the commuting input projections on
each admitted regime. This includes the immediate zero sections. -/
theorem EmbeddedFreeSteps.moved (steps : p.EmbeddedFreeSteps sub)
    (stage : p.SameStage sub) (passive : p.Passive) (insertion : p.sameInsertion movedRetention)
    (operation : p.step M.instruction N.instruction) : EmbeddedFreeSteps movedRetention sub := by
  let E' := E.afterMove M old oldSamples
  let D' := D.afterMove N new newSamples
  let a : E.Earlier E' := E.history.move_earlier M old oldSamples
  let b : D.Earlier D' := D.history.move_earlier N new newSamples
  have left : E'.path = Position.append E E.path M.instruction (M.input E.k) id := by cases E; rfl
  have right : D'.path = Position.append D D.path N.instruction (N.input D.k) id := by cases D; rfl
  have inputE (path : E.Earlier E') : E.inputAt E' path = M.input E.k :=
    E.history.move_inputAt M old oldSamples path
  have inputD (path : D.Earlier D') : D.inputAt D' path = N.input D.k :=
    D.history.move_inputAt N new newSamples path
  have timeE : E.indexAt E' a = id := E.history.move_indexAt M old oldSamples a
  have timeD : D.indexAt D' b = id := D.history.move_indexAt N new newSamples b
  have maps : p.AdjacentMaps movedRetention := by
    intro oldPath newPath
    rw [inputE oldPath,inputD newPath]
    exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x =>
      p.moved_map M N old new oldSamples newSamples ordinary base passive insertion.2.2.1 operation x
  refine steps.append_nonstore stage (out := movedRetention)
    ⟨insertion.1.symm,insertion.2.1.symm,passive,insertion.2.2.2.symm⟩ rfl (fun _ => rfl)
    a b ?_ ?_ operation (move_scalarStores M) ?_ maps
  · rw [inputE a,timeE]
    exact left
  · rw [inputD b,timeD]
    exact right
  · rw [timeE,timeD]
    intro i
    rfl

#print axioms EmbeddedFreeSteps.moved

end Hilbert16.CleanRoom.Retention
