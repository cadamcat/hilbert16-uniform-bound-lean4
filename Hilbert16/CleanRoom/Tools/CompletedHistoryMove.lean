import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryIdentity
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Transport
/-! # Replaying ordinary moves at completed reference points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace Move

variable {n l k m d : ℕ} {b : Space n} {c : Space l} {Tag : Type} {F : FlagSignature m k}
  (M : Move b c) (x : ℕ → Space (l+k))
  (conv : Tendsto (fun a j => x a (Fin.castAdd k j)) atTop (𝓝 c))

/-- The extra ordinary passive entries are taken directly from the
new output regime. The affine and section moves are unchanged. -/
def atPoints : Move b c := by
  cases M with
  | affine b c L => exact .affine b c L
  | passive b r u hu =>
    refine .passive b r (fun a j => x a (Fin.castAdd k (Fin.natAdd n j))) ?_
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Fin.append_right] using (tendsto_pi_nhds.mp conv (Fin.natAdd n j))
  | «section» => exact .section l

theorem atPoints_instruction : (M.atPoints x conv).instruction = M.instruction := by cases M <;> rfl

theorem atPoints_input : (M.atPoints x conv).input k = M.input k := by cases M <;> rfl

theorem atPoints_calculate (Y : Fin (d+1) → RealPacketField Tag F n b) :
    ((M.atPoints x conv).calculate Y).isSome ↔ (M.calculate Y).isSome := by cases M <;> rfl

theorem atPoints_slots (Y : Fin (d+1) → RealPacketField Tag F n b)
    (ok : (M.calculate Y).isSome) (ok' : ((M.atPoints x conv).calculate Y).isSome) :
    (M.atPoints x conv).slots Y ok' = M.slots Y ok := by cases M <;> rfl

/-- Sample the pullback of a point with the prescribed passive entries:
this gives the original point exactly. -/
theorem atPoints_sample_input : (M.atPoints x conv).sample k (M.input k ∘ x) = x := by
  cases M with
  | affine b c L =>
    funext a
    simpa only [atPoints,sample,input,Function.comp_apply,ContinuousLinearEquiv.symm_symm] using
      affinePacketInput_inverse c b L.symm (x a)
  | passive b r u hu =>
    funext a j
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases <;>
        simp [atPoints,sample,input,passiveInputInsert,passiveInputProjection,passiveInputIndex,coordinateSelector]
    | right j => simp [atPoints,sample,input,passiveInputInsert,passiveInputProjection,passiveInputIndex,coordinateSelector]
  | «section» =>
    funext a j
    induction j using Fin.addCases <;> simp [atPoints,sample,input,insert,remove]

end Move

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M N K d l : ℕ} {G : FlagSignature M K} {c : Space N} {b' : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- Replaying a move at the actual completed pullback uses identical
calculated fields. Its sampled point is exactly the prescribed point
of the output regime. -/
theorem completed_move (H : StageHistory source Y B) (M : Move c b') (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample K B.point)) :
    Endpoint.CompletedStep H.endpoint (H.move M ok points).endpoint M.instruction := by
  intro h t W U' replay
  obtain ⟨B',H',rfl,free,pointsEq,clock⟩ := replay
  let E := H.move M ok points
  let x : ℕ → Space (l+K) := W.point
  have conv : Tendsto (fun a j => x a (Fin.castAdd K j)) atTop (𝓝 b') := W.ordinary_converges
  have pEq : B'.point = M.input K ∘ x := by
    change B'.point = H.endpoint.inputAt E.endpoint h ∘ W.point at pointsEq
    rwa [H.move_inputAt M ok points h] at pointsEq
  let M' := M.atPoints x conv
  have ok' : (M'.calculate Y).isSome := (M.atPoints_calculate x conv Y).mpr ok
  have fields : M'.slots Y ok' = M.slots Y ok := M.atPoints_slots x conv Y ok ok'
  have points' : RegimeAt (M'.slots Y ok' 0).core (M'.sample K B'.point) := by
    rw [fields,pEq,M.atPoints_sample_input x conv]
    exact ⟨W,rfl⟩
  let E' := H'.move M' ok' points'
  let g := H'.move_earlier M' ok' points'
  have gIdx := H'.move_indexAt M' ok' points' g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,?_,?_,gIdx⟩
  · apply fieldsAt E E' fields free (x ∘ id) (t ∘ id)
    · change points'.choose.point = x ∘ id
      rw [points'.choose_spec,pEq,M.atPoints_sample_input x conv]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.move_instructions M' ok' points',M.atPoints_instruction x conv]
  · rw [H'.move_inputAt M' ok' points' g,H.move_inputAt M ok points h]
    change HEq (M'.input K) (M.input K)
    exact heq_of_eq (M.atPoints_input x conv)

#print axioms Move.atPoints_sample_input
#print axioms completed_move

end StageHistory
end Hilbert16.CleanRoom
