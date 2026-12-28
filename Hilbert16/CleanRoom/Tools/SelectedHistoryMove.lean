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
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
/-! # Replaying ordinary moves on selected anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace Move

variable {n l k m d : ℕ} {b : Space n} {c : Space l} {Tag : Type} {F : FlagSignature m k}
  (M : Move b c) (t : ℕ → ℕ) (ht : StrictMono t)

/-- The only sequence in an ordinary move is that of its specified
passive coordinate; it follows the selected clock. -/
def onClock : Move b c := by
  cases M with
  | affine b c L => exact .affine b c L
  | passive b r u hu => exact .passive b r (u ∘ t) (hu.comp ht.tendsto_atTop)
  | «section» => exact .section l

theorem onClock_instruction : (M.onClock t ht).instruction = M.instruction := by cases M <;> rfl

theorem onClock_input : (M.onClock t ht).input k = M.input k := by cases M <;> rfl

theorem onClock_calculate (Y : Fin (d+1) → RealPacketField Tag F n b) :
    ((M.onClock t ht).calculate Y).isSome ↔ (M.calculate Y).isSome := by cases M <;> rfl

theorem onClock_slots (Y : Fin (d+1) → RealPacketField Tag F n b)
    (ok : (M.calculate Y).isSome) (ok' : ((M.onClock t ht).calculate Y).isSome) :
    (M.onClock t ht).slots Y ok' = M.slots Y ok := by cases M <;> rfl

theorem onClock_sample (B : ℕ → Space (n+k)) :
    (M.onClock t ht).sample k (B ∘ t) = M.sample k B ∘ t := by cases M <;> rfl

end Move

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M N K d l : ℕ} {G : FlagSignature M K} {c : Space N} {b' : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The affine, passive, and section moves reuse their actual
calculated fields. The new points are the selected old points. -/
theorem selected_move (H : StageHistory source Y B) (M : Move c b') (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample K B.point)) :
    Endpoint.SelectedStep H.endpoint (H.move M ok points).endpoint M.instruction := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,pointsEq,clock⟩ := replay
  let E := H.move M ok points
  have pEq : B'.point = B.point ∘ t := by
    change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at pointsEq
    rwa [H.move_indexAt M ok points h] at pointsEq
  let M' := M.onClock t ht
  have ok' : (M'.calculate Y).isSome := (M.onClock_calculate t ht Y).mpr ok
  have fields : M'.slots Y ok' = M.slots Y ok := M.onClock_slots t ht Y ok ok'
  have points' : RegimeAt (M'.slots Y ok' 0).core (M'.sample K B'.point) := by
    rw [fields,pEq,M.onClock_sample t ht]
    exact ⟨reindex points.choose t ht,congrArg (· ∘ t) points.choose_spec⟩
  let E' := H'.move M' ok' points'
  let g := H'.move_earlier M' ok' points'
  have gIdx := H'.move_indexAt M' ok' points' g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,?_,?_,gIdx⟩
  · apply selectedFields E E' fields free (t ∘ id)
    · change points'.choose.point = points.choose.point ∘ (t ∘ id)
      rw [points'.choose_spec,points.choose_spec,pEq,M.onClock_sample t ht]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.move_instructions M' ok' points',M.onClock_instruction t ht]
  · rw [H'.move_inputAt M' ok' points' g,H.move_inputAt M ok points h,M.onClock_input t ht]
    rfl

#print axioms Move.onClock_calculate
#print axioms Move.onClock_slots
#print axioms Move.onClock_sample
#print axioms selected_move

end StageHistory
end Hilbert16.CleanRoom
