import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.FreshStageMove
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Tools.StageCommonAlongSteps
import Hilbert16.CleanRoom.Transport
/-! # Replaying corresponding ordinary moves with their selected clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- An operation on freshly recalculated fields may first need a
selection to enter its actual domain. The structural operation
itself is unchanged. -/
def ComparedStepWithSelection (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ) (W : PacketRegimeWitness V.field.core)
    (W₀ : PacketRegimeWitness U.field.core) (read : W₀.point = U.inputAt V h ∘ W.point) (U' : Endpoint source),
    ComparedFieldsAt U U' W₀.point (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      ComparedFieldsAt V V' (W.point ∘ v) (t ∘ v) ∧
      (∃ prefixSteps : List Instruction, (∀ j ∈ prefixSteps, j = .select) ∧
        V'.instructions = U'.instructions ++ prefixSteps ++ [i]) ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = v

/-- A corresponding step without a preceding domain selection is a
particular case of selected corresponding replay. -/
theorem ComparedStep.withSelection {U V : Endpoint source} {i : Instruction} (step : ComparedStep U V i) :
    ComparedStepWithSelection U V i := by
  intro h t W W₀ read U' ref
  obtain ⟨V',g,v,hv,output,list,map,tick⟩ := step h t W W₀ read U' ref
  exact ⟨V',g,v,hv,output,⟨[],by simp,by simpa using list⟩,map,tick⟩

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d l : ℕ} {G : FlagSignature M K} {c : Space N} {c' : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the fresh completed reference start the actual new ordinary
move uses the same instruction and input map. The prescribed output
regime is recovered by the new calculation on a shared selected clock. -/
theorem compared_move (H : StageHistory source Y B) (calculus : Packages.FormulaPacketClosure source)
    (move : Move c c') (ok : (move.calculate Y).isSome)
    (points : RegimeAt (move.slots Y ok 0).core (move.sample K B.point)) :
    Endpoint.ComparedStepWithSelection H.endpoint (H.move move ok points).endpoint move.instruction := by
  intro h t W W₀ read U' replay
  obtain ⟨Tag',Z,B',H',rfl,free,readPoints,clock,common⟩ := replay
  let E := H.move move ok points
  have pEq : B'.point = move.input K ∘ W.point := by
    rw [readPoints,read,H.move_inputAt move ok points h]
  obtain ⟨s,hs,move',ok',along,instr,maps,pointRead⟩ :=
    H'.move_on_completed_points calculus move W.point W.ordinary_converges pEq
  let S := H'.subsequence s hs
  let E' := S.move move' ok' along
  let g₁ := H'.subsequence_earlier s hs
  let g₂ := S.move_earlier move' ok' along
  let g := g₁.trans g₂
  have tick : H'.endpoint.indexAt E'.endpoint g = s := by
    rw [Endpoint.indexAt_trans g₁ g₂,H'.subsequence_indexAt s hs g₁,S.move_indexAt move' ok' along g₂]
    rfl
  have map : HEq (H'.endpoint.inputAt E'.endpoint g) (H.endpoint.inputAt E.endpoint h) := by
    rw [Endpoint.inputAt_trans g₁ g₂,H'.subsequence_inputAt s hs g₁,S.move_inputAt move' ok' along g₂,
      H.move_inputAt move ok points h,Function.id_comp,maps]
    rfl
  have ref : E.endpoint.ComparedFieldsAt E'.endpoint (W.point ∘ s) (t ∘ s) := by
    refine ⟨Tag',move'.slots Z ok',along.choose,E',rfl,free,pointRead,?_ ,?_⟩
    · exact Endpoint.selected_step_clock h g t s clock tick
    · exact H.move_common_along S common move move' ok ok' points along maps.symm
  refine ⟨E'.endpoint,g,s,hs,ref,⟨[.select],by simp,?_⟩,map,tick⟩
  rw [S.move_instructions move' ok' along,H'.subsequence_instructions s hs,instr]

#print axioms compared_move

end StageHistory
end Hilbert16.CleanRoom
