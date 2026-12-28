import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveProducts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
/-! # Reordering the ordinary inputs of a prepared calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Reordering retains the exact samples, every scale and every
previous field, and reads all the old independent ordinary arguments
in the prescribed order.
Source: `04-calculus.tex:95–109,1121–1133`, `05-elimination.tex:233–269`. -/
theorem reorder (D : ScheduledPreparedEndpoint source) (σ : Equiv.Perm (Fin D.n)) (recipe : D.GraphRecipe) :
    ∃ (Z : Fin (D.d + 1) → RealPacketField D.Tag D.F D.n (D.b ∘ σ.symm))
      (M : AnchoredPacketMap D.field D.anchors (Z 0))
      (J : ScheduledPreparedChain source D.oldFree Z M.anchors),
      M.subsequence = id ∧ J.initial = D.chain.initial ∧ J.index = D.chain.index ∧ J.endpoint.GraphRecipe ∧
      (D.chain.Through → J.Through) ∧ (D.chain.FixedFreeAlong id → J.FixedFreeAlong id) ∧
      (D.NoCut → J.endpoint.NoCut) ∧
      (∃ i, (⟨D, i, M.map, id, strictMono_id⟩ : ScheduledPreparedPosition source (D.n + D.k)) ∈ J.path) ∧
      Route.PlainExtension D J.endpoint M.map id strictMono_id ∧
      (∀ i, M.oldNode i = i) ∧ (∀ i, M.oldFree i = i) ∧
      (∀ x i, M.map x (Fin.castAdd D.k i) = x (Fin.castAdd D.k (σ i))) ∧
      (∀ x, J.rootMap.map x = D.chain.rootMap.map (M.map x)) ∧
      ∀ j, ∀ x ∈ (Z 0).core.realDomain, (Z j).value x = (D.slots j).value (M.map x) := by
  let L := (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv
  have act (x : Space D.n) (i : Fin D.n) : L x i = x (σ i) := by
    simp [L, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  let c := D.b ∘ σ.symm
  have base : L c = D.b := funext fun i => by rw [act]; simp only [c, Function.comp_apply, Equiv.symm_apply_apply]
  let step := Move.ScheduledPreparedMove.affine_of_record (B := D.anchors) (c := c) L
    D.chain.rawReady.2.2.1 D.chain.rawReady.2.2.2 (D.chain.recorded.affine L)
  let move := Move.affine D.b c L
  let J := D.chain.move move step
  have exactHit (a : ℕ) : (step.scalarMap 0).map (step.regime.point a) = D.anchors.point (step.clock a) := by
    have points : step.regime.point = move.sample D.k (D.anchors.point ∘ step.clock) := step.along.choose_spec
    rw [points]
    exact Move.input_sample_affine D.b c L (D.anchors.point ∘ step.clock) a
  let M : AnchoredPacketMap D.field D.anchors (step.slots 0) :=
    ⟨step.scalarMap 0, step.regime, step.clock, step.strict, exactHit⟩
  refine ⟨step.slots, M, J, rfl, rfl, rfl, D.chain.graphRecipe_affine c L step recipe,
    D.chain.through_affine c L step, fun h => h, ?_, ?_, ?_, fun i => rfl, fun i => rfl,
    ?_, fun x => rfl, ?_⟩
  · intro uncut
    simp only [J, move, NoCut, path, ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.allSteps_append]
    exact ⟨uncut, True.intro⟩
  · exact ⟨move.instruction, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · exact Route.PlainExtension.append move.instruction (.empty rfl) rfl
  · intro x i
    change affinePacketInput D.k D.b c L x (Fin.castAdd D.k i) = _
    rw [affinePacketInput_ordinary, affineOrdinaryMap, base, sub_self, zero_add]
    exact act _ i
  · intro j x hx
    exact (step.scalarMap j).actual_pullback x ((step.domains j).symm.subset hx)

#print axioms reorder

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
