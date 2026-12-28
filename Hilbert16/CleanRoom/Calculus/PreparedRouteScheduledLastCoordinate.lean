import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCoordinateLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCoordinateOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExplicitCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReorder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # The transverse argument as the last independent variable -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}

private theorem to_last {n : ℕ} (a : Fin n) (first : a.val = 0) :
    ∃ σ : Equiv.Perm (Fin n), (σ a).val + 1 = n ∧
      ∀ i, i ≠ a → (σ i).val + 1 = i.val := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have zero : a = 0 := Fin.ext first
    subst a
    let σ := (finRotate (n+1)).symm
    have last : σ 0 = Fin.last n := (Equiv.symm_apply_eq _).mpr (finRotate_last (n := n)).symm
    refine ⟨σ, by rw [last, Fin.val_last], ?_⟩
    intro i hi
    have ne : σ i ≠ Fin.last n := fun h => hi (σ.injective (h.trans last.symm))
    have step := coe_finRotate_of_ne_last ne
    rw [show finRotate (n+1) (σ i) = i from (finRotate (n+1)).apply_symm_apply i] at step
    exact step.symm

/-- Move the independent transverse argument to the end, preserving
the order of all other inputs. Both the equation on the product and
the calibrated readings at the selected points are exact.
Source: `05-elimination.tex:233–245,264–281,345–352`. -/
theorem ScheduledCoordinateOpening.last_coordinate (U : ScheduledCoordinateOpening D w) :
    let E := U.solved.result
    let i := U.solved.slot (U.retest.paired.slot w)
    ∃ (σ : Equiv.Perm (Fin E.n))
      (Z : Fin (E.d + 1) → RealPacketField E.Tag E.F E.n (E.b ∘ σ.symm))
      (M : AnchoredPacketMap E.field E.anchors (Z 0))
      (J : ScheduledPreparedChain source E.oldFree Z M.anchors),
      M.subsequence = id ∧ J.initial = E.chain.initial ∧ J.index = D.chain.index ∘ U.selected ∧
      J.endpoint.GraphRecipe ∧ (D.chain.Through → J.Through) ∧
      (E.chain.FixedFreeAlong id → J.FixedFreeAlong id) ∧ (D.NoCut → J.endpoint.NoCut) ∧
      (D.NoCut → J.endpoint.SendsBalls E M.map id) ∧
      PlainExtension E J.endpoint M.map id strictMono_id ∧
      (∀ j, M.oldNode j = j) ∧ (∀ j, M.oldFree j = j) ∧
      (∀ x j, M.map x (Fin.castAdd E.k j) = x (Fin.castAdd E.k (σ j))) ∧
      (∀ x, J.rootMap.map x = E.chain.rootMap.map (M.map x)) ∧
      (∀ j, ∀ x ∈ (Z 0).core.realDomain, (Z j).value x = (E.slots j).value (M.map x)) ∧
      (σ U.solved.axis).val + 1 = E.n ∧ (∀ j, j ≠ U.solved.axis → (σ j).val + 1 = j.val) ∧
      ScheduledTransverse J.endpoint i ∧
      (∀ x ∈ (Z 0).core.realDomain, (Z i).value x = x (Fin.castAdd E.k (σ U.solved.axis))) ∧
      ∀ a, (Z i).value (M.anchors.point a) = scheduledSamples D w (U.selected a) := by
  intro E i
  obtain ⟨σ, last, shift⟩ := to_last U.solved.axis (U.solved.axis_val.trans U.first)
  obtain ⟨Z, M, J, clock, init, index, graph, through, fixed, uncut, ⟨instr, pos⟩, plain, nodes,
      frees, arg, root, reads⟩ := E.reorder σ U.solved.graph
  have eq (x) (hx : x ∈ (Z 0).core.realDomain) :
      (Z i).value x = x (Fin.castAdd E.k (σ U.solved.axis)) := by
    have old := M.admissible x hx
    refine (reads i x hx).trans ((U.solved.reads _ _ old).trans ?_)
    exact (U.solved.equation _ old).trans (arg x _)
  have center : (E.b ∘ σ.symm) (σ U.solved.axis) = 0 := by
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact U.solved.centered
  refine ⟨σ, Z, M, J, clock, init, index.trans U.index, graph, through ∘ U.through, fixed,
    uncut ∘ U.uncut, ?_, plain, nodes, frees, arg, root, reads, last, shift,
    ScheduledTransverse.of_coordinate _ last center eq, eq, ?_⟩
  · intro old
    exact J.suffix_balls (uncut (U.uncut old)) ⟨E, instr, M.map, id, strictMono_id⟩ pos
  · intro a
    refine (eq _ (M.anchors.admissible a)).trans ((arg _ U.solved.axis).symm.trans ?_)
    rw [M.exact_hit, clock]
    exact U.coordinate a

#print axioms ScheduledCoordinateOpening.last_coordinate

end Hilbert16.CleanRoom.Route
