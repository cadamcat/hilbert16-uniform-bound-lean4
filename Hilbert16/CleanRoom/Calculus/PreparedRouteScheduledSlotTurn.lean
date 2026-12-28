import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Store
/-! # The actual normalization and the selected affine chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)

def stored := H.absorb (.mul (.base i) (.monomial (-exponentCoordinates m G.exponent)))
  ⟨trivial, trivial⟩ U.read U.positive

def chain := U.stored.move (.affine b (Fin.append (0 : Space n) (0 : Space 1)) U.L) U.turn

def clock := U.read.storedMap.subsequence ∘ U.turn.clock

theorem strict : StrictMono U.clock := U.read.storedMap.strictMono.comp U.turn.strict

theorem initial : U.chain.initial = H.initial := rfl

theorem index : U.chain.index = H.index ∘ U.clock := rfl

theorem graph (old : H.endpoint.GraphRecipe) : U.chain.endpoint.GraphRecipe :=
  U.stored.graphRecipe_affine _ U.L U.turn
    (H.graphRecipe_absorb (.mul (.base i) (.monomial (-exponentCoordinates m G.exponent)))
      ⟨trivial, trivial⟩ U.read U.positive old)

theorem uncut (old : H.endpoint.NoCut) : U.chain.endpoint.NoCut := by
  simp only [chain, stored, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨old, True.intro⟩, True.intro⟩

def input := (U.turn.scalarMap 0).map

theorem hit (a : ℕ) : U.input (U.turn.regime.point a) = B.point (U.clock a) := by
  have points : U.turn.regime.point = (Move.affine b (Fin.append (0 : Space n) (0 : Space 1)) U.L).sample k
      (U.read.storedMap.anchors.point ∘ U.turn.clock) := U.turn.along.choose_spec
  rw [points]
  exact (Move.input_sample_affine b (Fin.append (0 : Space n) (0 : Space 1)) U.L (U.read.storedMap.anchors.point ∘ U.turn.clock) a).trans
    (U.read.storedMap.exact_hit _)

theorem normalized (x : Space (n+1+k)) (hx : x ∈ (U.turn.slots 0).core.realDomain) :
    (U.turn.slots (Fin.last (d+1))).value x =
      (Y i).value (U.input x) / (Y 0).monomial G.exponent (U.input x) := by
  have inside := (U.turn.scalarMap 0).admissible _ hx
  have slot := (U.turn.scalarMap (Fin.last (d+1))).actual_pullback x ((U.turn.domains _).symm.subset hx)
  refine slot.trans ((U.read.stored_result_value inside).trans ?_)
  simp only [value, PacketFormula.eval, RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rfl

theorem normalized_samples (a : ℕ) :
    (U.turn.slots (Fin.last (d+1))).value (U.turn.regime.point a) = G.normalized (U.clock a) := by
  rw [U.normalized _ (U.turn.regime.admissible a), U.hit]
  rfl

theorem original_slot (j : Fin (d+1)) (x : Space (n+1+k)) (hx : x ∈ (U.turn.slots 0).core.realDomain) :
    (U.turn.slots j.castSucc).value x = (Y j).value (U.input x) :=
  ((U.turn.scalarMap j.castSucc).actual_pullback x ((U.turn.domains _).symm.subset hx)).trans
    (U.read.stored_old_value j ((U.turn.scalarMap 0).admissible _ hx))

theorem factorization (x : Space (n+1+k)) (hx : x ∈ (U.turn.slots 0).core.realDomain) :
    (U.turn.slots (Fin.last (d+1))).value x =
      (U.turn.slots i.castSucc).value x * Real.exp (∑ j, exponentCoordinates m G.exponent j *
        (U.turn.slots 0).scale x j) := by
  have eq (j : Fin m) : (U.turn.slots 0).scale x j = (Y 0).scale (U.input x) j :=
    ((U.turn.scalarMap 0).current_scale x hx j).trans
      (U.read.storedMap.current_scale _ ((U.turn.scalarMap 0).admissible _ hx) j)
  rw [U.normalized _ hx, U.original_slot i _ hx]
  simp only [RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, neg_neg, eq]
  <;> rfl

#print axioms strict
#print axioms initial
#print axioms index
#print axioms graph
#print axioms uncut
#print axioms hit
#print axioms normalized
#print axioms normalized_samples
#print axioms original_slot
#print axioms factorization

end ScheduledDirection


end Hilbert16.CleanRoom.Route
