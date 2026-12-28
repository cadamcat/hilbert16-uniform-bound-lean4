import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFlagRebase
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial test clock of a promotion at the current inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {c : Space l}

private theorem inserted_old_free {M K : ℕ} {G : FlagSignature M K}
    {Y : Fin (d + 1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
    (S : FlagSaturation (packetOrdinaryFlag (Y 0).core B)) (f : Fin K ↪o Fin S.freeCount)
    (legal : FloorPlan.eligible S f) (a : ℕ) (i : Fin K) :
    S.flag.sequence.scale a (S.signature.freeNode (f i)) =
      B.point (S.subsequence a) (Fin.natAdd l i) := by
  rw [← legal.1, S.old_scale]
  change B.flag.scale _ _ = _
  rw [B.flag_scale, packet_real_free_scale]

section Original

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  (initial : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
  {Y : Fin (d + 1) → RealPacketField Tag F l c} {B : PacketRegimeWitness (Y 0).core}

/-- The original test is at the physical indices of the selected
history, even if its ordinary values were changed by a graph.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
theorem ScheduledRootRecords.rebase_first
    (H : ScheduledPreparedChain (recipe.certificate uniform) (OrderIso.refl (Fin k)).toOrderEmbedding Y B)
    (start : H.initial = (records.start uniform positive initial).endpoint)
    (S : FlagSaturation (packetOrdinaryFlag (Y 0).core B)) (f : Fin k ↪o Fin S.freeCount)
    (legal : FloorPlan.eligible S f) :
    Nonempty (ScheduledFlagRebase S f (packetOrdinaryFlag P.core A) (H.index ∘ S.subsequence)) := by
  apply scheduled_flag_rebase S f legal _ _ (H.strict.comp S.strictMono)
  intro i
  have align : H.index ∘ S.subsequence = H.initial.chain.index ∘ (H.index ∘ S.subsequence) := by
    rw [start]
    rfl
  have near := H.free_limit_at_initial S.strictMono align i
  rw [start] at near
  refine (near i rfl).congr fun a => ?_
  rw [inserted_old_free S f legal]
  change A.point _ (Fin.natAdd n i) - _ = A.flag.scale _ _ - _
  rw [A.flag_scale, packet_real_free_scale]

end Original

section Nested

variable {U : FlagSaturation (packetOrdinaryFlag P.core A)}
  {g : Fin k ↪o Fin U.freeCount} {C₀ : RealFlagCoordinates F n b}
  {flag : T = FlagLift F} {e : Joint.Presented T C₀}
  (old : Joint.PreparedTested (P := P) (A := A) flag e U g)
  (oldEligible : FloorPlan.eligible U g)
  (prior : ScheduledPreparedRecorded old.field.core (fun _ : Fin 1 => old.field.core))
  {Y : Fin (d + 1) → RealPacketField Tag U.signature l c}
  {B : PacketRegimeWitness (Y 0).core}

/-- Rebase a further insertion at the selected earlier test. Its
offset is included before the intervening history is replayed.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239,387–400`. -/
theorem scheduled_rebase_nested (H : ScheduledPreparedChain source g Y B)
    (start : H.initial = scheduledRetestedStart old oldEligible prior)
    (S : FlagSaturation (packetOrdinaryFlag (Y 0).core B)) (f : Fin U.freeCount ↪o Fin S.freeCount)
    (legal : FloorPlan.eligible S f) :
    ∃ (clock : ℕ → ℕ) (R : ScheduledFlagRebase S f U.flag clock),
      U.subsequence ∘ R.test.subsequence = H.index ∘ (S.subsequence ∘ R.selected) ∧
        ∀ a, old.offset ≤ R.test.subsequence a := by
  obtain ⟨u, strict, align⟩ := H.index_through_initial
  let clock := fun a => u (S.subsequence a) + old.offset
  have hc : StrictMono clock := fun _ _ h => Nat.add_lt_add_right (strict (S.strictMono h)) _
  have near (i : Fin U.freeCount) : Tendsto (fun q =>
      U.flag.sequence.scale (clock q) (U.signature.freeNode i) -
      S.flag.sequence.scale q (S.signature.freeNode (f i))) atTop (𝓝 0) := by
    have left := H.free_limit_at_initial (u := u ∘ S.subsequence) S.strictMono
      (congrArg (· ∘ S.subsequence) align) i
    rw [start] at left
    refine (left i rfl).congr fun a => ?_
    have initial : old.regime.point (u (S.subsequence a)) (Fin.natAdd U.ordinaryCount i) =
        U.flag.sequence.scale (clock a) (U.signature.freeNode i) := by
      rw [old.point_eq]
      exact Fin.append_right _ _ _
    rw [inserted_old_free S f legal]
    exact congrArg (· - _) initial
  obtain ⟨R⟩ := scheduled_flag_rebase S f legal U.flag clock hc near
  refine ⟨clock, R, ?_, ?_⟩
  · rw [R.sequence, align, start]
    rfl
  · intro a
    rw [R.sequence]
    exact Nat.le_add_left _ _

end Nested

#print axioms ScheduledRootRecords.rebase_first
#print axioms scheduled_rebase_nested

end Hilbert16.CleanRoom.Route
