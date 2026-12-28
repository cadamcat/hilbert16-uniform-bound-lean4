import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Free rooms in a calculation without explicit product cuts -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {X : RealPacketField Tag F n b} {B : PacketRegimeWitness X.core}

theorem Origin.freeRoom (O : Origin source X B) : FreeRoomAt X.core B O.oldFree := by
  cases O with
  | initial positive recorded => exact FreeRoomAt.of_all (fun i => ⟨i, rfl⟩)
  | expanded positive S free allowed ok =>
    let test := Refinement.tested source S free ok
    let shift : ℕ → ℕ := fun a => a + test.2.2.2.2.2.2.2.choose
    have hs : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
    have points := test.2.2.2.2.2.2.2.choose_spec.choose_spec.1
    have room := Refinement.tested_slice source S free ok
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha x near same
    have eq : packetFreeInput ((Refinement.anchors source S free ok).point a) =
        fun j => S.flag.sequence.scale (shift a) (S.signature.freeNode j) := by
      change packetFreeInput (test.2.2.2.2.2.2.2.choose_spec.choose.point a) = _
      rw [points a]
      funext j
      simp [Refinement.point, packetFreeInput, shift]
    exact ha x (by rwa [← eq]) (fun i => (same i).trans (congrFun eq _))

theorem PreparedRetestOrigin.freeRoom (O : PreparedRetestOrigin P A free X) :
    FreeRoomAt X.core O.anchorMap.anchors free := by
  cases O with
  | @ofTest C flag e S v legal test =>
    let shift (a : ℕ) := a + test.offset
    have hs : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
    have room : Refinement.slice S v test.field.core.freeDomain :=
      test.tested.2.2.property.2.2.2.2.2.2.1
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha x near same
    have eq : packetFreeInput (test.regime.point a) =
        fun j => S.flag.sequence.scale (shift a) (S.signature.freeNode j) := by
      rw [test.point_eq]
      funext j
      simp [Refinement.point, packetFreeInput, shift]
    exact ha x (by rw [← eq]; exact near) (fun i => (same i).trans (congrFun eq _))

def Instruction.NoCut : Instruction → Prop
  | .narrow _ _ => False
  | _ => True

def ScheduledPreparedEndpoint.NoCut (E : ScheduledPreparedEndpoint source) : Prop :=
  ScheduledPreparedPosition.AllSteps E.path Instruction.NoCut

/-- Each automatic storage restriction and each regular solve keeps a
uniform radius in the inserted free coordinates. Reference changes
may move those coordinates by any amounts tending to zero.
Source: `04-calculus.tex:223–241,943–953,1121–1133`, `05-elimination.tex:96–98,495–506`. -/
theorem ScheduledPreparedChain.free_room
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {W : PacketRegimeWitness (Y 0).core}
    (H : ScheduledPreparedChain source free Y W) (ok : H.endpoint.NoCut) :
    FreeRoomAt (Y 0).core W free := by
  change ScheduledPreparedPosition.AllSteps H.path Instruction.NoCut at ok
  induction H with
  | start origin initial _ =>
    rw [initial]
    exact origin.freeRoom
  | startRetested origin _ => exact origin.freeRoom
  | @absorb Tag n d b Y W H f valid read positive ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp ok).1
    apply prev.transfer read.storedMap.subsequence read.storedMap.strictMono
    · exact fun a => congrArg (packetFreeInput (n := n) (k := k)) (read.storedMap.exact_hit a)
    exact free_of_restriction read.storedContext W 1
  | @move Tag n l d b c Y W H M step ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp ok).1
    apply prev.transfer step.clock step.strict
    · intro a
      change packetFreeInput (step.along.choose.point a) = _
      rw [step.along.choose_spec]
      exact funext (M.free_sample (W.point ∘ step.clock) a)
    exact Eventually.of_forall fun _ _ hz _ => (step.pulled 0).1.symm ▸ hz
  | narrow => exact False.elim (ScheduledPreparedPosition.allSteps_append.mp ok).2
  | implicit H idx ready reg step ih =>
    exact (ih (ScheduledPreparedPosition.allSteps_append.mp ok).1).solved step
  | adjust H offset small fixed reg ih =>
    exact (ih (ScheduledPreparedPosition.allSteps_append.mp ok).1).adjust offset small fixed reg
  | subsequence H t ht ih =>
    exact (ih (ScheduledPreparedPosition.allSteps_append.mp ok).1).transfer t ht
      (fun _ => rfl) (Eventually.of_forall fun _ _ h _ => h)

#print axioms Origin.freeRoom
#print axioms PreparedRetestOrigin.freeRoom
#print axioms ScheduledPreparedChain.free_room

end Hilbert16.CleanRoom
