import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNext
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNextFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotSimple
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotSmaller
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # The two numerical continuations at a higher-order center -/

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


open scoped Topology

variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


open ScheduledEvenCenter.VisibleCall.Past

namespace Center

variable {U} {P₀ : V'.Past H.endpoint}
    (C : U.Center (alongFloor V'.width P₀.clock P₀.strict))

def Smaller (P₀ : V'.Past H.endpoint) (ρ : ℕ → ℝ) (p : ℕ) : Prop :=
  ∃ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
    D.n ≤ n+1 ∧ Q.Request h ρ ∧ ScheduledBelow D h p

variable (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (visible : C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
      Visible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) → Solved C.call)

include visible laws all in
theorem lift_of_visible {ρ : ℕ → ℝ} (task : P₀.Request i ρ)
    (sees : Visible C.call.width (scheduledSamples C.call.lower C.call.slot)) :
    ∃ (E : ScheduledPreparedEndpoint source) (R : C.call.Past E), Nonempty R.Lift := by
  obtain ⟨_, graph, ok, family, _, small⟩ := C.lower_data task.graph task.uncut task.family
  obtain ⟨E, R, size, ⟨out⟩⟩ := visible graph ok family sees small
  exact ⟨E, R, lift out laws all task.uncut size sees⟩

include visible laws all in
/-- A visible parent either continues with smaller order, or
has a negligible center at a nonzero transverse floor.
Source: `05-elimination.tex:741–767,790–868`. -/
theorem visible_cases (task : P₀.Request i (values V')) (order : G.Order p)
    (sees : Visible V'.width (scheduledSamples V'.lower V'.slot)) :
    Smaller P₀ (values V') p ∨
      (C.call.TransverseFloor ∧ Visible C.parent C.call.line.transverse ∧
        FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot)) := by
  rcases C.modes with active | tiny
  · obtain ⟨_, _, ⟨J⟩⟩ := C.lift_of_visible laws all visible task active
    exact Or.inl (next_visible J (Or.inl rfl) laws.formation all task order sees)
  · have vis := (G.visible laws.formation task.uncut order (task.visible sees)).2
    exact Or.inr ⟨(C.transverse_floor vis tiny).1, (C.transverse_floor vis tiny).2, tiny⟩

include visible laws all in
/-- In negligible mode every active continuation is completed
before another call. If no such continuation is needed then the
same numerical floor is passed to the derivative center.
Source: `05-elimination.tex:790–816,836–884,984–1016`. -/
theorem floor_cases (task : P₀.Request i V'.width.value)
    (small : FloorNegligible V'.width (scheduledSamples V'.lower V'.slot))
    (leading : Visible (alongFloor V'.width P₀.clock P₀.strict) G.factor) :
    Smaller P₀ V'.width.value p ∨
      (C.call.width.value = C.parent.value ∧ FloorNegligible C.call.width C.call.line.transverse ∧
        FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot)) := by
  rcases C.modes with active | tiny
  · obtain ⟨_, _, ⟨J⟩⟩ := C.lift_of_visible laws all visible task active
    exact Or.inl (next_floor J laws.formation all task leading)
  · have negligible := G.negligible leading (task.negligible small)
    exact Or.inr ⟨(C.inherited_floor negligible tiny).1, (C.inherited_floor negligible tiny).2, tiny⟩

end Center

#print axioms Center.lift_of_visible
#print axioms Center.visible_cases
#print axioms Center.floor_cases

end ScheduledDirection

end Hilbert16.CleanRoom.Route
