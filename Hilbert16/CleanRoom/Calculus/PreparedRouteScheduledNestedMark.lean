import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionEquality
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # Identifying the same marked equation in nested histories -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences


namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V E)

def behind {p : ScheduledPreparedPosition source (E.n+E.k)}
    (prior : Mark V p.before) (member : p ∈ E.path) : Mark V E where
  position := p.beneath prior.position
  member := E.chain.beneath_mem _ member _ prior.member
  paired := prior.paired
  readings := prior.readings
  transverse := prior.transverse
  solved := prior.solved
  passive := prior.passive
  history := prior.history

theorem behind_input {p : ScheduledPreparedPosition source (E.n+E.k)}
    (prior : Mark V p.before) (member : p ∈ E.path) :
    (prior.behind member).input = prior.input ∘ p.input := rfl

variable {r : ScheduledPreparedRetention E D} {s : ℕ → ℕ} {ξ : Fin (D.n+D.k)}

/-- Count positions back from the final input. This removes
the optional selection at the beginning of each retest.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,653–673`. -/
def Insertion.Aligned {M : Mark V E} (I : M.Insertion r ξ) : Prop :=
  I.position.before.path.length + E.path.length = M.position.before.path.length + D.path.length

open private matching_left from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition

theorem aligned_insertion (whole : r.Chronological s (fun _ _ g => g.LeadingComparison))
    (ok : E.NoCut) (fresh : ξ ∉ range r.position) : ∃ J : M.Insertion r ξ, J.Aligned := by
  have good := whole.noCut ok
  obtain ⟨skip, _, _, pairs⟩ := whole.2.2
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp M.member
  obtain ⟨z, hz, g, clock, same, ins, action, _, deep, germ⟩ := matching_left pairs hj
  rw [List.getElem?_drop] at hz
  have use : z ∈ D.path := List.mem_iff_getElem?.mpr ⟨_, hz⟩
  have le := ScheduledPositions.index (E := E) hj
  have eq := ScheduledPositions.index (E := D) hz
  obtain ⟨η, name, extra⟩ := scheduled_earlier_parameter whole fresh use M.member ins
  refine ⟨⟨z, use, g, clock, same, ins, action, deep, ?_, ?_, η, name, extra⟩, ?_⟩
  · obtain ⟨u, hu, room⟩ := r.component_room whole.1 ok good
    refine D.source_eventually.mpr ⟨u, hu, ?_⟩
    filter_upwards [room, r.suffix_words whole.1 M.member use g germ] with a on read x hx
    have each : ∀ i, ∀ᶠ y in 𝓝 x, g.project (z.input y) i = M.position.input (r.project y) i :=
      fun i => (read x (on hx) i).1 []
    exact (eventually_all.mpr each).mono fun _ h => funext h
  · intro β paid
    change ChargedSince E (M.position.before.path.length+1) β at paid
    rw [show z.before.path.length+1 = M.position.before.path.length+1+skip by omega]
    exact paid.paired ok good pairs
  · have count := pairs.length_eq
    rw [List.length_drop] at count
    have lt := (List.getElem?_eq_some_iff.mp hz).choose
    change z.before.path.length + E.path.length = M.position.before.path.length + D.path.length
    omega

end Mark

#print axioms Mark.behind
#print axioms Mark.behind_input
#print axioms Mark.aligned_insertion

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
