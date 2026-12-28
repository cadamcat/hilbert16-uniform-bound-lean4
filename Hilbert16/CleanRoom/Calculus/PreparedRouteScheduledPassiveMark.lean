import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
/-! # The marked equation of a calculation with a passive input -/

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

def atCorrection (Z : E.Correction) : Mark V Z.result :=
  ⟨_, (correction_plain Z).prior _ M.member, M.paired, M.readings, M.transverse, M.solved,
    M.passive, M.history⟩

theorem input_correction (Z : E.Correction) : (M.atCorrection Z).input = M.input := rfl

/-- At the matching earlier equation retain the inserted row,
the full input map and the earlier comparison on its own domain.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,836–849`. -/
structure Insertion (M : Mark V E) (r : ScheduledPreparedRetention E D) (ξ : Fin (D.n+D.k)) where
  position : ScheduledPreparedPosition source (D.n+D.k)
  member : position ∈ D.path
  paired : ScheduledPreparedRetention M.position.before position.before
  clock : ℕ → ℕ
  same : paired.SameStage clock paired.LeadingComparison
  matched : r.sameInsertion paired
  action : paired.step M.position.instruction position.instruction
  deep : paired.EarlierPairs clock
  germ : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
    paired.project (position.input y) = M.position.input (r.project y)
  costs : ∀ β : Space E.m, M.Paid β →
    ChargedSince D (position.before.path.length+1) (extendScaleCoefficient r.node β)
  parameter : Fin (position.before.n+position.before.k)
  name : ScheduledSameInput D position.before ξ parameter
  extra : parameter ∉ range paired.position

variable {r : ScheduledPreparedRetention E D} {s : ℕ → ℕ} {ξ : Fin (D.n+D.k)}

theorem insertion (whole : r.Chronological s (fun _ _ g => g.LeadingComparison))
    (ok : E.NoCut) (fresh : ξ ∉ range r.position) : Nonempty (M.Insertion r ξ) := by
  obtain ⟨q, hq, g, clock, same, ins, action, deep, germ, cost⟩ := matched_position whole ok M.member
  obtain ⟨η, name, extra⟩ := scheduled_earlier_parameter whole fresh hq M.member ins
  exact ⟨⟨q, hq, g, clock, same, ins, action, deep, germ, cost, η, name, extra⟩⟩

namespace Insertion

variable {M} (J : M.Insertion r ξ)

def mark (old : E.NoCut) (good : D.NoCut) : Mark V D :=
  M.transport J.member old good J.paired J.same J.matched.2.2.1 J.action J.deep

theorem read (old : E.NoCut) (good : D.NoCut) :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, (J.mark old good).input y = M.input (r.project y) := by
  filter_upwards [J.germ] with x h
  filter_upwards [h] with y eq
  exact (M.paired.comp_project J.paired _).trans (congrArg M.paired.project eq)

theorem fresh (old : E.NoCut) (good : D.NoCut) :
    J.parameter ∉ range (J.mark old good).paired.position := by
  rintro ⟨i, hi⟩
  apply J.extra
  refine ⟨M.paired.position i, Eq.trans ?_ hi⟩
  change _ = (M.paired.comp J.paired).position i
  induction i using Fin.addCases <;> simp only [ScheduledPreparedRetention.position,
    Fin.addCases_left, Fin.addCases_right] <;> rfl

end Insertion
end Mark

#print axioms Mark.input_correction
#print axioms Mark.insertion
#print axioms Mark.Insertion.read
#print axioms Mark.Insertion.fresh

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
