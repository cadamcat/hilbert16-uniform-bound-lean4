import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # A marked center before the next physical hit -/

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

/-- Between retests retain the actual center occurrence and
its physical projection. The next hit will only be imposed on
the completed map after all substitutions.
Source: `05-elimination.tex:233–269,387–400,649–673`. -/
structure Mark (V : C.VisibleCall) (E : ScheduledPreparedEndpoint source) where
  position : ScheduledPreparedPosition source (E.n+E.k)
  member : position ∈ E.path
  paired : ScheduledPreparedRetention C.center.ambient.endpoint position.before
  readings : ∀ᶠ x in position.before.sourceFilter, ∀ᶠ y in 𝓝 x, paired.AtPoint y
  transverse : ScheduledTransverse position.before (paired.slot V.widthSlot)
  solved : singleEquation position.instruction (paired.slot V.widthSlot)
  passive : paired.Passive
  history : ScheduledPreparedRetention.Iterated C.center.ambient.endpoint paired

def mark : Mark V E :=
  ⟨R.position, R.member, R.paired, R.readings, R.transverse, R.solved, R.passive, R.history⟩

namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V E)

def input := M.paired.project ∘ M.position.input

def Paid (β : Space E.m) : Prop := ChargedSince E (M.position.before.path.length+1) β

def transport {q : ScheduledPreparedPosition source (D.n+D.k)} (member : q ∈ D.path)
    (old : E.NoCut) (good : D.NoCut)
    (g : ScheduledPreparedRetention M.position.before q.before)
    {t : ℕ → ℕ} (same : g.SameStage t g.LeadingComparison) (pass : g.Passive)
    (action : g.step M.position.instruction q.instruction) (deep : g.EarlierPairs t) : Mark V D where
  position := q
  member := member
  paired := M.paired.comp g
  readings := M.paired.comp_readings g same (E.chain.earlier_uncut old _ M.member)
    (D.chain.earlier_uncut good q member) M.readings
  transverse := M.transverse.retained g pass (same.zero_coefficients _)
  solved := M.solved.retained action
  passive := M.paired.comp_passive g M.passive pass
  history := M.history.next (deep.chronological same pass)

theorem retest {p : ScheduledPreparedRetention E D} {s : ℕ → ℕ}
    (whole : p.Chronological s (fun _ _ g => g.LeadingComparison)) (old : E.NoCut) :
    ∃ Q : Mark V D, (∀ᶠ x in D.sourceFilter, Q.input =ᶠ[𝓝 x] M.input ∘ p.project) ∧
      ∀ β, M.Paid β → Q.Paid (extendScaleCoefficient p.node β) := by
  obtain ⟨q, member, g, t, same, ins, action, deep, germ, cost⟩ := matched_position whole old M.member
  refine ⟨M.transport member old (whole.noCut old) g same ins.2.2.1 action deep, ?_, cost⟩
  filter_upwards [germ] with x near
  filter_upwards [near] with y eq
  exact (M.paired.comp_project g _).trans (congrArg M.paired.project eq)

theorem finish {s : ℕ → ℕ} (hs : StrictMono s) (index : E.chain.index = V.ambient.index ∘ s)
    (hit : ∀ᶠ a in atTop, M.input (E.anchors.point a) = V.line.center (s a)) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (E.selectAnchors t ht)),
      Q.clock = s ∘ t ∧ Q.position.before.path.length = M.position.before.path.length ∧
        Q.mark.input = M.input := by
  obtain ⟨N, all⟩ := eventually_atTop.mp hit
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  let q : ScheduledPreparedPosition source (E.n+E.k) := ⟨M.position.before, M.position.instruction,
    M.position.input, M.position.index ∘ t, M.position.strict.comp ht⟩
  have mem : q ∈ (E.selectAnchors t ht).path :=
    List.mem_append_left _ (List.mem_map.mpr ⟨M.position, M.member, rfl⟩)
  exact ⟨t, ht, ⟨q, mem, M.paired, s ∘ t, hs.comp ht, congrArg (· ∘ t) index,
    fun a => all (t a) (Nat.le_add_left _ _), M.readings, M.transverse, M.solved, M.passive, M.history⟩, rfl, rfl, rfl⟩

end Mark

#print axioms mark
#print axioms Mark.transport
#print axioms Mark.retest
#print axioms Mark.finish

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
