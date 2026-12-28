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
/-! # The earlier center position after a further retest -/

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

variable {D : ScheduledPreparedEndpoint source} {r : ScheduledPreparedRetention E D}
  {t : ℕ → ℕ} {compare : ScheduledPreparedRetention.SlotComparison source}

private theorem matching_position
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))}
    {qs : List (ScheduledPreparedPosition source (D.n + D.k))}
    (pairs : List.Forall₂ (fun old new => r.PositionMatch t old new compare) ps qs)
    {q : ScheduledPreparedPosition source (E.n + E.k)} (member : q ∈ ps) :
    ∃ z ∈ qs, r.PositionMatch t q z compare := by
  induction pairs with
  | nil => exact (List.not_mem_nil member).elim
  | @cons a b xs ys h _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨z, hz, pair⟩ := ih later
      exact ⟨z, List.mem_cons_of_mem _ hz, pair⟩

/-- At the matching position of a retest the old center equation
is still transverse and its input still reads the prescribed point.
Use a final selection for the common suffix identities.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,750–767`. -/
theorem retest (uncut : E.NoCut) (whole : r.Chronological t compare) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (Q : V.Past (D.selectAnchors s hs)),
      Q.clock = R.clock ∘ t ∘ s := by
  obtain ⟨skip, _, _, pairs⟩ := whole.2.2
  obtain ⟨q, hq, g, clock, same, ins, action, _, deep, suffix⟩ := matching_position pairs R.member
  have mem : q ∈ D.path := List.mem_of_mem_drop hq
  have old := E.chain.earlier_uncut uncut R.position R.member
  have refined := D.chain.earlier_uncut (whole.noCut uncut) q mem
  have room := R.paired.comp_readings g same old refined R.readings
  have equation := R.transverse.retained g ins.2.2.1 (same.zero_coefficients _)
  have tail : ∀ᶠ a in atTop, (R.paired.comp g).project (q.input (D.anchors.point a)) =
      V.line.center (R.clock (t a)) ∧ D.chain.index a = V.ambient.index (R.clock (t a)) := by
    filter_upwards [whole.1.anchors, whole.1.clock, suffix] with a anchor idx maps
    rw [R.paired.comp_project, maps.self_of_nhds, anchor, R.center]
    exact ⟨rfl, idx.trans (congrFun R.indices _)⟩
  obtain ⟨N, all⟩ := eventually_atTop.mp tail
  let s (a : ℕ) := a + N
  have hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let z : ScheduledPreparedPosition source (D.n + D.k) :=
    ⟨q.before, q.instruction, q.input, q.index ∘ s, q.strict.comp hs⟩
  have hz : z ∈ (D.selectAnchors s hs).path := by
    change z ∈ ScheduledPreparedPosition.append D D.path .select id s hs
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q, mem, rfl⟩)
  have selected (a : ℕ) := all (s a) (Nat.le_add_left _ _)
  exact ⟨s, hs, ⟨z, hz, R.paired.comp g, R.clock ∘ t ∘ s,
    R.strict.comp (whole.1.strict.comp hs), funext fun a => (selected a).2,
    fun a => (selected a).1, room, equation, R.solved.retained action,
    R.paired.comp_passive g R.passive ins.2.2.1,
    R.history.next (deep.chronological same ins.2.2.1)⟩, rfl⟩

#print axioms retest

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
