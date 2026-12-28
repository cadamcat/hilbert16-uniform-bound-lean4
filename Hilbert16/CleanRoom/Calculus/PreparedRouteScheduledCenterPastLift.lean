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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComposedWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSignedRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Reading the center position after changes of inserted inputs -/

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

variable {D : ScheduledPreparedEndpoint source} {t : ℕ → ℕ}
  {compare : ScheduledPreparedRetention.SlotComparison source}

private theorem matched {X Y : Type*} {ps : List X} {qs : List Y} {rel : X → Y → Prop}
    (pairs : List.Forall₂ rel ps qs) {q : X} (member : q ∈ ps) :
    ∃ z ∈ qs, rel q z := by
  induction pairs with
  | nil => exact (List.not_mem_nil member).elim
  | @cons a b xs ys h _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨z, hz, pair⟩ := ih later
      exact ⟨z, List.mem_cons_of_mem _ hz, pair⟩

/-- After retesting, an exact lower hit is required only on the
projection to the old inputs. The added records may have moved in
the completed map. The original center equation still has a
position with the same physical arguments and the full new flag.
Source: `05-elimination.tex:233–269,387–400,750–767`. -/
theorem lift (formation : ScheduledPreparedFormationOn source) (uncut : E.NoCut) (final : D.NoCut)
    (q : ScheduledPreparedPosition source (D.n + D.k)) (hq : q ∈ D.path)
    (r : ScheduledPreparedRetention E q.before) (whole : r.Chronological t compare)
    (hits : ∀ᶠ a in atTop, r.project (q.input (D.anchors.point a)) = E.anchors.point (t (q.index a))) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (Q : V.Past (D.selectAnchors s hs)),
      Q.clock = R.clock ∘ t ∘ q.index ∘ s := by
  obtain ⟨skip, N, ε, δ, _, _, pos, _, _, pairs⟩ := r.retest_on_balls whole uncut formation
  obtain ⟨j, part, g, clock, same, ins, action, deep, read⟩ := matched pairs R.member
  have mem : j ∈ q.before.path := List.mem_of_mem_drop part
  have old := E.chain.earlier_uncut uncut R.position R.member
  have refined := q.before.chain.earlier_uncut (whole.noCut uncut) j mem
  have room := R.paired.comp_readings g same old refined R.readings
  have equation := R.transverse.retained g ins.2.2.1 (same.zero_coefficients _)
  let z := q.beneath j
  have hz : z ∈ D.path := D.chain.beneath_mem q hq j mem
  have near := (D.chain.suffix_balls final q hq).near_samples δ pos
  have tail : ∀ᶠ a in atTop, (R.paired.comp g).project (z.input (D.anchors.point a)) =
      V.line.center (R.clock (t (q.index a))) ∧ D.chain.index a = V.ambient.index (R.clock (t (q.index a))) := by
    filter_upwards [hits, near, q.strict.tendsto_atTop.eventually (eventually_ge_atTop N),
      q.strict.tendsto_atTop.eventually whole.1.clock] with a hit close late indices
    have target := ((read _ late).2.2 _ close).2.1
    refine ⟨(R.paired.comp_project g _).trans ?_, (congrFun (D.chain.path_index q hq) a).trans
      (indices.trans (congrFun R.indices _))⟩
    exact (congrArg R.paired.project (target.trans (congrArg R.position.input hit))).trans (R.center _)
  obtain ⟨L, all⟩ := eventually_atTop.mp tail
  let s (a : ℕ) := a + L
  have hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let y : ScheduledPreparedPosition source (D.n + D.k) :=
    ⟨z.before, z.instruction, z.input, z.index ∘ s, z.strict.comp hs⟩
  have hy : y ∈ (D.selectAnchors s hs).path := by
    change y ∈ ScheduledPreparedPosition.append D D.path .select id s hs
    exact List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have selected (a : ℕ) := all (s a) (Nat.le_add_left _ _)
  exact ⟨s, hs, ⟨y, hy, R.paired.comp g, R.clock ∘ t ∘ q.index ∘ s,
    R.strict.comp (whole.1.strict.comp (q.strict.comp hs)), funext fun a => (selected a).2,
    fun a => (selected a).1, room, equation, R.solved.retained action,
    R.paired.comp_passive g R.passive ins.2.2.1,
    R.history.next (deep.chronological same ins.2.2.1)⟩, rfl⟩

#print axioms lift

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
