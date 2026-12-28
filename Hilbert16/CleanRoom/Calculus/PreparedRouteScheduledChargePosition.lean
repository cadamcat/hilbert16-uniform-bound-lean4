import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
/-! # The matched earlier position together with its denominator estimates -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

private theorem matching_left {α β : Type*} {r : α → β → Prop} {xs : List α} {ys : List β}
    (pairs : List.Forall₂ r xs ys) {j : ℕ} {x : α} (member : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ r x y := by
  induction pairs generalizing j with
  | nil => simp at member
  | cons h _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at member
      subst x
      exact ⟨_, rfl, h⟩
    | succ j => exact ih (j := j) member

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ}
  {compare : ScheduledPreparedRetention.SlotComparison source}

/-- The matched occurrence determines both the suffix germ and
the first instruction whose negative powers must be bounded.
This remains valid for displacements in inserted free inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400,436–461`. -/
theorem matched_position (whole : p.Chronological s compare) (old : D.NoCut)
    {q : ScheduledPreparedPosition source (D.n+D.k)} (member : q ∈ D.path) :
    ∃ z ∈ E.path, ∃ (g : ScheduledPreparedRetention q.before z.before) (clock : ℕ → ℕ),
      g.SameStage clock (compare q.before z.before g) ∧ p.sameInsertion g ∧
      g.step q.instruction z.instruction ∧ g.EarlierPairs clock ∧
      (∀ᶠ x in E.sourceFilter, ∀ᶠ y in 𝓝 x, g.project (z.input y) = q.input (p.project y)) ∧
      ∀ β : Space D.m, ChargedSince D (q.before.path.length+1) β →
        ChargedSince E (z.before.path.length+1) (extendScaleCoefficient p.node β) := by
  have good := whole.noCut old
  obtain ⟨skip, _, _, pairs⟩ := whole.2.2
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨z, hz, g, clock, same, ins, action, _, deep, germ⟩ := matching_left pairs hj
  rw [List.getElem?_drop] at hz
  have use : z ∈ E.path := List.mem_iff_getElem?.mpr ⟨_, hz⟩
  refine ⟨z, use, g, clock, same, ins, action, deep, ?_, ?_⟩
  · obtain ⟨r, hr, room⟩ := p.component_room whole.1 old good
    refine E.source_eventually.mpr ⟨r, hr, ?_⟩
    filter_upwards [room, p.suffix_words whole.1 member use g germ] with a on read x hx
    have each : ∀ i, ∀ᶠ y in 𝓝 x, g.project (z.input y) i = q.input (p.project y) i :=
      fun i => (read x (on hx) i).1 []
    exact (eventually_all.mpr each).mono fun _ h => funext h
  · intro β paid
    have le := ScheduledPositions.index (E := D) hj
    have eq := ScheduledPositions.index (E := E) hz
    rw [show z.before.path.length+1 = q.before.path.length+1+skip by omega]
    exact paid.paired old good pairs

#print axioms matched_position

end Hilbert16.CleanRoom.Route
