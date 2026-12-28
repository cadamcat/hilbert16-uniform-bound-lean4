import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Earlier positions of the corrected replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable (Z : R.result.Correction)

private theorem before {D : ScheduledPreparedEndpoint source} (Z : D.Correction)
    (uncut : D.NoCut) : Tendsto id Z.result.sourceFilter D.sourceFilter := by
  let pos : ScheduledPreparedPosition source (Z.result.n+Z.result.k) :=
    ⟨D, .select, id, Z.index, Z.strict⟩
  have mem : pos ∈ Z.result.path :=
    List.mem_append_left _ (List.mem_map.mpr
      ⟨⟨D, .select, id, Z.index, Z.strict⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  exact (Z.result.chain.suffix_balls (Z.uncut uncut) pos mem).tendsto_source Z.strict

theorem corrected_inputs :
    Tendsto R.complete.map Z.result.sourceFilter D.sourceFilter :=
  (R.sends.tendsto_source R.strict).comp (before Z R.pair.uncut)

theorem corrected_charge {start : ℕ} (paid : ChargedSince D start (exponentCoordinates D.m ν)) :
    ChargedSince Z.result start R.pair.width :=
  (R.charges paid).plain (correction_plain Z)

theorem corrected_position (i : ScheduledPreparedPosition source (D.n+D.k))
    (hi : i ∈ D.path) :
    (⟨i.before, i.instruction, i.input ∘ R.complete.map, i.index ∘ R.clock ∘ Z.index,
      i.strict.comp (R.strict.comp Z.strict)⟩ : ScheduledPreparedPosition source (Z.result.n+Z.result.k))
      ∈ Z.result.path :=
  (correction_plain Z).prior _ (R.prior i hi)

#print axioms corrected_inputs
#print axioms corrected_charge
#print axioms corrected_position



end Hilbert16.CleanRoom.Route.ScheduledComparedLift
