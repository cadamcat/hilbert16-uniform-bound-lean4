import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Transporting a power comparison back to every earlier denominator -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ChargedSince

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open private count matching from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeSamples

variable {start : ℕ} {β δ : Space E.m}

private theorem rescale_at {p : ScheduledPreparedPosition source (E.n+E.k)} (member : p ∈ E.path)
    (uncut : E.NoCut) {b d : Space p.before.m} (hb : HEq b β) (hd : HEq d δ)
    {γ : Space p.before.m} (old : p.before.SourceModerate γ b)
    {power : ℕ} (le : ∀ᶠ a in atTop, monomialValue E.field δ (E.anchors.point a) ^ power ≤
      monomialValue E.field β (E.anchors.point a)) :
    p.before.SourceModerate γ d := by
  have near := (E.chain.suffix_balls uncut p member).near_samples
  refine near.source_moderate p.strict (E.chain.earlier_uncut uncut p member) ?_
  obtain ⟨N, both⟩ := old.at_samples near p.strict
  refine ⟨power*N, ?_⟩
  filter_upwards [le, both] with a ha h
  have bound : monomialValue p.before.field d (p.input (E.anchors.point a)) ^ (power*N) ≤
      monomialValue p.before.field b (p.input (E.anchors.point a)) ^ N := by
    rw [at_position member hd (E.anchors.admissible a), at_position member hb (E.anchors.admissible a),
      pow_mul]
    exact pow_le_pow_left₀ (pow_pos (Real.exp_pos _) _).le ha _
  exact ⟨bound.trans h.1, bound.trans h.2⟩

/-- A power comparison at the final samples suffices to change
the width for every earlier reciprocal. Read the monomials at
the actual earlier inputs, then test on that prefix's own room.
Source: `05-elimination.tex:264–281,436–461,495–526,799–816`. -/
theorem rescale (paid : ChargedSince E start β) (uncut : E.NoCut)
    {power : ℕ} (le : ∀ᶠ a in atTop, monomialValue E.field δ (E.anchors.point a) ^ power ≤
      monomialValue E.field β (E.anchors.point a)) :
    ChargedSince E start δ := by
  intro p hp after γ mem neg
  obtain ⟨b, hb, old⟩ := paid p hp after γ mem neg
  obtain ⟨d, hd, _⟩ := matching (count hp).symm δ
  exact ⟨d, hd.symm, rescale_at hp uncut hb hd.symm old le⟩

#print axioms rescale

end Hilbert16.CleanRoom.Route.ChargedSince
