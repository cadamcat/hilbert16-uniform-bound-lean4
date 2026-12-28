import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFactor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFreshRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPullReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The independent lift at its exact corrected hit -/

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

open Hilbert16.FlagSequences ScheduledComparedLift

namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)
  {q : ℕ} (W : Lower E R.position q) {N t order target : ℕ}

theorem readings (L : U.Lift order target) :
    L.result.chain.index = E.chain.index ∘ L.pair.clock ∧
    (∀ a, U.argument.input (L.reference a) = U.reference (L.pair.clock a)) ∧
    Tendsto (fun a => L.referenceWidth a / ρ (L.pair.clock a)) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ScheduledCalibratedInput.index_at (q := R.position) (change := U.change)
      (i := R.paired.slot V.widthSlot) U.same U.pass U.old U.refined U.prepared L U.samples U.clock
  · exact ScheduledCalibratedInput.pull_reference (q := R.position) (change := U.change)
      (i := R.paired.slot V.widthSlot) U.same U.pass U.old U.refined U.prepared U.samples U.points L
  · exact ScheduledCalibratedInput.reference_limit (q := R.position) (change := U.change)
      (i := R.paired.slot V.widthSlot) U.same U.pass U.old U.refined U.prepared L U.limit

set_option maxHeartbeats 1000000 in
/-- Replay at the requested order, the physical square, and its
corrected anchors. The inverse power depends on the lower square
and is independent of the requested record tolerance.
Source: `05-elimination.tex:319–400,750–767,818–834`. -/
structure Realized (U : R.Independent ρ) (W : Lower E R.position q) (N order t : ℕ) where
  replay : U.Lift order ((4*N+4+t)+4*N)
  count : ℕ
  square : replay.Coordinates q count
  fixed : square.Frozen
  lower : square.lower = W.rows
  direction : square.direct = U.prepared.direction U.parameter
  project : ∀ v, replay.pair.input (square.includeInputs (v, 0)) = W.vary v
  independent : U.parameter ∉ range U.paired.position →
    ∀ v, replay.pair.input (square.includeInputs v) = W.vary v.1
  cost : ℝ
  correction : replay.result.Correction
  positive : 0 < cost
  graph : correction.result.GraphRecipe
  uncut : correction.result.NoCut
  through : H.Through → correction.result.chain.Through
  clock : correction.result.chain.index = E.chain.index ∘ replay.pair.clock ∘ correction.index
  points : ∀ a, let j := correction.index a
                let y := correction.result.anchors.point a
                R.paired.project (replay.physical y) = V.ambient.endpoint.anchors.point (R.clock (replay.pair.clock j)) ∧
                square.Corrected (4*N+1) t cost j y

theorem accurate_reference (L : U.Lift order target) :
    ∃ ε : ℕ → ℝ, ∀ᶠ a in atTop, 0 ≤ ε a ∧ ε a ≤ L.referenceWidth a ∧ L.ReferenceError a (ε a) := by
  obtain ⟨_, sample, limit⟩ := U.readings L
  refine ⟨fun a => dist (R.target (L.pair.clock a)) (U.reference (L.pair.clock a)), ?_⟩
  filter_upwards [L.pair.strict.tendsto_atTop.eventually U.discrepancy,
    limit.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a h lower
  refine ⟨dist_nonneg, h.2.trans ((le_div_iff₀ h.1).mp lower), ?_⟩
  rw [← sample]
  exact reference_error L a

theorem realize (fresh : U.parameter ∉ range U.paired.position)
    (standard : U.reference = R.target) (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (graph : E.GraphRecipe) (ok : E.NoCut) (moderate : U.Moderate)
    (reach : Covers (R := R) W) (conditioned : W.Conditioned ρ N) (order t : ℕ) (pos : 1 ≤ order) :
    Nonempty (U.Realized W N order t) := by
  obtain ⟨L⟩ := U.lift laws graph ok moderate order ((4*N+4+t)+4*N)
  obtain ⟨idx, sample, limit⟩ := U.readings L
  rw [standard] at sample
  obtain ⟨c, hc, direct⟩ := U.direct
  obtain ⟨h, G, fixed, rows, eq, projected, M, Z, positive, recipe, good, through, clock, points⟩ :=
    independent_hit (R := R) L W uncut reach idx sample pos U.prepared.form laws.formation
      U.prepared.positive U.prepared.calibrated _ (U.prepared.unit_direction U.parameter)
      (U.axis fresh) (fun i _ => U.fresh_row fresh i) hc direct (N := N) (t := t) rfl conditioned limit
  exact ⟨⟨L, h, G, fixed, rows, eq, fun v => projected (v, 0), fun _ => projected, M, Z, positive, recipe, good, through, clock, points⟩⟩

end Independent

#print axioms Independent.readings
#print axioms Independent.accurate_reference
#print axioms Independent.realize

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
