import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledHeldInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSlope
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # The physical square with a fixed exogenous input -/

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

variable {q d : ℕ}

namespace Coordinates

variable {R} (C : R.Coordinates q d)

variable {U : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention U p.before)


/-- Restore the last physical coordinate at the corrected
sample, leaving the specified input fixed. Source: `05-elimination.tex:319–345,383–400,784–816`. -/
theorem recover_at (member : p ∈ E.path) (fixed : C.Frozen)
    {ξ : Fin (R.result.n+R.result.k)} (keep : ∀ x, C.includeInputs x ξ = 0)
    (reach : C.Reaches g) {i : Fin (U.d+1)} (name : w = g.slot i) (regular : ScheduledTransverse U i)
    (reads : ∀ᶠ x in p.before.sourceFilter, ∀ᶠ y in 𝓝 x, g.AtPoint y)
    (uncut : U.NoCut) {z : ℕ → Space (R.result.n+R.result.k)}
    (near : Tendsto z atTop R.result.sourceFilter)
    (hit : Tendsto (back (R := R) g ∘ z) atTop U.sourceFilter) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a in atTop, ∀ K : ℝ, (C.jacobian (z a)).IsInvertible →
      ‖(C.jacobian (z a)).inverse‖ ≤ K →
      ScheduledRecoversAt R.result U ξ (fderiv ℝ (back (R := R) g) (z a)) (K*M) := by
  obtain ⟨j, c, last, nz, slope⟩ := regular.partial_limit uncut
  let read : PacketFormula.ScheduledPreparedState.Reading U.slots U.anchors (U.slots i).value :=
    ⟨PacketFormula.ScheduledPreparedState.initial U.chain.rawReady, i, fun _ _ => rfl⟩
  obtain ⟨M, _, cap⟩ := uncut.operand_jets read (U.chain.solverReady.2.1 i) 1
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  filter_upwards [hit.eventually cap, hit.eventually (slope.eventually (eventually_ne_nhds nz)),
    near.eventually (C.recovered_free g member fixed), near.eventually (C.back_slope g member name reads),
    near.eventually (back_derivative (R := R) g), near.eventually (C.tangent_rows member)]
    with a bound nonzero frozen along good rows K invertible le
  have upper := bound.2 1 le_rfl
  rw [norm_iteratedFDeriv_one] at upper
  rw [good.2]
  refine scheduled_held_inverse g.position g.position_injective C.lower ?_ ?_ _ C.includeInputs
    C.unit fixed frozen _ (fderiv ℝ (U.slots i).value (back (R := R) g (z a))) ?_ along
    j last nonzero invertible le (le_max_left _ _) (upper.trans (le_max_right _ _)) keep
  · intro l hl
    rw [ScheduledPreparedRetention.position, Fin.addCases_left]
    exact reach.1 _ hl
  · intro l hl
    rw [ScheduledPreparedRetention.position, Fin.addCases_right]
    exact reach.2 _ hl
  · intro u l t eq
    change tangent R (z a) (C.includeInputs u) (g.position l) = _
    rw [← eq]
    exact (rows u).1 t

#print axioms recover_at

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
