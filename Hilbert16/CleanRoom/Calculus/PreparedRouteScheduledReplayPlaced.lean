import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The exact selected physical hit after correction -/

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

/-- Once the target physical coordinates are reached, select a
single corrected regime preserving both the root map equality
and the higher power comparison of all records.
Source: `05-elimination.tex:383–400,623–626,847–861`. -/
theorem placed (pass : g.Passive) (reach : C.Reaches g) (uncut : U.NoCut)
    {i : Fin (U.d+1)} (name : w = g.slot i) (regular : ScheduledTransverse U i)
    (reads : ∀ᶠ x in p.before.sourceFilter, ∀ᶠ y in 𝓝 x, g.AtPoint y)
    {t : ℕ → ℕ} (ht : StrictMono t)
    (center : ∀ a, g.project (X.input (R.reference a)) = U.anchors.point (t a))
    {N accuracy : ℕ}
    (points : ∃ (L : ℝ) (y : ℕ → Space (R.result.n+R.result.k)), 0 < L ∧ R.result.NearSamples id y ∧
      ∀ᶠ a in atTop, C.Corrected N accuracy L a (y a)) :
    ∃ (L : ℝ) (H : R.result.Correction), 0 < L ∧ H.result.GraphRecipe ∧ H.result.NoCut ∧
      (∀ a,
            let j := H.index a
            let y := H.result.anchors.point a
            g.project (R.physical y) = U.anchors.point (t j) ∧
            H.result.chain.rootMap.map y = U.chain.rootMap.map (U.anchors.point (t j)) ∧
            C.Corrected N accuracy L j y) ∧
      (U.chain.Through → R.result.chain.index = U.chain.index ∘ t → H.result.chain.Through) := by
  obtain ⟨L, y, pos, near, hit⟩ := points
  have identified := C.identify g pass reach uncut name regular reads ht center near
    (hit.mono fun _ h => h.hit)
  obtain ⟨σ, H, hs, clock, placed, all⟩ :=
    near.correct strictMono_id R.pair.uncut (identified.and hit)
  have oldIndex : H.index = σ := clock
  refine ⟨L, H, pos, H.graph R.graph, H.uncut R.pair.uncut, ?_, ?_⟩
  · intro a
    dsimp only
    rw [placed, oldIndex, H.chart]
    exact ⟨(all a).1.1, (all a).1.2, (all a).2⟩
  · intro through index a
    change H.result.chain.rootMap.map (H.result.anchors.point a) = _
    rw [placed, H.chart, H.clock, index, oldIndex]
    exact (all a).1.2.trans (through _)

#print axioms placed

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
