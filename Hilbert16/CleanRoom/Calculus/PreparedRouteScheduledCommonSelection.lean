import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonInsertion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDisplacedRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # A common test with the original inserted coordinate at every selected anchor -/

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

open Hilbert16.CleanRoom.ScheduledPreparedRetention

variable {J : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention D E}
    {s : ℕ → ℕ} {compare : SlotComparison source}

/-- Retest at the active chart of the deferred calculation.
The input for the added row is exactly the value from the
chosen physical reference, with a common cofinal selection.
The primitive test is the same in both calculations.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:836–849,984–1016`. -/
theorem scheduled_common_parameter (laws : ScheduledPreparedRouteLaws source)
    (whole : p.Chronological s compare) (old : D.NoCut) (sample : p.ExactSamples s)
    (start : D.chain.initial = J.chain.initial) (graph : J.GraphRecipe) (ok : J.NoCut)
    {v : ℕ → ℕ} (strict : StrictMono v) (tick : D.chain.index = J.chain.index ∘ v)
    {ξ : Fin (E.n+E.k)} (fresh : ξ ∉ range p.position) :
    ∃ (Y : ScheduledPreparedEndpoint source) (r : ScheduledPreparedRetention J Y) (a : ℕ → ℕ)
      (η : Fin (Y.n+Y.k)) (C : J.Correction) (Z : Y.Correction),
      StrictMono a ∧ r.sameInsertion p ∧ Y.chain.initial = E.chain.initial ∧
        r.Chronological (v ∘ s ∘ a) (fun _ _ g => g.LeadingComparison) ∧ r.ExactSamples (v ∘ s ∘ a) ∧
        ScheduledSameInput E Y ξ η ∧ η ∉ range r.position ∧ C.index = (v ∘ s ∘ a) ∘ Z.index ∧
        (∀ j, C.result.anchors.point j = J.anchors.point (C.index j)) ∧
        (∀ j, Z.result.anchors.point j η = E.anchors.point (a (Z.index j)) ξ) ∧
        (r.corrected C Z).ExactSamples id ∧
        (r.corrected C Z).Chronological id (fun _ _ g => g.LeadingComparison) := by
  obtain ⟨Y, r, a, ha, ins, init, retested, selected⟩ :=
    scheduled_common_retest laws whole old sample start graph ok strict tick
  have count : D.k = J.k := D.chain.initial_signature.2.1.symm.trans
    ((congrArg ScheduledPreparedEndpoint.k start).trans J.chain.initial_signature.2.1)
  have size : E.k = Y.k := E.chain.initial_signature.2.1.symm.trans
    ((congrArg ScheduledPreparedEndpoint.k init.symm).trans Y.chain.initial_signature.2.1)
  obtain ⟨η, pair, off⟩ := scheduled_matching_parameter ins count size retested.2.1 fresh
  have clock : Y.chain.index = E.chain.index ∘ a := by
    funext j
    exact (selected.clock j).trans ((congrFun tick (s (a j))).symm.trans (sample.clock (a j)).symm)
  have small := pair.displacement whole.2.1 retested.2.1 fresh off init ha clock
  obtain ⟨C, Z, same, kept, corrected, test, matched⟩ :=
    scheduled_added_correction retested ok off (value := fun j => E.anchors.point (a j) ξ) small
  exact ⟨Y, r, a, η, C, Z, ha, ins, init, retested, selected, pair, off, same, kept, corrected,
    test, matched.leading laws.formation⟩


#print axioms scheduled_common_parameter

end Hilbert16.CleanRoom.Route
