import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFiniteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # A common inserted parameter on two charts of the same history -/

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

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ}
    {compare : SlotComparison source} {J : ScheduledPreparedEndpoint source}

/-- Use the very same initial test at the physical reference and
at the active chart of a pending calculation. The clock of the
former must factor through that of the latter. The new positions
are kept on the independent product, before restoring the hit.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:836–849,984–1016`. -/
theorem scheduled_common_retest (laws : ScheduledPreparedRouteLaws source)
    (whole : p.Chronological s compare) (old : D.NoCut) (sample : p.ExactSamples s)
    (start : D.chain.initial = J.chain.initial) (graph : J.GraphRecipe) (ok : J.NoCut)
    {v : ℕ → ℕ} (strict : StrictMono v) (tick : D.chain.index = J.chain.index ∘ v) :
    ∃ (Y : ScheduledPreparedEndpoint source) (r : ScheduledPreparedRetention J Y) (a : ℕ → ℕ),
      StrictMono a ∧ r.sameInsertion p ∧ Y.chain.initial = E.chain.initial ∧
        r.Chronological (v ∘ s ∘ a) (fun _ _ g => g.LeadingComparison) ∧ r.ExactSamples (v ∘ s ∘ a) := by
  have data := scheduled_first_comparison whole old
  rw [start] at data
  obtain ⟨W, g, u, t, ins, initial, hu, idx, first⟩ := data
  have align (j) : W.chain.index (u j) = J.chain.index ((v ∘ s) j) :=
    (congrFun idx j).trans ((sample.clock j).trans (congrFun tick _))
  obtain ⟨Z, r, w, hw, same, matched, _, keep⟩ :=
    J.chain.replay_controlled laws graph.covered (strict.comp whole.1.strict) (Or.inr ok)
      g initial hu align
  have fits : r.sameInsertion p :=
    ⟨ins.1.symm.trans same.1, ins.2.1.symm.trans same.2.1, whole.2.1,
      ins.2.2.2.symm.trans same.2.2.2⟩
  have exactMatch := matched.leading laws.formation
  obtain ⟨N, C, L, chart, _, _, init, _, prior, exactSamples⟩ :=
    r.reselect_exact exactMatch stable_leading
  let a := fun j => j + N
  have ha : StrictMono a := fun _ _ h => Nat.add_lt_add_right h _
  exact ⟨L.endpoint, r.selectedCopy L chart, w ∘ a, hw.comp ha,
    ⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2⟩, init.trans (keep.1.1.trans first), prior, exactSamples⟩


#print axioms scheduled_common_retest

end Hilbert16.CleanRoom.Route
