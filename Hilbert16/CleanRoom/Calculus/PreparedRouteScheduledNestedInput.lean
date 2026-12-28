import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Projecting a given earlier occurrence through an intermediate equation -/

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

variable {U : ScheduledPreparedEndpoint source}

/-- Ordinary inserted entries precede the retained block. The
free positions are chosen by the common primitive test. Hence
two comparisons on the same pair of stages give the same input.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,653–673`. -/
theorem scheduled_same_project {g h : ScheduledPreparedRetention E D}
    (pass : g.Passive) (same : g.sameInsertion h) (x : Space (D.n+D.k)) :
    h.project x = g.project x := by
  have free := eq_of_heq same.2.1
  have ord : h.ordinary = g.ordinary := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact (same.2.2.1.1 i).trans (pass.1 i).symm
  rw [ScheduledPreparedRetention.project, ScheduledPreparedRetention.project, free, ord]

/-- Recover the independent input map of a specified position
inside a longer history, with its given comparison of retained
entries. Source: `05-elimination.tex:233–269,653–673,870–884`. -/
theorem scheduled_nested_input (p : ScheduledPreparedPosition source (D.n+D.k))
    (q : ScheduledPreparedPosition source (p.before.n+p.before.k))
    (r : ScheduledPreparedPosition source (D.n+D.k))
    (member : q ∈ p.before.path) (hit : r = p.beneath q)
    (g : ScheduledPreparedRetention U q.before) (h : ScheduledPreparedRetention U r.before)
    (pass : g.Passive) (same : g.sameInsertion h) :
    ∃ (f : Space (p.before.n+p.before.k) → Space (r.before.n+r.before.k))
      (s : ℕ → ℕ) (hs : StrictMono s),
      (⟨r.before, r.instruction, f, s, hs⟩ : ScheduledPreparedPosition source
        (p.before.n+p.before.k)) ∈ p.before.path ∧
      (∀ x, h.project (f x) = g.project (q.input x)) ∧ r.before.path.length = q.before.path.length := by
  subst r
  exact ⟨q.input, q.index, q.strict, member, fun x => scheduled_same_project pass same _, rfl⟩


#print axioms scheduled_same_project
#print axioms scheduled_nested_input

end Hilbert16.CleanRoom.Route
