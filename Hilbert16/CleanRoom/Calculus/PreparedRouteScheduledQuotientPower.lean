import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Dividing a named slot by a power of the current monomial -/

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

open Hilbert16.EliminationCharts Hilbert16.Retest PacketFormula

def scheduledQuotient (D : ScheduledPreparedEndpoint source) (i : Fin (D.d+1))
    (β : Space D.m) (p : ℕ) : PacketFormula (D.d+1) D.n D.m D.k :=
  .mul (.base i) (.monomial (-exponentCoordinates D.m (p • exponentOfCoordinates D.m β)))

theorem scheduledQuotient_read (D : ScheduledPreparedEndpoint source) (i : Fin (D.d+1))
    (β : Space D.m) (p : ℕ) (x : Space (D.n+D.k)) :
    value D.slots (scheduledQuotient D i β p) x =
      (D.slots i).value x / monomialValue D.field β x ^ p := by
  have eq : monomialValue D.field β x = D.field.monomial (exponentOfCoordinates D.m β) x := by
    simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]
  rw [eq, ← scheduled_monomial_power D]
  simp only [scheduledQuotient, value, PacketFormula.eval, ScheduledPreparedEndpoint.field,
    RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, neg_neg]

/-- Divide on the actual product carrying the corrected hits.
The limiting field and the stored positive slot are selected
from the same reading of the normalized formula.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:765–790`. -/
theorem scheduledQuotient_positive (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (i : Fin (D.d+1)) (β : Space D.m) (p : ℕ)
    {K : ℝ} (pos : 0 < K) (bound : ∀ᶠ x in D.sourceFilter,
      |(D.slots i).value x / monomialValue D.field β x ^ p| ≤ K) :
    ∃ read : ScheduledPreparedState.Reading D.slots D.anchors
        (value D.slots (scheduledQuotient D i β p)),
      (read.next.fields read.slot).Positive ∧ Nonempty (OrdinaryPacketLimit (read.next.fields read.slot)) := by
  have valid : Stage.wellFormed D.slots D.anchors (scheduledQuotient D i β p) := ⟨trivial, trivial⟩
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) _ valid
  have bounded : BoundedNear D.anchors.point D.b (value D.slots (scheduledQuotient D i β p)) := by
    refine ScheduledPreparedEndpoint.bounded_of_source (D := D) pos ?_
    filter_upwards [bound] with x h
    rw [scheduledQuotient_read]
    exact h
  have ok := read.positive_of_bound bounded
  exact ⟨read, ok, read.ordinary_limit ok⟩

#print axioms scheduledQuotient_read
#print axioms scheduledQuotient_positive

end Hilbert16.CleanRoom.Route
