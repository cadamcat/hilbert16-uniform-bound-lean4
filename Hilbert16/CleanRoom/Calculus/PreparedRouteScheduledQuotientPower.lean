import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
/-! # Dividing a named slot by a power of the current monomial -/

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

end Hilbert16.CleanRoom.Route
