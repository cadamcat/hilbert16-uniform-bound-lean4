import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayValid
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A positive reading and the complete germ at a replayed store -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- Choose the required input budget before the family of
receiving charts. The result can be stored positively there,
with both signed coefficients pulled back from the same analytic
representative of the original field.
Source: `05-elimination.tex:264–281,307–332,439–489`. -/
theorem reading (formation : ScheduledPreparedFormationOn source) (B : ℕ → ℕ)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) (valid : Stage.wellFormed D.slots D.anchors f)
    (read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f))
    (pos : (read.next.fields read.slot).Positive) (L : OrdinaryPacketLimit (read.next.fields read.slot))
    (requested : ℕ) :
    ∃ budget : ℕ, ∀ {E : ScheduledPreparedEndpoint source} (R : ScheduledReplayPair D E),
      R.Operands B budget f.Monomials →
      let π := coordinateSelector (𝕜 := ℝ) R.ordinary
      let analytic := L.analytic_at.comp_of_eq (π.analyticAt E.b) (funext R.base)
      Stage.wellFormed E.slots E.anchors (R.lift f) ∧
      ∃ out : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (R.lift f)),
        (out.next.fields out.slot).Positive ∧
        (∀ side, ((out.next.fields out.slot).core.tree.array side).coeff 0 =
          realCoefficientGerm (L.value ∘ π) analytic) ∧
        E.Compares R.width requested (requested + 2) (value E.slots (R.lift f)) (value D.slots f ∘ R.input) := by
  obtain ⟨a, ok⟩ := admissible (D := D) formation B f valid
  obtain ⟨b, _, estimate⟩ := comparison (D := D) formation B f valid requested (requested + 2)
  refine ⟨max a b, ?_⟩
  intro E R ops π an
  have legal := ok R (ops.mono (le_max_left _ _) subset_rfl)
  have close := (estimate R (ops.mono (le_max_right _ _) subset_rfl)).1
  obtain ⟨out⟩ := formation (ScheduledPreparedRawStack.start E.chain) (R.lift f) legal
  have answer := ScheduledPreparedEndpoint.Compares.coefficients (D := D) (E := E)
    (σ := R.ordinary) (τ := R.free) close formation R.center R.uncut R.positive R.base
    R.strict R.maps read pos L out
  exact ⟨legal, out, answer.1, answer.2, close⟩

#print axioms reading

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
