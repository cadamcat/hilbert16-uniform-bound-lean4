import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The named fields in the compared products -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} (R : ScheduledReplayPair D E)

/-- The fields of the old list are calculated slots on the new
product. Each corrected monomial is available as a slot or the
regular reciprocal of a relative unit times a current monomial.
Source: `05-elimination.tex:264–281,295–317,319–332`. -/
structure Names (used : Set (Space D.m)) where
  slot : Fin (D.d + 1) → Fin (E.d + 1)
  agrees : ∀ i, R.slots i = .base (slot i)
  power : ∀ γ ∈ used, ∃ v : ScheduledCarried (E.d + 1) E.m, R.powers γ = v.formula

private def field_read (D : ScheduledPreparedEndpoint source) (i : Fin (D.d + 1)) :
    ScheduledPreparedState.Reading D.slots D.anchors (D.slots i).value :=
  ⟨ScheduledPreparedState.initial D.chain.rawReady, i, fun _ _ => rfl⟩

variable {R} {B : ℕ → ℕ} {budget : ℕ} {used : Set (Space D.m)}

theorem Names.coefficients (names : R.Names used) (formation : ScheduledPreparedFormationOn source)
    (ops : R.Operands B budget used) (enough : 2 ≤ budget) (i : Fin (D.d + 1)) (side : Bool) :
    let π := coordinateSelector (𝕜 := ℝ) R.ordinary
    ((E.slots (names.slot i)).core.tree.array side).coeff 0 =
      ComplexOrdinaryGerm.pullback π (π.analyticAt E.b) (funext R.base)
        (((D.slots i).core.tree.array side).coeff 0) := by
  intro π
  obtain ⟨L⟩ := limit_of_positive (D.slots i) (D.chain.rawReady.1.complex i) (D.chain.solverReady.2.1 i)
  have close := ((ops.2.2 0 2 enough).1 i).1
  rw [names.agrees i] at close
  have answer := ScheduledPreparedEndpoint.Compares.coefficients (D := D) (E := E)
    (σ := R.ordinary) (τ := R.free) (target := 0) close formation R.center R.uncut R.positive R.base
    R.strict R.maps (field_read D i) (D.chain.solverReady.2.1 i) L (field_read E (names.slot i))
  refine (answer.2 side).trans ?_
  rw [L.zero_coefficient]
  exact (ComplexOrdinaryGerm.pullback_ofFun π (π.analyticAt E.b) (funext R.base)
    (fun x => (L.value x : ℂ)) ((Complex.ofRealCLM.analyticAt _).comp L.analytic_at)).symm

#print axioms Names.coefficients

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
