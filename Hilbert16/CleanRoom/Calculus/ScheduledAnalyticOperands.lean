import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedOperands
import Hilbert16.CleanRoom.Calculus.ScheduledAtomStore
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedAppend
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRecut
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
/-! # The finite operands of an analytic expression on the selected chart

Read the zero coefficients at the selected occurrences and fit the
ordinary and free arguments on their common product. A single tail
of the original anchors gives its regime. The old chart is restricted
to that product before the analytic operation is evaluated.
Source: `04-calculus.tex:197–241,407–432,557–615,623–652`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AnalyticOperations Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.Route

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ} {S : ScheduledPreparedState Y B}
  {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}

set_option maxHeartbeats 4200000 in
theorem Sourced.analyticOperands (sources : S.Sourced V order)
    (close : ∀ K : PacketCore Tag F n b, UsesPaidContinuations K)
    (operands : ∀ K : PacketCore Tag F n b, DerivativeRule.PreparedOperands K)
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (slots : Fin s → Fin (S.count + 1))
    (reads : ∀ i, EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i)) (S.fields 0).core.realDomain) :
    ∃ (ordinary : Set (Space n)) (free : Set (Space k))
      (within : ∀ i, Inside (S.fields i).core ordinary free),
      let C := recut (S.fields 0).core ordinary free (within 0)
      ∃ (regime : PacketRegimeWitness C) (A : PacketTuple C s)
        (coeff : ∀ i, ZeroCoefficientData (A.core i)) (H : RegularOperation A coeff) (rm : Room A H.domain)
        (p : ℝ) (low : 2 < p) (high : p ≤ V.power) (near : ℕ → Set (ComplexSpace n)),
        ScheduledSourcedOn (((V.restrict S.context).atPower p low high).recut (within 0)) near order
          (fun i => recut (S.fields i).core ordinary free (within i)) ∧
        A.core = (fun i => recut (S.fields (slots i)).core ordinary free (within (slots i))) ∧
        (∀ i, (A.core i).tree.array.IsPositive) ∧ H.value = g ∧ H.domain = U ∧
        rm.ordinary = ordinary ∧ rm.free = free ∧
        PacketRestriction (S.fields 0).core (core H rm) ∧
        Calculation.analyticStep (S.fields 0).core (fun i => (S.fields (slots i)).core) g U (core H rm) := by
  have values (i : Fin s) : EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i))
      (S.fields (slots i)).core.realDomain := by
    rw [S.ready.2.2.2 (slots i)]
    exact reads i
  obtain ⟨input, stored⟩ := sources
  obtain ⟨ordinary, free, within, regime, A, coeff, H, rm, props⟩ :=
    exists_analyticOperation_of_occurrences_on_tail S.fields S.regime S.anchors
      (input.members ∘ input.index) input.member_eq S.ready.1.complex
      (fun within regime => (S.ready.1.recut_all (within 0) within ⟨_, (regime.admissible 0).2⟩ regime).complex)
      S.ready.2.2.2 wf slots values
  have nonempty : free.Nonempty := ⟨_, (regime.admissible 0).2⟩
  have original : ScheduledSourcedOn ((V.restrict S.context).atPower input.power input.low input.high)
      input.near order (fun i => (S.fields i).core) :=
    ⟨input.count, input.members, input.index, input.member_eq, stored⟩
  exact ⟨ordinary, free, within, regime, A, coeff, H, rm, input.power, input.low, input.high, input.near,
    original.recut (within 0) within nonempty regime (close _) (operands _), props⟩

#print axioms Sourced.analyticOperands

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
