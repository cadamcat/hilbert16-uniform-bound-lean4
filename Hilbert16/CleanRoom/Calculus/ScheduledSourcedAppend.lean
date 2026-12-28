import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledChartAppend
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
/-! # Storing an analytic value on the common restricted product

The original occurrences and the new final slot use one chart on
the smaller product. The output value follows from the actual
operand equalities on that product, with the old sequence read
on the tail entering the product.
Source: `04-calculus.tex:197–241,407–432,623–652`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.Route

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ} {S : ScheduledPreparedState Y B}

theorem sourcedRead_of_append
    (common : ∃ U, CommonFrameRooms V U)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near : ℕ → Set (ComplexSpace n)}
    {v : Space (n + k) → ℝ} {K : PacketCore Tag F n b}
    (cut : PacketRestriction (S.fields 0).core K)
    (actual : ∀ x ∈ K.realDomain, K.realFunction x = (v x : ℂ))
    (inside : ∀ i, Inside (S.fields i).core K.ordinaryDomain K.freeDomain)
    (listed : ScheduledSourcedOn (((V.restrict S.context).atPower p low high).recut (inside 0)) near order
      (Fin.snoc (fun i => recut (S.fields i).core K.ordinaryDomain K.freeDomain (inside i)) K)) :
    S.SourcedRead V order v := by
  have record : ScheduledPreparedRecorded (recut (S.fields 0).core _ _ (inside 0))
      (Fin.snoc (fun i => recut (S.fields i).core _ _ (inside i)) K) := by
    obtain ⟨_, _, index, same, ⟨H⟩⟩ := listed
    rw [← funext same]
    obtain ⟨zone, fixed⟩ := common
    exact H.recorded index ⟨zone, (fixed.restrict S.context).atPower low high⟩
  have complex : ComplexDatumLaw K := by
    simpa only [Fin.snoc_last] using record.complex (Fin.last (S.count + 1))
  let Q := realize K complex (fun x hx => by rw [actual x hx, Complex.ofReal_im])
  have real : EqOn Q.value v K.realDomain := fun x hx =>
    (congrArg Complex.re (actual x hx)).trans (Complex.ofReal_re _)
  obtain ⟨read, count, members, index, same, ⟨H⟩⟩ := calculationRead_of_append
    (fun W Z => ScheduledSourcedOn W near order Z) S V low high Q cut real inside record listed
  exact ⟨read, sourced_of_selection p low high H rfl HEq.rfl index same⟩

theorem sourcedRead_analytic
    (common : ∃ U, CommonFrameRooms V U)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near : ℕ → Set (ComplexSpace n)}
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (slots : Fin s → Fin (S.count + 1))
    (reads : ∀ i, EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i)) (S.fields 0).core.realDomain)
    {K : PacketCore Tag F n b} (cut : PacketRestriction (S.fields 0).core K)
    (step : Calculation.analyticStep (S.fields 0).core (fun i => (S.fields (slots i)).core) g U K)
    (inside : ∀ i, Inside (S.fields i).core K.ordinaryDomain K.freeDomain)
    (listed : ScheduledSourcedOn (((V.restrict S.context).atPower p low high).recut (inside 0)) near order
      (Fin.snoc (fun i => recut (S.fields i).core K.ordinaryDomain K.freeDomain (inside i)) K)) :
    S.SourcedRead V order (PacketFormula.value Y (.analytic s g U args)) := by
  have operands (i : Fin s) : EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i))
      (S.fields (slots i)).core.realDomain := by
    rw [S.ready.2.2.2 (slots i)]
    exact reads i
  have value := analyticStep_value_and_positive (args := args) (fun i => S.fields (slots i)) step operands
  exact sourcedRead_of_append common low high cut value.1 inside listed

#print axioms sourcedRead_of_append
#print axioms sourcedRead_analytic

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
