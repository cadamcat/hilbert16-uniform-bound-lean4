import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledAtomStore
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Store
/-! # Formula induction retaining the actual source and marked service

Every intermediate result remains available to the following
operands at its stored slot. The final state of a finite evaluation
uses one chart and one source record for all the computations.
Source: `04-calculus.tex:185–241,245–432,505–537,623–652,1068–1087`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.Route

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}

/-- Reading an original operand keeps every occurrence on its actual
product and the chart selected for the calculation. -/
theorem ScheduledPreparedState.Sourced.base {S : ScheduledPreparedState Y B}
    (listed : S.Sourced V order) (i : Fin (d + 1)) :
    S.SourcedRead V order (PacketFormula.value Y (.base i)) :=
  ⟨⟨⟨S, S.original i, S.value i⟩, ScheduledPreparedState.Retains.refl S⟩, listed⟩

/-- Local formation acts on the actual operands already selected by the
calculation, with each resulting list on the restricted chart.
Source: `04-calculus.tex:185–241,356–432,623–652`. -/
structure SourcedFormulaSteps
    (V : ServedChart (Y 0).core) (B : PacketRegimeWitness (Y 0).core) (order : ℕ) : Prop where
  ordinary : ∀ (S : ScheduledPreparedState Y B), S.Sourced V order → ∀ j : Fin n,
    S.SourcedRead V order (value Y (.ordinary j))
  monomial : ∀ (S : ScheduledPreparedState Y B), S.Sourced V order → ∀ γ : Space m,
    S.SourcedRead V order (value Y (.monomial γ))
  polynomial : ∀ (S : ScheduledPreparedState Y B), S.Sourced V order →
    ∀ {s : ℕ} (p : PacketPolynomial s) (slots : Fin s → Fin (S.count + 1)) (v : Space (n + k) → ℝ),
      (∀ x ∈ (S.fields 0).core.realDomain,
        p.eval (fun i => ((S.fields (slots i)).value x : ℂ)) = (v x : ℂ)) →
      S.SourcedRead V order v
  derivative : ∀ (S : ScheduledPreparedState Y B), S.Sourced V order →
    ∀ (v : Space (n + k) → ℝ) (i : Fin (S.count + 1)) (j : Fin (n + k)),
      EqOn (S.fields i).value v (S.fields 0).core.realDomain →
      S.SourcedRead V order (fun x => fderiv ℝ v x (Pi.single j 1))
  analytic : ∀ (S : ScheduledPreparedState Y B), S.Sourced V order →
    ∀ (s : ℕ) (g : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
      (args : Fin s → PacketFormula (d + 1) n m k) (slots : Fin s → Fin (S.count + 1)),
      Stage.wellFormed Y B (.analytic s g U args) →
      (∀ i, EqOn (S.fields (slots i)).value (value Y (args i)) (S.fields 0).core.realDomain) →
      S.SourcedRead V order (value Y (.analytic s g U args))

private theorem collectSourced {s : ℕ} (args : Fin s → PacketFormula (d + 1) n m k)
    (build : ∀ i (S : ScheduledPreparedState Y B), S.Sourced V order → S.SourcedRead V order (value Y (args i)))
    (S : ScheduledPreparedState Y B) (listed : S.Sourced V order) :
    ∃ (T : ScheduledPreparedState Y B) (_ : S.Retains T) (slots : Fin s → Fin (T.count + 1)),
      T.Sourced V order ∧ ∀ i, EqOn (T.fields (slots i)).value (value Y (args i)) (T.fields 0).core.realDomain := by
  induction s generalizing S with
  | zero => exact ⟨S, ScheduledPreparedState.Retains.refl S, Fin.elim0, listed, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨first, firstListed⟩ := build 0 S listed
    obtain ⟨T, change, slots, listed', reads⟩ :=
      ih (fun i => args i.succ) (fun i => build i.succ) first.next firstListed
    refine ⟨T, first.change.trans change, Fin.cons (change.index first.slot) slots, listed', ?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact change.read first.slot first.value
    | succ i => exact reads i

/-- A finite formula evaluates on the products obtained from its
immediate operands. Each selected result retains the same chart.
Source: `04-calculus.tex:185–241,245–402,623–652`. -/
theorem SourcedFormulaSteps.evaluate (laws : SourcedFormulaSteps V B order)
    (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y B f)
    (S : ScheduledPreparedState Y B) (listed : S.Sourced V order) :
    S.SourcedRead V order (value Y f) := by
  induction f generalizing S with
  | base i => exact listed.base i
  | ordinary j => exact laws.ordinary S listed j
  | const c => exact laws.polynomial S listed (.constant (c : ℂ)) Fin.elim0 _ (fun _ _ => rfl)
  | monomial γ => exact laws.monomial S listed γ
  | add f g evalF evalG =>
    obtain ⟨left, leftListed⟩ := evalF valid.1 S listed
    obtain ⟨right, rightListed⟩ := evalG valid.2 left.next leftListed
    obtain ⟨out, outListed⟩ :=
      laws.polynomial right.next rightListed (.add (.input 0) (.input 1)) ![right.change.index left.slot, right.slot]
        (value Y (.add f g)) (by
          intro x hx
          change (((right.next.fields (right.change.index left.slot)).value x : ℂ) +
            ((right.next.fields right.slot).value x : ℂ)) = _
          rw [right.change.read left.slot left.value hx, right.value hx]
          exact (Complex.ofReal_add _ _).symm)
    exact ⟨out.after (left.change.trans right.change), outListed⟩
  | mul f g evalF evalG =>
    obtain ⟨left, leftListed⟩ := evalF valid.1 S listed
    obtain ⟨right, rightListed⟩ := evalG valid.2 left.next leftListed
    obtain ⟨out, outListed⟩ :=
      laws.polynomial right.next rightListed (.mul (.input 0) (.input 1)) ![right.change.index left.slot, right.slot]
        (value Y (.mul f g)) (by
          intro x hx
          change (((right.next.fields (right.change.index left.slot)).value x : ℂ) *
            ((right.next.fields right.slot).value x : ℂ)) = _
          rw [right.change.read left.slot left.value hx, right.value hx]
          exact (Complex.ofReal_mul _ _).symm)
    exact ⟨out.after (left.change.trans right.change), outListed⟩
  | deriv j f eval =>
    obtain ⟨arg, argListed⟩ := eval valid S listed
    obtain ⟨out, outListed⟩ :=
      laws.derivative arg.next argListed (value Y f) arg.slot (Fin.castAdd k j) arg.value
    exact ⟨out.after arg.change, outListed⟩
  | freeDeriv j f eval =>
    obtain ⟨arg, argListed⟩ := eval valid S listed
    obtain ⟨out, outListed⟩ :=
      laws.derivative arg.next argListed (value Y f) arg.slot (Fin.natAdd n j) arg.value
    exact ⟨out.after arg.change, outListed⟩
  | analytic s g U args eval =>
    obtain ⟨T, retained, slots, listed', values⟩ :=
      collectSourced args (fun i => eval i (valid.2.2.2.1 i)) S listed
    obtain ⟨out, outListed⟩ := laws.analytic T listed' s g U args slots valid values
    exact ⟨out.after retained, outListed⟩

/-- Evaluate all the requested formulas on one product. The common
marked list also contains the original fields, including when no
additional formulas are requested. -/
theorem SourcedFormulaSteps.evaluateList (laws : SourcedFormulaSteps V B order)
    (ready : ScheduledPreparedRawReady Y) (initial : (ScheduledPreparedState.initial (A := B) ready).Sourced V order)
    {s : ℕ} (fs : Fin s → PacketFormula (d + 1) n m k) (valid : ∀ i, Stage.wellFormed Y B (fs i)) :
    ∃ cut : ScheduledPreparedEvaluationCut (Y := Y) V order fs B, cut.Sourced := by
  obtain ⟨T, _, slots, sourced, values⟩ :=
    collectSourced fs (fun i => laws.evaluate _ (valid i)) _ initial
  let ev : ScheduledPreparedEvaluation Y B fs := ⟨T, slots, values⟩
  obtain ⟨input, H⟩ := sourced
  let p := input.power
  have low : 2 < p := input.low
  have high : p ≤ V.power := input.high
  have source : ScheduledSourcedOn ((V.restrict T.context).atPower p low high)
      input.near order (fun i => (T.fields i).core) :=
    ⟨input.count, input.members, input.index, input.member_eq, H⟩
  have head : (T.fields 0).core = (ev.fields 0).core := by
    rw [ScheduledPreparedEvaluation.fields, ev.slot_zero]
  have same {K K' : PacketCore Tag F n b} (eq : K = K')
      (old : PacketRestriction (Y 0).core K) (new : PacketRestriction (Y 0).core K') :
      HEq ((V.restrict old).atPower p low high) ((V.restrict new).atPower p low high) := by
    subst K'
    rfl
  have evaluated : ScheduledSourcedOn ((V.restrict ev.context).atPower p low high) input.near order
      (fun i => (ev.fields i).core) :=
    (source.select ev.slot).congr head (same head T.context ev.context) rfl
  exact ⟨⟨ev, p, low, high, input.near, evaluated.listed⟩, evaluated⟩

/-- Retain the source record of each actual evaluation returned by
the service at this chart. -/
theorem SourcedFormulaSteps.service (laws : SourcedFormulaSteps V B order)
    (ready : ScheduledPreparedRawReady Y) {near : ℕ → Set (ComplexSpace n)} {s : ℕ}
    {L : Fin s → FrameAtom (Y 0).core} (H : ScheduledSourcedChart V near order L)
    (index : Fin (d + 1) → Fin s) (same : ∀ i, (L (index i)).core = (Y i).core) :
    ∃ service : ScheduledPreparedEvaluationService Y B,
      service.chart = V ∧ service.near = near ∧ service.order = order ∧
        ∀ t fs valid, (service.evaluate t fs valid).Sourced := by
  have initial := ScheduledPreparedState.sourced_initial (B := B) ready H index same
  have stored : ScheduledPreparedListedOn V near order (fun i => (Y i).core) :=
    ⟨s, L, index, same, H.covers, H.law⟩
  choose select pay using fun t (fs : Fin t → PacketFormula (d + 1) n m k)
    (valid : ∀ i, Stage.wellFormed Y B (fs i)) => laws.evaluateList ready initial fs valid
  exact ⟨⟨ready, V, near, order, stored, select⟩, rfl, rfl, rfl, pay⟩

#print axioms SourcedFormulaSteps.evaluate
#print axioms SourcedFormulaSteps.evaluateList
#print axioms SourcedFormulaSteps.service

end Hilbert16.CleanRoom.PacketFormula
