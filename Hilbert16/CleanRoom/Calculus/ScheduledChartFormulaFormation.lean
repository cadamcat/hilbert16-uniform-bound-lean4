import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Formula induction on the selected scheduled chart -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private Hilbert16.CleanRoom.Route.scheduled_listed_congr from Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}

namespace ScheduledPreparedState

variable {S T U : ScheduledPreparedState Y B}

/-- A later product reads the same old fields at their retained slots
throughout its own room. Source: `04-calculus.tex:223–241,623–652`. -/
structure Retains (S T : ScheduledPreparedState Y B) where
  index : Fin (S.count + 1) → Fin (T.count + 1)
  domain : (T.fields 0).core.realDomain ⊆ (S.fields 0).core.realDomain
  values : ∀ i, EqOn (T.fields (index i)).value (S.fields i).value (T.fields 0).core.realDomain

def Retains.refl (S : ScheduledPreparedState Y B) : S.Retains S :=
  ⟨id, subset_rfl, fun _ _ _ => rfl⟩

def Retains.trans (old : S.Retains T) (new : T.Retains U) : S.Retains U :=
  ⟨new.index ∘ old.index, new.domain.trans old.domain,
    fun i _ hx => (new.values (old.index i) hx).trans (old.values i (new.domain hx))⟩

theorem Retains.read {v : Space (n + k) → ℝ} (change : S.Retains T) (i : Fin (S.count + 1))
    (old : EqOn (S.fields i).value v (S.fields 0).core.realDomain) :
    EqOn (T.fields (change.index i)).value v (T.fields 0).core.realDomain :=
  fun _ hx => (change.values i hx).trans (old (change.domain hx))

/-- The result has a selected slot in the last product of the calculation. -/
structure CalculationRead (S : ScheduledPreparedState Y B) (v : Space (n + k) → ℝ)
    extends ScheduledPreparedState.Reading Y B v where
  change : S.Retains next

def CalculationRead.after {v : Space (n + k) → ℝ} (before : S.Retains T) (out : T.CalculationRead v) :
    S.CalculationRead v :=
  ⟨out.toReading, before.trans out.change⟩

end ScheduledPreparedState

/-- An intermediate product is listed at one power of the restricted
initial chart, with the original coherence order.
Source: `04-calculus.tex:197–241,623–652,663–673`. -/
def ScheduledPreparedState.ListedBelow (S : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core)
    (order : ℕ) : Prop :=
  ∃ (power : ℝ) (low : 2 < power) (high : power ≤ V.power) (near : ℕ → Set (ComplexSpace n)),
    ScheduledPreparedListedOn ((V.restrict S.context).atPower power low high) near order (fun i => (S.fields i).core)

/-- A computed value has a selected slot on a prepared product of the
same chart. -/
def ScheduledPreparedState.ReadsOnChart (S : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core)
    (order : ℕ) (v : Space (n + k) → ℝ) : Prop :=
  ∃ read : S.CalculationRead v, read.next.ListedBelow V order

/-- The selected chart is inherited by a calculation that starts on its
own stored list. -/
theorem ScheduledPreparedState.ListedBelow.initial (ready : ScheduledPreparedRawReady Y)
    {near : ℕ → Set (ComplexSpace n)}
    (listed : ScheduledPreparedListedOn V near order (fun i => (Y i).core)) :
    (ScheduledPreparedState.initial (A := B) ready).ListedBelow V order := by
  refine ⟨V.power, V.room, le_rfl, near, ?_⟩
  have eq : ((V.restrict (ScheduledPreparedState.initial (A := B) ready).context).atPower V.power V.room le_rfl) = V := by
    cases V
    rfl
  change ScheduledPreparedListedOn _ near order (fun i => (Y i).core)
  exact eq.symm ▸ listed

/-- Reading an original operand keeps every occurrence on its actual
product and the chart selected for the calculation. -/
theorem ScheduledPreparedState.ListedBelow.base {S : ScheduledPreparedState Y B}
    (listed : S.ListedBelow V order) (i : Fin (d + 1)) :
    S.ReadsOnChart V order (PacketFormula.value Y (.base i)) :=
  ⟨⟨⟨S, S.original i, S.value i⟩, ScheduledPreparedState.Retains.refl S⟩, listed⟩

/-- Local formation acts on the actual operands already selected by the
calculation, with each resulting list on the restricted chart.
Source: `04-calculus.tex:185–241,356–432,623–652`. -/
structure ScheduledPreparedFormulaChartSteps
    (V : ServedChart (Y 0).core) (B : PacketRegimeWitness (Y 0).core) (order : ℕ) : Prop where
  ordinary : ∀ (S : ScheduledPreparedState Y B), S.ListedBelow V order → ∀ j : Fin n,
    S.ReadsOnChart V order (value Y (.ordinary j))
  monomial : ∀ (S : ScheduledPreparedState Y B), S.ListedBelow V order → ∀ γ : Space m,
    S.ReadsOnChart V order (value Y (.monomial γ))
  polynomial : ∀ (S : ScheduledPreparedState Y B), S.ListedBelow V order →
    ∀ {s : ℕ} (p : PacketPolynomial s) (slots : Fin s → Fin (S.count + 1)) (v : Space (n + k) → ℝ),
      (∀ x ∈ (S.fields 0).core.realDomain,
        p.eval (fun i => ((S.fields (slots i)).value x : ℂ)) = (v x : ℂ)) →
      S.ReadsOnChart V order v
  derivative : ∀ (S : ScheduledPreparedState Y B), S.ListedBelow V order →
    ∀ (v : Space (n + k) → ℝ) (i : Fin (S.count + 1)) (j : Fin (n + k)),
      EqOn (S.fields i).value v (S.fields 0).core.realDomain →
      S.ReadsOnChart V order (fun x => fderiv ℝ v x (Pi.single j 1))
  analytic : ∀ (S : ScheduledPreparedState Y B), S.ListedBelow V order →
    ∀ (s : ℕ) (g : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
      (args : Fin s → PacketFormula (d + 1) n m k) (slots : Fin s → Fin (S.count + 1)),
      Stage.wellFormed Y B (.analytic s g U args) →
      (∀ i, EqOn (S.fields (slots i)).value (value Y (args i)) (S.fields 0).core.realDomain) →
      S.ReadsOnChart V order (value Y (.analytic s g U args))

private theorem collectScheduledOnChart {s : ℕ} (args : Fin s → PacketFormula (d + 1) n m k)
    (build : ∀ i (S : ScheduledPreparedState Y B), S.ListedBelow V order → S.ReadsOnChart V order (value Y (args i)))
    (S : ScheduledPreparedState Y B) (listed : S.ListedBelow V order) :
    ∃ (T : ScheduledPreparedState Y B) (_ : S.Retains T) (slots : Fin s → Fin (T.count + 1)),
      T.ListedBelow V order ∧ ∀ i, EqOn (T.fields (slots i)).value (value Y (args i)) (T.fields 0).core.realDomain := by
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
theorem ScheduledPreparedFormulaChartSteps.evaluate (laws : ScheduledPreparedFormulaChartSteps V B order)
    (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y B f)
    (S : ScheduledPreparedState Y B) (listed : S.ListedBelow V order) :
    S.ReadsOnChart V order (value Y f) := by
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
      collectScheduledOnChart args (fun i => eval i (valid.2.2.2.1 i)) S listed
    obtain ⟨out, outListed⟩ := laws.analytic T listed' s g U args slots valid values
    exact ⟨out.after retained, outListed⟩

private theorem scheduledListedBelow_stored {v : Space (n + k) → ℝ}
    (read : ScheduledPreparedState.Reading Y B v) (listed : read.next.ListedBelow V order)
    (cut : PacketRestriction (Y 0).core (read.stored 0).core) :
    ∃ (p : ℝ) (low : 2 < p) (high : p ≤ V.power) (near : ℕ → Set (ComplexSpace n)),
      ScheduledPreparedListedOn ((V.restrict cut).atPower p low high) near order (fun i => (read.stored i).core) := by
  obtain ⟨p, low, high, near, served⟩ := listed
  have selected := served.select read.storedSlot
  have same : (read.next.fields 0).core = (read.stored 0).core := congrArg RealPacketField.core read.stored_zero.symm
  have chart {C D : PacketCore Tag F n b}
      (same : C = D) (a : PacketRestriction (Y 0).core C) (c : PacketRestriction (Y 0).core D) :
      HEq ((V.restrict a).atPower p low high) ((V.restrict c).atPower p low high) := by
    subst D
    rfl
  refine ⟨p, low, high, near, ?_⟩
  exact Hilbert16.CleanRoom.Route.scheduled_listed_congr same (chart same read.next.context cut) rfl selected

/-- The selected original slots and computed result form the actual
store read by the prepared route. -/
theorem ScheduledPreparedFormulaChartSteps.store (laws : ScheduledPreparedFormulaChartSteps V B order)
    (ready : ScheduledPreparedRawReady Y) {near : ℕ → Set (ComplexSpace n)}
    (listed : ScheduledPreparedListedOn V near order (fun i => (Y i).core))
    (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y B f) :
    ∃ (read : ScheduledPreparedState.Reading Y B (value Y f))
      (p : ℝ) (low : 2 < p) (high : p ≤ V.power) (near' : ℕ → Set (ComplexSpace n)),
      ScheduledPreparedListedOn ((V.restrict read.storedContext).atPower p low high) near' order
        (fun i => (read.stored i).core) := by
  obtain ⟨read, served⟩ := laws.evaluate f valid _ (ScheduledPreparedState.ListedBelow.initial ready listed)
  obtain ⟨p, low, high, near', stored⟩ := scheduledListedBelow_stored read.toReading served read.toReading.storedContext
  exact ⟨read.toReading, p, low, high, near', stored⟩

#print axioms ScheduledPreparedState.ListedBelow.base
#print axioms ScheduledPreparedFormulaChartSteps.evaluate
#print axioms ScheduledPreparedFormulaChartSteps.store

end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination PacketFormula

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The local operations on each reached chart supply the formation law
of the prepared route. -/
theorem scheduledFormationKeepsChartOn_of_steps
    (steps : ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core},
      ScheduledPreparedRawStack source free Y B → ∀ (V : ServedChart (Y 0).core) (order : ℕ),
      ScheduledPreparedFormulaChartSteps V B order) :
    ScheduledPreparedFormationKeepsChartOn source := by
  intro Tag m n k d F b free Y B H ready V near order listed f valid
  exact (steps H V order).store ready listed f valid

#print axioms scheduledFormationKeepsChartOn_of_steps

end Hilbert16.CleanRoom.Route
