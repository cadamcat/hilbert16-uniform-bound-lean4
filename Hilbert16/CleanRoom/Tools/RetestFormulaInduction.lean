import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.CleanRoom.Tools.RetestCurrentAnalyticSeries
import Hilbert16.CleanRoom.Tools.RetestFormulaOrdinary
import Hilbert16.CleanRoom.Tools.RetestFormulaPolynomial
import Hilbert16.CleanRoom.Tools.RetestReplayStore
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite expression induction on both retained calculation states -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Hilbert16.FlagSequences PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The outstanding operation-level formal comparisons concern the
exponential of the actual retained background and the differentiated
arrays with their actual owning symbols. -/
structure Retention.FormulaSeriesLeaves : Prop where
  monomial : ∀ {C Q : PacketCore E.Tag E.F E.n E.b} {C' Q' : PacketCore D.Tag D.F D.n D.b},
    PacketRestriction E.field.core C → PacketRestriction D.field.core C' →
    ∀ γ, Calculation.exponential C γ Q → Calculation.exponential C' (extendScaleCoefficient p.node γ) Q' →
      ∀ sign, (Q'.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries
  derivative : ∀ {C Q : PacketCore E.Tag E.F E.n E.b} {C' Q' : PacketCore D.Tag D.F D.n D.b},
    PacketRestriction E.field.core C → PacketRestriction D.field.core C' →
    (∀ sign, (C'.tree.array sign).toHahnSeries = p.reindexSeries (C.tree.array sign).toHahnSeries) →
    ∀ i, Calculation.derivativeStep C i Q → Calculation.derivativeStep C' (p.position i) Q' →
      ∀ sign, (Q'.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries

/-- Each evolving state still shares a common product with its original
stage, and retains the actual arrays of the visible original operands. -/
structure Retention.CalculationState (S : CurrentState E.Tag E.F E.b E.d)
    (Z : CurrentState D.Tag D.F D.b D.d) : Prop where
  arrays : p.FormulaState S Z
  old : PacketRestriction E.field.core (S.cores 0)
  new : PacketRestriction D.field.core (Z.cores 0)
  oldListed : JointGrowth.Recorded (S.cores 0) S.cores
  newListed : JointGrowth.Recorded (Z.cores 0) Z.cores
  oldRoom : S.SameRoom
  newRoom : Z.SameRoom

namespace Retention.CalculationState

variable {p} {S : CurrentState E.Tag E.F E.b E.d} {Z : CurrentState D.Tag D.F D.b D.d}

theorem advance (state : p.CalculationState S Z) {f : PacketFormula (E.d+1) E.n E.m E.k}
    {a : S.Execution} {b : Z.Execution} (old : interpretOn E.slots f S = some a)
    (new : interpretOn D.slots (p.raise f) Z = some b) : p.CalculationState a.change.next b.change.next :=
  ⟨state.arrays.advance p a.change b.change,packetRestriction_comp state.old a.change.context,
    packetRestriction_comp state.new b.change.context,a.change.listed state.oldListed,b.change.listed state.newListed,
    interpretOn_sameRoom state.oldRoom old,interpretOn_sameRoom state.newRoom new⟩

end Retention.CalculationState

private theorem initial_calculationState {sub : ℕ → ℕ} (same : p.SameStage sub) :
    p.CalculationState (CurrentState.initial E.slots E.anchors) (CurrentState.initial D.slots D.anchors) :=
  ⟨p.initial_formulaState same,E.history.compatible 0,D.history.compatible 0,E.history.ready.1,D.history.ready.1,
    E.history.slot_domain,D.history.slot_domain⟩

namespace PacketFormula
open private operation from Hilbert16.CleanRoom.PacketFormula
open private operation_done from Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}

private theorem calculation_operation {S : CurrentState Tag G c d}
    {v : Space (N+K) → ℝ} {spec : PacketCore Tag G N c → Prop} {out : S.Execution}
    (h : operation S v spec = some out) :
    ∃ (Q : PacketCore Tag G N c) (done : Calculation.Done S.cores S.regime v spec Q),
      out = S.append Q done := by
  obtain ⟨Q,done,eq,_⟩ := operation_done h
  exact ⟨Q,done,eq⟩

end PacketFormula

/-- Retention of the actual results during the successive collection of
analytic arguments. The arrays of earlier operands survive the later
argument restrictions. -/
private theorem collect_retained {r : ℕ} (args : Fin r → PacketFormula (E.d+1) E.n E.m E.k)
    (ih : ∀ i {S : CurrentState E.Tag E.F E.b E.d} {Z : CurrentState D.Tag D.F D.b D.d},
      p.CalculationState S Z → ∀ {a : S.Execution} {b : Z.Execution},
      interpretOn E.slots (args i) S = some a →
      interpretOn D.slots (p.raise (args i)) Z = some b → p.FormulaResult a b) :
    ∀ {S : CurrentState E.Tag E.F E.b E.d} {Z : CurrentState D.Tag D.F D.b D.d},
      p.CalculationState S Z → ∀ {a : Arguments S r} {b : Arguments Z r},
      collectCurrent r (fun i S' => interpretOn E.slots (args i) S') S = some a →
      collectCurrent r (fun i Z' => interpretOn D.slots (p.raise (args i)) Z') Z = some b →
      ∀ i sign, ((b.change.next.cores (b.selected i)).tree.array sign).toHahnSeries =
        p.reindexSeries ((a.change.next.cores (a.selected i)).tree.array sign).toHahnSeries := by
  induction r with
  | zero => intro S Z state a b old new i; exact Fin.elim0 i
  | succ r step =>
    intro S Z state a b old new
    rw [collectCurrent] at old new
    obtain ⟨head,hold,rest⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨tail,htail,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    obtain ⟨head',hnew,rest'⟩ := Option.bind_eq_some_iff.mp new
    obtain ⟨tail',htail',eq'⟩ := Option.bind_eq_some_iff.mp rest'
    cases Option.some.inj eq'
    have first := ih 0 state hold hnew
    have after := state.advance hold hnew
    have rest := step (fun i => args i.succ) (fun i => ih i.succ) after htail htail'
    intro i sign
    induction i using Fin.cases with
    | zero =>
      change ((tail'.change.next.cores (tail'.change.keep head'.slot)).tree.array sign).toHahnSeries =
        p.reindexSeries ((tail.change.next.cores (tail.change.keep head.slot)).tree.array sign).toHahnSeries
      rw [CurrentState.Change.kept_tree _ tail.change,CurrentState.Change.kept_tree _ tail'.change]
      exact first sign
    | succ i => exact rest i sign

set_option maxHeartbeats 8000000 in
/-- Every formula is interpreted on its actual successive current
state. The remaining monomial and independent derivative laws are
operation-level comparisons, independent of the expression tree. -/
theorem Retention.formula_result_of_leaves (leaf : p.FormulaSeriesLeaves)
    (f : PacketFormula (E.d+1) E.n E.m E.k) :
    ∀ {S : CurrentState E.Tag E.F E.b E.d} {Z : CurrentState D.Tag D.F D.b D.d},
      p.CalculationState S Z → ∀ {a : S.Execution} {b : Z.Execution},
      interpretOn E.slots f S = some a → interpretOn D.slots (p.raise f) Z = some b → p.FormulaResult a b := by
  induction f with
  | base i =>
    intro S Z state a b old new
    exact p.polynomialFormula_result (.base i) state.arrays old new
  | const z =>
    intro S Z state a b old new
    exact p.polynomialFormula_result (.const z) state.arrays old new
  | ordinary j =>
    intro S Z state a b old new
    obtain ⟨Q,oldDone,rfl⟩ := calculation_operation old
    obtain ⟨R,newDone,rfl⟩ := calculation_operation new
    intro sign
    rw [CurrentState.append_result,CurrentState.append_result]
    exact p.ordinary_formula_series j oldDone.2.2.2.2 newDone.2.2.2.2 sign
  | monomial γ =>
    intro S Z state a b old new
    obtain ⟨Q,oldDone,rfl⟩ := calculation_operation old
    obtain ⟨R,newDone,rfl⟩ := calculation_operation new
    intro sign
    rw [CurrentState.append_result,CurrentState.append_result]
    exact leaf.monomial state.old state.new γ oldDone.2.2.2.2 newDone.2.2.2.2 sign
  | add f g hf hg | mul f g hf hg =>
    intro S Z state a b old new
    simp only [interpretOn,Retention.raise,PacketFormula.map] at old new
    obtain ⟨left,hl,rest⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨right,hr,finish⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨last,hq,eq⟩ := Option.bind_eq_some_iff.mp finish
    cases Option.some.inj eq
    obtain ⟨left',hl',rest'⟩ := Option.bind_eq_some_iff.mp new
    obtain ⟨right',hr',finish'⟩ := Option.bind_eq_some_iff.mp rest'
    obtain ⟨last',hq',eq'⟩ := Option.bind_eq_some_iff.mp finish'
    cases Option.some.inj eq'
    have leftResult := hf state hl hl'
    have rightResult := hg (state.advance hl hl') hr hr'
    obtain ⟨Q,oldDone,rfl⟩ := calculation_operation hq
    obtain ⟨R,newDone,rfl⟩ := calculation_operation hq'
    intro sign
    change (((right'.change.next.append R newDone).result _).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((right.change.next.append Q oldDone).result _).core.tree.array sign).toHahnSeries
    rw [CurrentState.append_result,CurrentState.append_result]
    apply p.formula_polynomial_result _ oldDone.2.2.2.2.2.2 newDone.2.2.2.2.2.2
    intro i sign'
    fin_cases i
    · change ((right'.change.next.cores (right'.change.keep left'.slot)).tree.array sign').toHahnSeries =
          p.reindexSeries ((right.change.next.cores (right.change.keep left.slot)).tree.array sign').toHahnSeries
      rw [CurrentState.Change.kept_tree _ right.change,CurrentState.Change.kept_tree _ right'.change]
      exact leftResult sign'
    · exact rightResult sign'
  | deriv j f hf | freeDeriv j f hf =>
    intro S Z state a b old new
    simp only [interpretOn,Retention.raise,PacketFormula.map] at old new
    obtain ⟨arg,ha,rest⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨last,hq,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    obtain ⟨arg',ha',rest'⟩ := Option.bind_eq_some_iff.mp new
    obtain ⟨last',hq',eq'⟩ := Option.bind_eq_some_iff.mp rest'
    cases Option.some.inj eq'
    have child := hf state ha ha'
    have newState := state.advance ha ha'
    have oldContext := packetRestriction_comp newState.old (arg.change.next.compatible newState.oldListed newState.oldRoom arg.slot)
    have newContext := packetRestriction_comp newState.new (arg'.change.next.compatible newState.newListed newState.newRoom arg'.slot)
    obtain ⟨Q,oldDone,rfl⟩ := calculation_operation hq
    obtain ⟨R,newDone,rfl⟩ := calculation_operation hq'
    intro sign
    change (((arg'.change.next.append R newDone).result _).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((arg.change.next.append Q oldDone).result _).core.tree.array sign).toHahnSeries
    rw [CurrentState.append_result,CurrentState.append_result]
    apply leaf.derivative oldContext newContext child _ oldDone.2.2.2.2
    · simpa only [Calculation.Done.field_core,Retention.position,Fin.addCases_left,Fin.addCases_right] using newDone.2.2.2.2
  | analytic r G U args ih =>
    intro S Z state a b old new
    simp only [interpretOn,Retention.raise,PacketFormula.map] at old new
    obtain ⟨args₀,ha,rest⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨last,hq,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    obtain ⟨args₁,ha',rest'⟩ := Option.bind_eq_some_iff.mp new
    obtain ⟨last',hq',eq'⟩ := Option.bind_eq_some_iff.mp rest'
    cases Option.some.inj eq'
    have read := collect_retained p args (fun i => ih i) state ha ha'
    obtain ⟨Q,oldDone,rfl⟩ := calculation_operation hq
    obtain ⟨R,newDone,rfl⟩ := calculation_operation hq'
    intro sign
    change (((args₁.change.next.append R newDone).result _).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((args₀.change.next.append Q oldDone).result _).core.tree.array sign).toHahnSeries
    rw [CurrentState.append_result,CurrentState.append_result]
    exact p.current_analytic_step_series _ _ read G U oldDone.2.2.2.2 newDone.2.2.2.2 sign

/-- Signed formula arrays are compared at the actual current stage,
whose ordered names may contain additional quiet stores. -/
theorem Retention.formula_series_on_stage {sub : ℕ → ℕ} (same : p.SameStage sub)
    (leaves : p.FormulaSeriesLeaves) (f : PacketFormula (E.d+1) E.n E.m E.k)
    (old : (E.history.packet f).isSome) (new : (D.history.packet (p.raise f)).isSome) :
    ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries := by
  obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp (Option.some_get old).symm
  obtain ⟨b,hb,eq'⟩ := Option.map_eq_some_iff.mp (Option.some_get new).symm
  have actual := p.formula_result_of_leaves leaves f (initial_calculationState p same) ha hb
  intro sign
  rw [← eq,← eq']
  exact actual sign

/-- The signed arrays required by the actual store replay reduce to the
two operation-level formal comparisons on its current chart. -/
theorem retainedFormulaSeries_of_leaves
    (leaves : ∀ (E D : Endpoint source) (p : Retention E D) (sub : ℕ → ℕ),
      p.chronological sub → p.FormulaSeriesLeaves) : RetainedFormulaSeries source := by
  intro E D p sub chron f old new
  exact p.formula_series_on_stage chron.1 (leaves E D p sub chron) f old new

#print axioms Retention.formula_result_of_leaves
#print axioms Retention.formula_series_on_stage
#print axioms retainedFormulaSeries_of_leaves

end Hilbert16.CleanRoom
