import Hilbert16.Blueprint.Controls
import Hilbert16.GeneratorJets.CoreDefs
import Hilbert16.Blueprint.Matching.JetLifts.BoundedGeneratorJetLift
/-!
# Helper statements for the bounded terminal generator-jet compiler.

Each helper below is a `Prop` recording an exact statement. The final assembly
`C4` consumes the compiler output `M8`. This file contains no proofs.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

variable {a n m extra : ℕ} {S : Blueprint.OpenSystem a n m}
  (E : Blueprint.TerminalSystem S) (G : S.Generated extra)
  {sequence : ℕ → Blueprint.Space (a + n + extra)}
  (C : Blueprint.BoundedTerminalJetCorner E G sequence)

/-! ## Word bounds and projection jets (core) -/

/-! ## Regular graph combinators (mechanical) -/

/-- M4: positive B-th roots converge along convergent positive bases. -/
def rootConvergeStatement : Prop :=
  ∀ (t : ℕ → ℝ) (t₀ : ℝ) (B : ℕ), 1 ≤ B → (∀ k, 0 < t k) → 0 ≤ t₀ →
    Filter.Tendsto t Filter.atTop (nhds t₀) →
    Filter.Tendsto (fun k => Real.rpow (t k) ((1 : ℝ) / B)) Filter.atTop
      (nhds (Real.rpow t₀ ((1 : ℝ) / B)))

/-! ## The finite compiler (M8) -/

/-- A terminal expression with no `rationalPower` nodes. -/
def RpowFree {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression P → Prop
  | .constant _ | .coordinate _ | .primitive _ _ | .affineExponential _ _ => True
  | .rationalPower _ _ => False
  | .add f g | .mul f g => RpowFree f ∧ RpowFree g
  | .inv f => RpowFree f
  | .analytic _ _ args => ∀ j, RpowFree (args j)

/-- A terminal expression with no `.analytic` nodes. -/
def AnalyticFree {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression P → Prop
  | .constant _ | .coordinate _ | .primitive _ _ | .affineExponential _ _ |
      .rationalPower _ _ => True
  | .add f g | .mul f g => AnalyticFree f ∧ AnalyticFree g
  | .inv f => AnalyticFree f
  | .analytic _ _ _ => False

/-- One analytic-node table entry after recursive elimination: the operation,
its already-eliminated arguments, and the absolute coordinate block holding
the argument values. Positions are stated through the entry itself so the
consumer never searches expression trees. -/
structure OccEntry {Df qn : ℕ} (Q : Fin qn → Blueprint.PrimitiveCall Df)
    (liftM : Blueprint.Space (a + n + extra) → Blueprint.Space Df) where
  arity : ℕ
  op : Blueprint.BoundedAnalyticOperation arity
  args : Fin arity → Blueprint.TerminalExpression Q
  argsRpowFree : ∀ j, RpowFree (args j)
  block : Fin arity ↪ Fin Df
  blockEq : ∀ x : Blueprint.Space (a + n + extra),
    ∀ l, liftM x (block l) = (args l).eval (liftM x)

/-- Output of the finite expression compiler. All dimensions, maps and tables
are explicit; graphs, limits, subsequences and quotient representations are
assembled by the consumer (`C3`/`C4`). -/
structure CompilerData where
  addC : ℕ
  liftM : Blueprint.Space (a + n + extra) → Blueprint.Space ((a + n + extra) + addC)
  liftM_first : ∀ x (i : Fin (a + n + extra)),
    liftM x (Fin.castAdd addC i) = x i
  midEmb : Fin (midDim E G C) ↪ Fin ((a + n + extra) + addC)
  midEmbEq : ∀ x (i : Fin (midDim E G C)),
    liftM x (midEmb i) = Fin.append x (branchTuple E G C x) i
  qn : ℕ
  Q : Fin qn → Blueprint.PrimitiveCall ((a + n + extra) + addC)
  reindex : CombinedIdx E G C → Fin qn
  reindex_inj : Function.Injective reindex
  reindex_argCount : ∀ c, (Q (reindex c)).argumentCount =
    (combinedCalls E G C c).argumentCount
  reindex_primitive : ∀ c, reindex_argCount c ▸ (Q (reindex c)).primitive =
    (combinedCalls E G C c).primitive
  reindex_args : ∀ c x, reindex_argCount c ▸ (Q (reindex c)).arguments (liftM x) =
    (combinedCalls E G C c).arguments (Fin.append x (branchTuple E G C x))
  BaseM : Blueprint.Space (a + n + extra) → Prop
  BaseM_core : ∀ x, BaseM x →
    (∀ j : UsedOld E, oldArgs E j x ∈ (cornerRewriting E G C j).graph.base) ∧
      x ∈ G.domain
  rd : ℕ
  rootBase : Fin rd → Fin (midDim E G C)
  rootB : Fin rd → ℕ
  rootB_pos : ∀ k, 1 ≤ rootB k
  rootPos : Fin rd ↪ Fin addC
  rootVal : ∀ x (k : Fin rd),
    liftM x (Fin.natAdd (a + n + extra) (rootPos k)) =
      Real.rpow (Fin.append x (branchTuple E G C x) (rootBase k))
        ((1 : ℝ) / rootB k)
  rootPositive : ∀ x, BaseM x → ∀ k, 0 <
    Fin.append x (branchTuple E G C x) (rootBase k)
  occN : ℕ
  occs : Fin occN → OccEntry Q liftM
  jetExprEq : ∀ (j : Fin m) (w : List (Fin (a + n + extra))),
    w.length ≤ G.demandOrder → Blueprint.TerminalExpression Q
  jetExprEq_free : ∀ j w hw, RpowFree (jetExprEq j w hw)
  jetExprEq_reg : ∀ j w hw x, BaseM x →
    (jetExprEq j w hw).RegularAt (liftM x)
  jetExprEq_eval : ∀ j w hw x, BaseM x →
    (jetExprEq j w hw).eval (liftM x) =
      Blueprint.independentJet w (fun y => S.equation (S.original extra y) j) x
  jetExprMg : ∀ (j : Fin S.marginCount) (w : List (Fin (a + n + extra))),
    w.length ≤ G.demandOrder → Blueprint.TerminalExpression Q
  jetExprMg_free : ∀ j w hw, RpowFree (jetExprMg j w hw)
  jetExprMg_reg : ∀ j w hw x, BaseM x →
    (jetExprMg j w hw).RegularAt (liftM x)
  jetExprMg_eval : ∀ j w hw x, BaseM x →
    (jetExprMg j w hw).eval (liftM x) =
      Blueprint.independentJet w (fun y => S.margin j (S.original extra y)) x
  seqBaseM : ∀ q, BaseM (sequence (C.subsequence q))

/-- M8: the finite expression compiler exists. -/
def compilerStatement : Prop := Nonempty (CompilerData E G C)

/-! ## Quotient induction and assembly (core) -/

/-- C4: compiler data plus quotient/graph data give the generator-jet lift,
hence the frozen package. -/
def assemblyStatement : Prop :=
  ∀ _ : CompilerData E G C, Nonempty (Blueprint.BoundedGeneratorJetLift G sequence)

end Hilbert16.GeneratorJets
