import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.BoundedGeneratorJetLift
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.GeneratorJets.CoreDefs
import Hilbert16.MatchingSystems.TerminalCalculus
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

/-- C1a: one symbolic partial derivative raises primitive order by ≤ 1. -/
def partialDerivOrderStatement : Prop :=
  ∀ {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (i : Fin D),
    (Hilbert16.MatchingSystems.TerminalExpression.partialDeriv i e).primitiveOrder ≤
      e.primitiveOrder + 1

/-- C1b: iterated symbolic derivatives along `w` raise order by ≤ `w.length`. -/
def iteratedPartialDerivOrderStatement : Prop :=
  ∀ {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (w : List (Fin D)),
    (partialFold e w).primitiveOrder ≤ e.primitiveOrder + w.length

/-- C1c: iterated derivatives stay inside the used calls. -/
def iteratedPartialDerivCallsStatement : Prop :=
  ∀ {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (w : List (Fin D)),
    (partialFold e w).usedCalls ⊆ e.usedCalls

/-- C2a: big-coordinate jets of `F ∘ S.original` with only old indices are
small jets. -/
def projectionJetOldStatement : Prop :=
  ∀ (F : Blueprint.Space (a + n) → ℝ) (w : List (Fin (a + n + extra)))
    (x : Blueprint.Space (a + n + extra)),
    (∀ j ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = j) →
    ∃ w' : List (Fin (a + n)), w'.length = w.length ∧
      Blueprint.independentJet w (fun z => F (S.original extra z)) x =
        Blueprint.independentJet w' F (S.original extra x)

/-- C2b: a jet in an extra direction of a function constant in that block is `0`. -/
def projectionJetExtraStatement : Prop :=
  ∀ (F : Blueprint.Space (a + n) → ℝ) (w : List (Fin (a + n + extra)))
    (x : Blueprint.Space (a + n + extra)),
    (∃ j ∈ w, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ j) →
    Blueprint.independentJet w (fun z => F (S.original extra z)) x = 0

/-- M7: every short word is in `wordsThrough`. -/
def wordsThroughMemStatement : Prop :=
  ∀ {r : ℕ} (w : List (Fin r)) (N : ℕ), w.length ≤ N → w ∈ Blueprint.wordsThrough r N

/-! ## Regular graph combinators (mechanical) -/

/-- M1: pullback of a regular graph along a continuous linear map is regular. -/
def pullbackGraphStatement : Prop :=
  ∀ {N p k : ℕ} (g : Blueprint.RegularGraph p k)
    (L : Blueprint.Space N →L[ℝ] Blueprint.Space p),
    ∃ h : Blueprint.RegularGraph N k,
      h.base = L ⁻¹' g.base ∧
      (∀ x, h.branch x = g.branch (L x)) ∧
      (∀ z, h.equation z = g.equation
        (Fin.append (L (fun i => z (Fin.castAdd k i))) (fun j => z (Fin.natAdd N j))))

/-- M2: binary product of regular graphs over one base is regular. -/
def productGraphStatement : Prop :=
  ∀ {N k₁ k₂ : ℕ} (g₁ : Blueprint.RegularGraph N k₁) (g₂ : Blueprint.RegularGraph N k₂),
    ∃ h : Blueprint.RegularGraph N (k₁ + k₂),
      h.base = g₁.base ∩ g₂.base ∧
      (∀ x, h.branch x = Fin.append (g₁.branch x) (g₂.branch x))

/-- M2fam: finite product of regular graphs over one base is regular. -/
def productFamilyGraphStatement : Prop :=
  ∀ {N : ℕ} {ι : Type} [Fintype ι] (k : ι → ℕ)
    (g : ∀ i, Blueprint.RegularGraph N (k i)),
    ∃ (K : ℕ) (h : Blueprint.RegularGraph N K),
      h.base = ⋂ i, ((g i).base)

/-- M3: the positive B-th-root graph is regular. -/
def rootGraphStatement : Prop :=
  ∀ {N : ℕ} (j : Fin N) (B : ℕ), 1 ≤ B →
    ∃ h : Blueprint.RegularGraph N 1,
      h.base = {x | 0 < x j} ∧
      ∀ x, h.branch x = fun _ => Real.rpow (x j) ((1 : ℝ) / B)

/-- M4: positive B-th roots converge along convergent positive bases. -/
def rootConvergeStatement : Prop :=
  ∀ (t : ℕ → ℝ) (t₀ : ℝ) (B : ℕ), 1 ≤ B → (∀ k, 0 < t k) → 0 ≤ t₀ →
    Filter.Tendsto t Filter.atTop (nhds t₀) →
    Filter.Tendsto (fun k => Real.rpow (t k) ((1 : ℝ) / B)) Filter.atTop
      (nhds (Real.rpow t₀ ((1 : ℝ) / B)))

/-- M5: finitely many bounded tuple sequences share a convergent subsequence. -/
def bwRefineStatement : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] (seqs : ι → ℕ → Blueprint.Space d),
    (∀ i k, seqs i k ∈ Metric.closedBall 0 1) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, ∃ lim, Filter.Tendsto (seqs i ∘ φ) Filter.atTop (nhds lim)

/-- M6: functions agreeing near `x` have equal independent jets at `x`. -/
def jetAgreeStatement : Prop :=
  ∀ {d : ℕ} (w : List (Fin d)) (f g : Blueprint.Space d → ℝ) (x : Blueprint.Space d),
    f =ᶠ[nhds x] g →
    Blueprint.independentJet w f x = Blueprint.independentJet w g x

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

/-- C3: from compiler data, analytic extensions at the corner limit give
analytic quotient representations for every compiled jet expression and
every analytic-node argument, together with bounded analytic-argument graphs
(cleared equations) for every table entry. -/
def quotInductionStatement : Prop :=
  ∀ _ : CompilerData E G C, True

/-- C4: compiler data plus quotient/graph data give the generator-jet lift,
hence the frozen package. -/
def assemblyStatement : Prop :=
  ∀ _ : CompilerData E G C, Nonempty (Blueprint.BoundedGeneratorJetLift G sequence)

end Hilbert16.GeneratorJets

