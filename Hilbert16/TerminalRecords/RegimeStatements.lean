import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Finite kernel regimes: dichotomy statements

A fixed finite terminal system on a generated total-zero sequence either
retains one common bounded old-jet corner or compiles to a divergent finite
regular graph with exact retained residual formulas. The helpers below split
that dichotomy into per-kernel reductions, a finite diagonal combination, a
classical bounded-or-divergent alternative, simultaneous kernel graphs, and
the two assemblies. Sources: `11-counting.tex:704-836`;
`10-terminal.tex:846-1134`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- At total zeros, every used primitive call receives arguments in its
independent kernel domain, through the retained terminal identities. -/
def KernelArgumentRegularStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ (j : Fin E.callCount), j ∈ E.usedCalls →
      ∀ q, (E.call j).arguments (S.original extra (sequence q)) ∈
        (E.call j).primitive.kernel.domain

/-- Each admitted primitive kernel admits the frozen boundary reduction on
every fixed finite word set, along any domain-valued sequence. This is the
exact frozen per-kernel package applied to the call arguments. -/
def PerKernelReductionStatement : Prop :=
  ∀ {a : ℕ} (P : AdmittedPrimitive a) (words : Finset (List (Fin a)))
    (sequence : ℕ → Space a),
    (∀ q, sequence q ∈ P.kernel.domain) →
    Nonempty (KernelBoundaryReduction P.kernel words sequence)

/-- A bounded kernel corner persists along every further increasing
subsequence, at the same limit. -/
def BoundedCornerReindexStatement : Prop :=
  ∀ {a : ℕ} {K : ScalarKernel a} {words : Finset (List (Fin a))}
    {R : KernelJetRewriting K words} {sequence : ℕ → Space (a + R.extra)}
    (C : BoundedKernelCorner R sequence) (σ : ℕ → ℕ) (_ : StrictMono σ),
    Nonempty (BoundedKernelCorner R (sequence ∘ σ))

/-- A divergent kernel corner persists along every further increasing
subsequence, at the same coordinate. -/
def DivergentCornerReindexStatement : Prop :=
  ∀ {a : ℕ} {K : ScalarKernel a} {words : Finset (List (Fin a))}
    {R : KernelJetRewriting K words} {sequence : ℕ → Space (a + R.extra)}
    (C : DivergentKernelCorner R sequence) (σ : ℕ → ℕ) (_ : StrictMono σ),
    Nonempty (DivergentKernelCorner R (sequence ∘ σ))

/-- Finitely many per-kernel reductions share one common increasing
subsequence, retaining every rewriting, every admissibility and every
per-kernel alternative along it. -/
def FiniteDiagonalCombinationStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)),
    (∀ q, sequence q ∈ G.zeros) →
    (∀ (j : Fin E.callCount), j ∈ E.usedCalls →
      Nonempty (KernelBoundaryReduction (E.call j).primitive.kernel
        (wordsThrough (E.call j).argumentCount
          (E.primitiveOrder + G.demandOrder))
        (fun q => (E.call j).arguments (S.original extra (sequence q))))) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ (j : Fin E.callCount) (hj : j ∈ E.usedCalls),
        ∃ R : KernelJetRewriting (E.call j).primitive.kernel
          (wordsThrough (E.call j).argumentCount
            (E.primitiveOrder + G.demandOrder)),
          (∀ q, (E.call j).arguments (S.original extra (sequence (σ q))) ∈
            R.graph.base) ∧
          (Nonempty (BoundedKernelCorner R
            (fun q => Fin.append
              ((E.call j).arguments (S.original extra (sequence (σ q))))
              (R.graph.branch
                ((E.call j).arguments (S.original extra (sequence (σ q))))))) ∨
           Nonempty (DivergentKernelCorner R
            (fun q => Fin.append
              ((E.call j).arguments (S.original extra (sequence (σ q))))
              (R.graph.branch
                ((E.call j).arguments (S.original extra (sequence (σ q))))))))

/-- Every sequence in finite dimension either has a convergent subsequence
or has one coordinate diverging in absolute value along a subsequence. -/
def EnlargedDichotomyStatement : Prop :=
  ∀ {N : ℕ} (Z : ℕ → Space N),
    (∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L : Space N, Tendsto (Z ∘ σ) atTop (𝓝 L)) ∨
    (∃ c : Fin N, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun q => |Z (σ q) c|) atTop atTop)

/-- Finitely many kernel graphs over one shared base combine into one
simultaneous regular graph, with disjoint coordinate blocks carrying the
component branches and equations. -/
def SimultaneousKernelGraphStatement : Prop :=
  ∀ {B d : ℕ} (dargs : Fin d → ℕ) (K : ∀ j, ScalarKernel (dargs j))
    (argmap : ∀ j, Space B → Space (dargs j))
    (_ : ∀ j, AnalyticOnNhd ℝ (argmap j) Set.univ)
    (words : ∀ j, Finset (List (Fin (dargs j))))
    (R : ∀ j, KernelJetRewriting (K j) (words j)),
    ∃ added : ℕ, ∃ graph : RegularGraph B added,
      ∃ comp : ∀ j, Fin (R j).extra ↪ Fin added,
        (∀ j₁ j₂, j₁ ≠ j₂ →
          Disjoint (Set.range (comp j₁)) (Set.range (comp j₂))) ∧
        (∀ i, ∃ j, i ∈ Set.range (comp j)) ∧
        (∀ x, x ∈ graph.base ↔ ∀ j, argmap j x ∈ (R j).graph.base) ∧
        (∀ x (hx : x ∈ graph.base) j e,
          graph.branch x (comp j e) = (R j).graph.branch (argmap j x) e)

/-- A convergent tail of a sequence cannot diverge in absolute value at any
fixed coordinate. -/
def ConvergentNotDivergentStatement : Prop :=
  ∀ {N : ℕ} (f : ℕ → Space N) (L : Space N) (c : Fin N),
    Tendsto f atTop (𝓝 L) → ¬ Tendsto (fun q => |f q c|) atTop atTop

/-- Cleared residual data: every generated equation and margin is carried by
an actual finite terminal expression over explicitly listed calls, with its
nonzero divisors retained and its values matching on graph points. The
divergent-coordinate case needs no limit point. -/
structure ClearedResidualData {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (added : ℕ) (graph : RegularGraph (a + n + extra) added) where
  callCount : ℕ
  call : Fin callCount → PrimitiveCall ((a + n + extra) + added)
  equationCount : ℕ
  equation : Fin equationCount → TerminalExpression call
  domain : Set (Space ((a + n + extra) + added))
  domain_open : IsOpen domain
  regular : ∀ z ∈ domain, ∀ j, (equation j).RegularAt z
  retains : ∀ z ∈ domain, (fun j => z (Fin.castAdd added j)) ∈ G.domain
  zero_germ : ∀ (sequence : ℕ → Space (a + n + extra))
    (subsequence : ℕ → ℕ),
    (∀ q, sequence (subsequence q) ∈ graph.base) →
    ∀ q, ∃ U : Set (Space ((a + n + extra) + added)),
      IsOpen U ∧
        Fin.append (sequence (subsequence q))
          (graph.branch (sequence (subsequence q))) ∈ U ∧
        ∀ z ∈ U, (z ∈ domain ∧ ∀ j, (equation j).eval z = 0) ↔
          z ∈ (fun x => Fin.append x (graph.branch x)) '' (G.zeros ∩ graph.base)

/-- From cleared residuals, the divergent enlarged tuple carries the full
divergent graph: the residuals are regular, retained, and germ-faithful,
and the divergent coordinate survives. -/
def DivergentGraphAssemblyStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S)
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {added : ℕ} {graph : RegularGraph (a + n + extra) added}
    (D : ClearedResidualData E G added graph)
    (subsequence : ℕ → ℕ) (_ : StrictMono subsequence)
    (_ : ∀ q, sequence (subsequence q) ∈ graph.base)
    (coordinate : Fin ((a + n + extra) + added))
    (_ : Tendsto (fun q => |(Fin.append (sequence (subsequence q))
      (graph.branch (sequence (subsequence q)))) coordinate|) atTop atTop),
    Nonempty (DivergentTerminalGraph G sequence)

/-- Cleared residuals are compiled from the retained terminal equations and
the generated expressions: generated `differentiate` nodes by formal
terminal-expression derivatives, old equations and margins by the retained
terminal system, all through coordinate renaming. The divergent graph is
trivial (no extra coordinates): residuals are exact finite formulas on the
original tuple, and the divergent coordinate is an original one. No kernel
rewriting graph is needed on this branch. -/
def ResidualCompilationStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra),
    ∃ graph : RegularGraph (a + n + extra) 0,
      (∀ x, x ∈ graph.base) ∧ Nonempty (ClearedResidualData E G 0 graph)

/-- Convergent combined corners assemble to one common bounded old-jet
corner: the projected limit, the retained rewritings, and the reindexed
per-kernel bounded corners. -/def BoundedCornerAssemblyStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ (R : ∀ (j : Fin E.callCount), j ∈ E.usedCalls →
        KernelJetRewriting (E.call j).primitive.kernel
          (wordsThrough (E.call j).argumentCount
            (E.primitiveOrder + G.demandOrder)))
      (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ (j : Fin E.callCount) (hj : j ∈ E.usedCalls) q,
        (E.call j).arguments (S.original extra (sequence (σ q))) ∈
          (R j hj).graph.base)
      (corners : ∀ (j : Fin E.callCount) (hj : j ∈ E.usedCalls),
        Nonempty (BoundedKernelCorner (R j hj)
          (fun q => Fin.append
            ((E.call j).arguments (S.original extra (sequence (σ q))))
            ((R j hj).graph.branch
              ((E.call j).arguments (S.original extra (sequence (σ q))))))))
      (σ' : ℕ → ℕ) (_ : StrictMono σ')
      (L : Space (a + n + extra))
      (_ : Tendsto (sequence ∘ σ ∘ σ') atTop (𝓝 L)),
    Nonempty (BoundedTerminalJetCorner E G sequence)

/-- Formal differentiation of finite terminal expressions: every expression
has a derivative expression in the same calls, with matching values and
regularity at regular points, once all used kernel transfers are analytic
on their domains. Primitive leaves step to higher jet words; analytic
operation leaves use analytic partial derivatives; sums, products,
inverses and rational powers use the finite Leibniz, quotient and power
rules. -/
def TerminalExpressionFormalDerivativeStatement : Prop :=
  ∀ {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) (i : Fin D),
    (∀ j ∈ e.usedCalls,
      AnalyticOnNhd ℝ (P j).primitive.kernel.transfer
        (P j).primitive.kernel.domain) →
    ∃ e' : TerminalExpression P,
      (∀ x : Space D, e.RegularAt x →
        fderiv ℝ e.eval x (Pi.single i 1) = e'.eval x) ∧
      (∀ x : Space D, e.RegularAt x → e'.RegularAt x)

/-- Renaming finite terminal expressions along a coordinate embedding:
slots compose with the embedding, with matching values and regularity
through precomposition. -/
def TerminalExpressionRenameStatement : Prop :=
  ∀ {D D' calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) (embed : Fin D ↪ Fin D'),
    ∃ (P' : Fin calls → PrimitiveCall D') (e' : TerminalExpression P'),
      (∀ x' : Space D', e'.eval x' = e.eval (fun j => x' (embed j))) ∧
      (∀ x' : Space D', e'.RegularAt x' ↔ e.RegularAt (fun j => x' (embed j)))

/-- Generated expressions are continuous with open regularity loci: the
old equations and margins are analytic, and differentiation preserves
continuity. -/
def GeneratedExpressionSmoothStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    (e : OpenSystem.Expression S extra),
    Continuous (OpenSystem.Expression.eval e) ∧
      IsOpen {z : Space (a + n + extra) | e.RegularAt z}

/-- No branch blow-up (hypothesis H2): every divergent kernel corner
diverges at an original-argument coordinate, never in the rewriting graph's
extra block. Under H2, convergent originals force every kernel bounded, via
`ConvergentNotDivergentStatement`. The route below uses the exact graph
equations; this one serves the old-block case split. -/
def NoBranchBlowupStatement : Prop :=
  ∀ {a : ℕ} {K : ScalarKernel a} {words : Finset (List (Fin a))}
    {R : KernelJetRewriting K words} {seq : ℕ → Space (a + R.extra)}
    (C : DivergentKernelCorner R seq),
    ∃ j0 : Fin a, C.coordinate = Fin.castAdd R.extra j0

/-- A kernel rewriting graph lifts along the old-argument projection to a
regular graph over the full terminal tuple, keeping the same added block:
the base is the preimage of the kernel base under old arguments, the branch
evaluates the kernel branch there, equations precompose the kernel equations
with the enlarged projection, and the ambient is the corresponding preimage.
Admissibility transports along any sequence. -/
def LiftedKernelGraphStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount) (_ : j ∈ E.usedCalls)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))),
    ∃ graph : RegularGraph (a + n + extra) R.extra,
      (∀ x, x ∈ graph.base ↔ (E.call j).arguments (S.original extra x) ∈
        R.graph.base) ∧
      (∀ x (hx : x ∈ graph.base), graph.branch x =
        R.graph.branch ((E.call j).arguments (S.original extra x)))

/-- Branch-divergent residuals: with the frozen exact graph
equations, a divergent kernel corner in the rewriting extra block compiles,
together with the retained old residuals, to the full divergent terminal
graph. The lifted graph carries the divergent extra coordinate; the renamed
graph equations join the residual system, so the zero germ stays faithful
by graph uniqueness. -/
def BranchDivergentResidualStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ (j : Fin E.callCount) (_ : j ∈ E.usedCalls)
      (R : KernelJetRewriting (E.call j).primitive.kernel
        (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
      (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ q, (E.call j).arguments (S.original extra (sequence (σ q))) ∈
        R.graph.base)
      (C : DivergentKernelCorner R (fun q => Fin.append
        ((E.call j).arguments (S.original extra (sequence (σ q))))
        (R.graph.branch ((E.call j).arguments (S.original extra (sequence (σ q)))))))
      (j1 : Fin R.extra),
      C.coordinate = Fin.natAdd _ j1 →
      Nonempty (DivergentTerminalGraph G sequence)

end Hilbert16.TerminalRecords
