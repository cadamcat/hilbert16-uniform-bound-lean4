import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `DivergentTerminalGraph`

One declaration of `Hilbert16.Blueprint.Matching.UnboundedRecords`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

/-- A fixed finite enlargement retains the old tuple and all its graph
relations. Its residuals are finite expressions in independent terminal
jets, not restrictions of those jets to physical parameter ties.
Source: 11-counting.tex:704–778,838–879. -/
structure DivergentTerminalGraph {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a + n + extra)) where
  added : ℕ
  graph : RegularGraph (a + n + extra) added
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  admissible : ∀ q, sequence (subsequence q) ∈ graph.base
  callCount : ℕ
  call : Fin callCount → PrimitiveCall ((a + n + extra) + added)
  equationCount : ℕ
  equation : Fin equationCount → TerminalExpression call
  domain : Set (Space ((a + n + extra) + added))
  domain_open : IsOpen domain
  regular : ∀ z ∈ domain, ∀ j, (equation j).RegularAt z
  retains : ∀ z ∈ domain, (fun j => z (Fin.castAdd added j)) ∈ G.domain
  zero_germ : ∀ q, ∃ U : Set (Space ((a + n + extra) + added)),
    IsOpen U ∧ Fin.append (sequence (subsequence q)) (graph.branch (sequence (subsequence q))) ∈ U ∧
      ∀ z ∈ U, (z ∈ domain ∧ ∀ j, (equation j).eval z = 0) ↔
        z ∈ (fun x => Fin.append x (graph.branch x)) '' (G.zeros ∩ graph.base)
  coordinate : Fin ((a + n + extra) + added)
  diverges : Tendsto (fun q => |(Fin.append (sequence (subsequence q))
    (graph.branch (sequence (subsequence q)))) coordinate|) atTop atTop
