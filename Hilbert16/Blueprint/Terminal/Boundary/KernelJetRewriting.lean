import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `KernelJetRewriting`

One declaration of `Hilbert16.Blueprint.Terminal.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A finite graph enlargement rewrites the old independent kernel and every
requested old ambient jet on an open set of old arguments. Original arguments
are retained as the first block. Each introduced graph equation has an
actual finite terminal expression on its independent ambient domain.
Source: 10-terminal.tex:846–946; 11-counting.tex:724–778. -/
structure KernelJetRewriting {a : ℕ} (K : ScalarKernel a) (words : Finset (List (Fin a))) where
  extra : ℕ
  graph : RegularGraph a extra
  old_domain : graph.base ⊆ K.domain
  callCount : ℕ
  call : Fin callCount → PrimitiveCall (a + extra)
  expression : ∀ word ∈ words, TerminalExpression call
  graph_expression : Fin extra → TerminalExpression call
  graph_regular : ∀ z ∈ graph.ambient, ∀ j, (graph_expression j).RegularAt z
  graph_identity : ∀ z ∈ graph.ambient, ∀ j,
    (graph_expression j).eval z = graph.equation z j
  calls_admitted : ∀ x ∈ graph.base, ∀ j,
    (call j).arguments (Fin.append x (graph.branch x)) ∈ (call j).primitive.kernel.domain
  regular : ∀ x ∈ graph.base, ∀ word hw,
    (expression word hw).RegularAt (Fin.append x (graph.branch x))
  identity : ∀ x ∈ graph.base, ∀ word hw,
    independentJet word K.transfer x = (expression word hw).eval (Fin.append x (graph.branch x))
