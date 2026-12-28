import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `BoundedTerminalJetCorner`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

end TerminalExpression

/-- One common subsequence of bounded enlarged terminal corners. Every
needed old independent derivative is rewritten by the exact kernel identity,
and all new kernel factors have their actual analytic extensions.
Source: 11-counting.tex:724–836. -/
structure BoundedTerminalJetCorner {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  originalLimit : Space (a + n + extra)
  original_converges : Tendsto (fun q => sequence (subsequence q)) atTop (𝓝 originalLimit)
  domain : ∀ q, sequence (subsequence q) ∈ G.domain
  rewriting : ∀ j ∈ E.usedCalls, KernelJetRewriting (E.call j).primitive.kernel
    (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))
  admitted : ∀ j hj q, (E.call j).arguments (S.original extra (sequence (subsequence q))) ∈
    (rewriting j hj).graph.base
  bounded : ∀ j hj, Nonempty (BoundedKernelCorner (rewriting j hj) (fun q =>
    let x := (E.call j).arguments (S.original extra (sequence (subsequence q)))
    Fin.append x ((rewriting j hj).graph.branch x)))
