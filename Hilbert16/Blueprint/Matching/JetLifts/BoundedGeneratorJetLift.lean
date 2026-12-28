import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.LiftedGeneratorJets
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `BoundedGeneratorJetLift`

One declaration of `Hilbert16.Blueprint.Matching.JetLifts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

end TerminalExpression

/-- The common finite graph retains the original tuple, all normalized kernel
arguments and all bounded analytic-operation arguments. Its jet numerators
represent old derivatives before graph substitution.
Source: 11-counting.tex:551–666,724–836. -/
structure BoundedGeneratorJetLift {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a + n + extra)) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  added : ℕ
  graph : RegularGraph (a + n + extra) added
  graph_admissible : ∀ q, sequence (subsequence q) ∈ graph.base
  limit : Space ((a + n + extra) + added)
  converges : Tendsto (fun q => Fin.append (sequence (subsequence q))
    (graph.branch (sequence (subsequence q)))) atTop (𝓝 limit)
  jets : LiftedGeneratorJets G graph limit
