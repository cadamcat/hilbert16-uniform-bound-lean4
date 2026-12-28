import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `KernelBoundaryReduction`

One declaration of `Hilbert16.Blueprint.Terminal.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A boundary reduction keeps an exact subsequence, actual graph inputs and
all old ambient derivative identities, including when strict margins vanish.
The internal graph factorization is not a geometric passage word.
Source: 10-terminal.tex:9–49,846–1134. -/
structure KernelBoundaryReduction {a : ℕ} (K : ScalarKernel a)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  rewriting : KernelJetRewriting K words
  admissible : ∀ q, sequence (subsequence q) ∈ rewriting.graph.base
  alternative :
    Nonempty (BoundedKernelCorner rewriting
      (fun q => Fin.append (sequence (subsequence q)) (rewriting.graph.branch (sequence (subsequence q))))) ∨
    Nonempty (DivergentKernelCorner rewriting
      (fun q => Fin.append (sequence (subsequence q)) (rewriting.graph.branch (sequence (subsequence q)))))
