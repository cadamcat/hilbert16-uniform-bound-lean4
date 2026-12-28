import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `ConnectorCatalog`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The finite ordinary connector models admit every sufficiently short
subarc through a nonsingular event, uniformly in their normalized coefficient
box, rather than asserting that an arbitrary long graph arc is such a model.
Source: 11-counting.tex:270–298. -/
structure ConnectorCatalog (d : ℕ) where
  count : ℕ
  letter : Fin count → TerminalLetter
  ordinary : ∀ j, Nonempty (OrdinaryKernelExtension (letter j).presentation.kernel)
  complete : ∀ V, V.DegreeLE d → ∀ curve, IsSolution V curve → ∀ t,
    V.toFun (curve t) ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ start finish,
      t - δ < start → start < finish → finish < t + δ →
      ∃ j, Nonempty (TerminalSubarc (letter j) V curve start finish)
