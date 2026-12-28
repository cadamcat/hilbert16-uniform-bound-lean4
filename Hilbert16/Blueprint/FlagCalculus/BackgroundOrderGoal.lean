import Hilbert16.Blueprint.Controls
/-! # Restriction of finite background Taylor controls to lower orders -/

namespace Hilbert16.Blueprint

/-- Restrict one background control to a lower finite order, using the
original common real reference-jet bound on the named forward range.
Keep the literal functions and the entire admitted part of the old domain;
only the finite unit-height and forward cutoffs are added.
Source: 04-calculus.tex:34–57,751–786. -/
def BackgroundOrderRestrictionStatement : Prop :=
  ∀ (N M : ℕ), M ≤ N → ∀ (B : ControlledBackground N) (start K : ℝ), 0 < K →
    (∀ a, a ≤ N + 1 → ∀ u : ℝ, start < u → ‖realJet a B.reference u‖ ≤ K) →
    ∃ C : ControlledBackground M,
      C.domain = {z ∈ B.domain | start < z.re ∧ |z.im| < 1} ∧
      C.reference = B.reference ∧ C.value = B.value ∧
      C.constant = B.constant + ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K

end Hilbert16.Blueprint
