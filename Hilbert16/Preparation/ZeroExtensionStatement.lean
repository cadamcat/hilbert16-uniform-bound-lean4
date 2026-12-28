import Hilbert16.Preparation.Statements
/-!
# Definable extension by zero

A scalar function definable on a definable domain can be extended by
zero to a function definable on the whole coordinate space.
-/

namespace Hilbert16.Preparation

open Set

/-- Definable functions on definable sets admit globally definable zero extensions. -/
def DefinableZeroExtension : Prop :=
  ∀ (n : ℕ) (S : Set (Space n)) (f : Space n → ℝ),
    GloballySubanalytic S → GloballySubanalyticOn S f →
      ∃ g : Space n → ℝ, GloballySubanalyticOn univ g ∧
        (∀ x ∈ S, g x = f x) ∧ ∀ x ∉ S, g x = 0

end Hilbert16.Preparation
