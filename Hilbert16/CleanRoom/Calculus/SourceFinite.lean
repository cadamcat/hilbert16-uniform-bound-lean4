import Hilbert16.CleanRoom.Calculus.RawReadings
/-! # The finite index set of a scalar, its equations and their symbols -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Series

/-- A code of a source by finitely many values. -/
def Source.code {m q : ℕ} : Source m q → Option (Fin q ⊕ (Fin m × Fin q × Bool))
  | .main => none
  | .equation r => some (.inl r)
  | .symbol j i imaginary => some (.inr (j, i, imaginary))

theorem Source.code_injective {m q : ℕ} : Function.Injective (Source.code (m := m) (q := q)) := by
  intro a a' h
  cases a <;> cases a' <;> simp_all [Source.code]

instance {m q : ℕ} : Finite (Source m q) := Finite.of_injective _ Source.code_injective

end Hilbert16.CleanRoom.Series
