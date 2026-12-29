import Hilbert16.PacketCalculus.CurrentMonomial
/-!
# Local formula of the lifted monomial

The fixed current monomial represents the exact normalization formula on
the original logarithm rooms, with no additional atoms or divisor conditions.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem formula_sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

/-- Exactly the current logarithms occur in a normalization formula. -/
theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m) (a : PacketAtom C) :
    a ∈ (PacketFormula.normalization sign j ν).atoms ↔
      ∃ i, a = .logarithm sign j i := by
  simp [PacketFormula.normalization, PacketFormula.atoms, formula_sum_atoms,
    eq_comm]

theorem formula_sum_regular (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change (f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x) ↔
      ∀ g ∈ f :: fs, g.RegularAt v x
    simp [ih]

/-- Exponential normalizations impose no inverse nonvanishing condition. -/
theorem normalization_regular (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).RegularAt v x := by
  simp [PacketFormula.normalization, PacketFormula.RegularAt, formula_sum_regular]

namespace CurrentRoom

variable {sign : Bool} {band : Fin m}

/-- Only the logarithm atoms used in the current normalization are needed. -/
def atomValues (R : CurrentRoom C sign band) :
    PacketAtom C → ComplexSpace (n + k) → ℂ
  | .logarithm s j i => if s = sign ∧ j = band then
      (C.logarithm sign band i).value (R.logarithm i) else 0
  | _ => 0

theorem monomial_formula (R : CurrentRoom C sign band) (γ : Space m)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign band (fun i => -γ i)).eval R.atomValues x =
      R.monomialValue γ x := by
  rw [normalization_eval]
  simp [atomValues, monomialValue, Finset.sum_neg_distrib]

end CurrentRoom

end Hilbert16.PacketCalculus
