import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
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

/-- The complete independent local formula clause for the actual central
monomial, ready for its packet atlas. Source: 04-calculus.tex:95–109,315–354. -/
theorem currentMonomial_local_formula (C : PacketCore Tag F n b) (γ : Space m)
    (r : (currentMonomial C γ).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (currentMonomial C γ).domain r) :
    let f := PacketFormula.normalization true C.firstBand (fun i => -γ i)
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (currentMonomial C γ).domain r ∧
      (∀ a ∈ f.atoms, ∃ r' : a.function.Representative,
        a.function.tag r' = (currentMonomial C γ).tag r ∧ W ⊆ a.function.domain r' ∧
          Set.EqOn (v a) (a.function.value r') W) ∧
      (∀ y ∈ W, f.RegularAt v y) ∧
        Set.EqOn ((currentMonomial C γ).value r) (f.eval v) W := by
  dsimp only
  refine ⟨r.domain, r.atomValues, r.domain_open, hx, Subset.rfl, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := (normalization_atoms _ _ _ _).mp ha
    refine ⟨r.logarithm i, r.logarithm_lift i,
      fun y hy => ((r.mem_domain y).mp hy).1 i, ?_⟩
    intro y _
    simp [CurrentRoom.atomValues, PacketAtom.function]
  · intro y _
    exact normalization_regular _ _ _ _ _
  · intro y _
    exact (r.monomial_formula γ y).symm

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.formula_sum_atoms
#print axioms Hilbert16.PacketCalculus.normalization_atoms
#print axioms Hilbert16.PacketCalculus.normalization_regular
#print axioms Hilbert16.PacketCalculus.CurrentRoom.monomial_formula
#print axioms Hilbert16.PacketCalculus.currentMonomial_local_formula

