import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
/-!
# Canonical finite coefficient formulas under support refinement

Different raw cutoffs can give different recursion depths and seed sets.
The finite polynomial of every retained correction coefficient nevertheless
agrees exactly. Its inputs remain the original Taylor and inverse atoms.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {q : ℕ}

/-- One universal inverse-normalized polynomial weight, independent of
the seed cutoff and of the recursion depth. -/
def owningPolynomialWeight (seed : Retest.FlagExponent 1) (degree : ℕ)
    (v : Fin degree → Fin q → OwningCoefficientPolynomial q) :
    Fin q → OwningCoefficientPolynomial q := fun i =>
  -(∑ j : Fin q, MvPolynomial.X (.inverse i j) *
    ∑ color : Fin degree → Fin q,
      MvPolynomial.X (.tensor (ofLex seed).1 degree color j) * ∏ t, v t (color t))

/-- The polynomial compiler is the existing finite nonlinear implicit
functional with its actual universal tensor/inverse weight. -/
theorem owningPolynomialStep_functional (S : PositiveImplicitSeeds 1)
    (a : Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q)
    (g : Retest.FlagExponent 1) :
    owningPolynomialStep S (implicitSeedGeometry S) a g =
      Retest.implicitCoefficientFunctional S.prefixLeftFinite S.positive
        owningPolynomialWeight a g := by
  classical
  have hf : (finite_positiveImplicitFiber (implicitSeedGeometry S) g).toFinset =
      (Retest.finite_implicitCoefficientFiber S.prefixLeftFinite S.positive g).toFinset := by
    ext p
    simp only [Set.Finite.mem_toFinset, positiveImplicitFiber_eq]
  funext i
  simp only [owningPolynomialStep, Retest.implicitCoefficientFunctional,
    Finset.sum_apply, owningPolynomialWeight, hf]

/-- Polynomial replay and the proved support-dependent replay use exactly
the same updates and initial zero coefficient function. -/
theorem owningPolynomialReplay_eq (S : PositiveImplicitSeeds 1) (d : ℕ) :
    owningPolynomialReplay (q := q) S d =
      Retest.implicitReplay S.prefixLeftFinite S.positive owningPolynomialWeight 0 d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      funext g
      simpa only [owningPolynomialReplay, Retest.implicitReplay, ih] using
        owningPolynomialStep_functional S
          (Retest.implicitReplay S.prefixLeftFinite S.positive owningPolynomialWeight 0 d) g

variable {S S' : PositiveImplicitSeeds 1} {bound : Retest.FlagExponent 1}

end Hilbert16.Blueprint
