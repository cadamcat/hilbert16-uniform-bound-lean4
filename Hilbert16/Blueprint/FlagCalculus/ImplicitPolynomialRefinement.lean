import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitSupportRefinement
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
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

/-- Every sufficiently deep symbolic replay is the same coefficient
polynomial. In particular its formula is independent of a chosen larger
replay depth. -/
theorem owningCoefficientPolynomial_replay (S : PositiveImplicitSeeds 1)
    (g : Retest.FlagExponent 1) (d : ℕ)
    (hd : Retest.implicitReplayDepth S.prefixLeftFinite S.positive g ≤ d) (i : Fin q) :
    owningPolynomialReplay S d g i = owningCoefficientPolynomial S g i := by
  unfold owningCoefficientPolynomial
  rw [owningPolynomialReplay_eq, owningPolynomialReplay_eq]
  have h := Retest.implicitReplay_eq_correction S.prefixLeftFinite S.positive
    (owningPolynomialWeight (q := q)) 0 g d hd
  have h' := Retest.implicitReplay_eq_correction S.prefixLeftFinite S.positive
    (owningPolynomialWeight (q := q)) 0 g
      (Retest.implicitReplayDepth S.prefixLeftFinite S.positive g) le_rfl
  exact congrFun (h.trans h'.symm) i

variable {S S' : PositiveImplicitSeeds 1} {bound : Retest.FlagExponent 1}

/-- At every finite replay depth the retained coefficient polynomials
agree. Each recursive call uses a strictly smaller exponent, so no seed
outside the retained range is read. -/
theorem owningPolynomialReplay_congr_below
    (seeds : ∀ a ≤ bound, a ∈ S.support ↔ a ∈ S'.support) (d : ℕ) :
    ∀ g, g ≤ bound → ∀ i : Fin q,
      owningPolynomialReplay S d g i = owningPolynomialReplay S' d g i := by
  classical
  induction d with
  | zero => intro g hg i; rfl
  | succ d ih =>
      intro g hg i
      have hf : (finite_positiveImplicitFiber (implicitSeedGeometry S) g).toFinset =
          (finite_positiveImplicitFiber (implicitSeedGeometry S') g).toFinset := by
        ext p
        simp only [Set.Finite.mem_toFinset, positiveImplicitFiber_congr_below seeds hg]
      simp only [owningPolynomialReplay, owningPolynomialStep]
      rw [hf]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : p ∈ positiveImplicitFiber S' g := by simpa only [Set.Finite.mem_toFinset] using hp
      apply congrArg (fun f : OwningCoefficientPolynomial q => -f)
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun f : OwningCoefficientPolynomial q =>
        (MvPolynomial.X (OwningTaylorAtom.inverse i j) : OwningCoefficientPolynomial q) * f)
      apply Finset.sum_congr rfl
      intro color _
      apply congrArg (fun f : OwningCoefficientPolynomial q =>
        (MvPolynomial.X (OwningTaylorAtom.tensor (ofLex p.1).1 p.2.length color j) :
          OwningCoefficientPolynomial q) * f)
      apply Finset.prod_congr rfl
      intro t _
      exact ih _ ((Retest.implicitCoefficientFiber_letter_lt S'.positive hp'
        (List.get_mem p.2 t)).le.trans hg) (color t)

/-- Different positive seed truncations produce the same complete finite
formula for each retained coefficient, even though their automatic replay
depths may differ. Source: 04-calculus.tex:1038–1048,1089–1105. -/
theorem owningCoefficientPolynomial_congr_below
    (seeds : ∀ a ≤ bound, a ∈ S.support ↔ a ∈ S'.support)
    (g : Retest.FlagExponent 1) (hg : g ≤ bound) (i : Fin q) :
    owningCoefficientPolynomial S g i = owningCoefficientPolynomial S' g i := by
  let d := max (Retest.implicitReplayDepth S.prefixLeftFinite S.positive g)
    (Retest.implicitReplayDepth S'.prefixLeftFinite S'.positive g)
  calc
    _ = owningPolynomialReplay S d g i :=
      (owningCoefficientPolynomial_replay S g d (le_max_left _ _) i).symm
    _ = owningPolynomialReplay S' d g i := owningPolynomialReplay_congr_below seeds d g hg i
    _ = _ := owningCoefficientPolynomial_replay S' g d (le_max_right _ _) i

#print axioms owningPolynomialWeight
#print axioms owningPolynomialStep_functional
#print axioms owningPolynomialReplay_eq
#print axioms owningCoefficientPolynomial_replay
#print axioms owningPolynomialReplay_congr_below
#print axioms owningCoefficientPolynomial_congr_below

end Hilbert16.Blueprint
