import Mathlib.LinearAlgebra.Multilinear.Basic
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Finite coefficient data for a regular implicit correction

The nonlinear fiber contains a positive seed or at least two correction
factors. Its coefficients are the actual multilinear Taylor tensors after
applying the inverse ordinary Jacobian. No numerical series convergence is
part of this coefficient interface.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

universe u

structure PositiveImplicitSeeds (m : ℕ) where
  support : Set (Retest.FlagExponent m)
  prefixLeftFinite : Retest.PrefixLeftFinite support
  positive : ∀ a ∈ support, 0 < a

def implicitPositiveClosure {m : ℕ} (S : PositiveImplicitSeeds m) : Set (Retest.FlagExponent m) :=
  {a | a ∈ AddSubmonoid.closure S.support ∧ a ≠ 0}

/-- The positive seed semigroup has the same successive-prefix support
condition as the seeds. This is the support input to finite recursion.
Source: 04-calculus.tex:1038–1048. -/
structure ImplicitSeedGeometry {m : ℕ} (S : PositiveImplicitSeeds m) : Prop where
  prefixLeftFinite : Retest.PrefixLeftFinite (implicitPositiveClosure S)
  positive : ∀ a ∈ implicitPositiveClosure S, 0 < a

def positiveImplicitFiber {m : ℕ} (S : PositiveImplicitSeeds m) (g : Retest.FlagExponent m) :
    Set (Retest.FlagExponent m × List (Retest.FlagExponent m)) :=
  {p | p ∈ Retest.taylorCoefficientFiber (insert 0 S.support) (implicitPositiveClosure S) g ∧
    (p.1 ≠ 0 ∨ 2 ≤ p.2.length)}

/-- The actual nonlinear implicit coefficient sum is finite even when
the seed set and allowed multilinear degrees are infinite. -/
theorem finite_positiveImplicitFiber {m : ℕ} {S : PositiveImplicitSeeds m}
    (H : ImplicitSeedGeometry S) (g : Retest.FlagExponent m) :
    (positiveImplicitFiber S g).Finite := by
  have hseed : Retest.PrefixLeftFinite (insert 0 S.support) := by
    simpa only [Set.singleton_union] using
      (Retest.PrefixLeftFinite.of_finite (Set.finite_singleton (0 : Retest.FlagExponent m))).union S.prefixLeftFinite
  exact (Retest.finite_taylorCoefficientFiber hseed H.prefixLeftFinite H.positive g).subset (fun _ hp => hp.1)

/-- Actual Taylor tensors, including the exact zero-root identity and
the exact ordinary linear term. Coefficients may themselves be tail
coefficient expressions, analytic germs or functions on an old graph.
Source: 04-calculus.tex:1012–1048. -/
structure PositiveImplicitEquation {m : ℕ} (S : PositiveImplicitSeeds m)
    (R : Type u) [CommRing R] (q : ℕ) where
  jacobian : (Fin q → R) ≃ₗ[R] (Fin q → R)
  coefficient : Retest.FlagExponent m → (h : ℕ) →
    MultilinearMap R (fun _ : Fin h => Fin q → R) (Fin q → R)
  seed_support : ∀ a, a ∉ insert 0 S.support → ∀ h, coefficient a h = 0
  ordinary_zero : ∀ v : Fin 0 → Fin q → R, coefficient 0 0 v = 0
  ordinary_linear : ∀ v : Fin 1 → Fin q → R, coefficient 0 1 v = jacobian (v 0)

def implicitCoefficientStep {m q : ℕ} {S : PositiveImplicitSeeds m} {R : Type u} [CommRing R]
    (E : PositiveImplicitEquation S R q) (H : ImplicitSeedGeometry S)
    (a : Retest.FlagExponent m → Fin q → R) (g : Retest.FlagExponent m) : Fin q → R :=
  ∑ p ∈ (finite_positiveImplicitFiber H g).toFinset,
    -E.jacobian.symm (E.coefficient p.1 p.2.length (fun j => a (p.2.get j)))

def implicitCoefficientReplay {m q : ℕ} {S : PositiveImplicitSeeds m} {R : Type u} [CommRing R]
    (E : PositiveImplicitEquation S R q) (H : ImplicitSeedGeometry S)
    (initial : Retest.FlagExponent m → Fin q → R) : ℕ → Retest.FlagExponent m → Fin q → R
  | 0 => initial
  | d + 1 => implicitCoefficientStep E H (implicitCoefficientReplay E H initial d)

/-- The finite recursive construction, its actual positive array and its
support-dependent replay bound. The depth precedes the coefficient values
in a construction of this interface; finite requests use its finite maximum.
Source: 04-calculus.tex:1033–1048. -/
structure PositiveImplicitSolution {m q : ℕ} {S : PositiveImplicitSeeds m}
    {R : Type u} [CommRing R] (E : PositiveImplicitEquation S R q)
    (H : ImplicitSeedGeometry S) (depth : Retest.FlagExponent m → ℕ) where
  correction : Retest.CoefficientArray m (Fin q → R)
  supported : Function.support correction.coeff ⊆ implicitPositiveClosure S
  recursion : ∀ g, correction.coeff g = implicitCoefficientStep E H correction.coeff g
  unique : ∀ a : Retest.CoefficientArray m (Fin q → R),
    (∀ g, a.coeff g = implicitCoefficientStep E H a.coeff g) → a = correction
  replay : ∀ initial g d, depth g ≤ d →
    implicitCoefficientReplay E H initial d g = correction.coeff g

/-- A support construction chooses its geometry and replay depth before
all coefficient rings, dimensions and actual Taylor tensors. -/
structure PositiveImplicitRecursionFactory {m : ℕ} (S : PositiveImplicitSeeds m) where
  geometry : ImplicitSeedGeometry S
  depth : Retest.FlagExponent m → ℕ
  construct : ∀ (R : Type u) [CommRing R] (q : ℕ) (E : PositiveImplicitEquation S R q),
    Nonempty (PositiveImplicitSolution E geometry depth)

/-- Every constructed nonzero coefficient has strictly positive exponent. -/
theorem PositiveImplicitSolution.positive {m q : ℕ} {S : PositiveImplicitSeeds m}
    {R : Type u} [CommRing R] {E : PositiveImplicitEquation S R q}
    {H : ImplicitSeedGeometry S} {depth : Retest.FlagExponent m → ℕ}
    (A : PositiveImplicitSolution E H depth) :
    ∀ g ∈ Function.support A.correction.coeff, 0 < g :=
  fun g hg => H.positive g (A.supported hg)

/-- The implicit correction has no ordinary constant coefficient. -/
theorem PositiveImplicitSolution.zero_coefficient {m q : ℕ} {S : PositiveImplicitSeeds m}
    {R : Type u} [CommRing R] {E : PositiveImplicitEquation S R q}
    {H : ImplicitSeedGeometry S} {depth : Retest.FlagExponent m → ℕ}
    (A : PositiveImplicitSolution E H depth) : A.correction.coeff 0 = 0 := by
  by_contra h
  exact lt_irrefl (0 : Retest.FlagExponent m) (A.positive 0 h)

/-- One finite replay depth controls every coefficient of a finite request;
it makes no claim about an infinite lexicographic initial segment. -/
theorem PositiveImplicitSolution.replay_finite {m q : ℕ} {S : PositiveImplicitSeeds m}
    {R : Type u} [CommRing R] {E : PositiveImplicitEquation S R q}
    {H : ImplicitSeedGeometry S} {depth : Retest.FlagExponent m → ℕ}
    (A : PositiveImplicitSolution E H depth) (request : Finset (Retest.FlagExponent m))
    (initial : Retest.FlagExponent m → Fin q → R) (d : ℕ) (hd : request.sup depth ≤ d) :
    Set.EqOn (implicitCoefficientReplay E H initial d) A.correction.coeff request := by
  intro g hg
  exact A.replay initial g d ((Finset.le_sup hg).trans hd)

/-- Applying the actual Jacobian to the normalized recursion gives the
finite Taylor equation's exact coefficient cancellation.
Source: 04-calculus.tex:1020–1048. -/
theorem PositiveImplicitSolution.coefficient_cancellation {m q : ℕ} {S : PositiveImplicitSeeds m}
    {R : Type u} [CommRing R] {E : PositiveImplicitEquation S R q}
    {H : ImplicitSeedGeometry S} {depth : Retest.FlagExponent m → ℕ}
    (A : PositiveImplicitSolution E H depth) (g : Retest.FlagExponent m) :
    E.jacobian (A.correction.coeff g) +
      ∑ p ∈ (finite_positiveImplicitFiber H g).toFinset,
        E.coefficient p.1 p.2.length (fun j => A.correction.coeff (p.2.get j)) = 0 := by
  classical
  rw [A.recursion g]
  simp only [implicitCoefficientStep, map_sum, map_neg, LinearEquiv.apply_symm_apply,
    Finset.sum_neg_distrib, neg_add_cancel]

/-- The finite recursion identifies the whole coefficient array regardless
of which sufficiently deep replay was used to construct it. -/
theorem PositiveImplicitSolution.same_correction {m q : ℕ} {S : PositiveImplicitSeeds m}
    {R : Type u} [CommRing R] {E : PositiveImplicitEquation S R q}
    {H : ImplicitSeedGeometry S} {depth depth' : Retest.FlagExponent m → ℕ}
    (A : PositiveImplicitSolution E H depth) (B : PositiveImplicitSolution E H depth') :
    A.correction = B.correction := by
  exact B.unique A.correction A.recursion

#print axioms finite_positiveImplicitFiber
#print axioms PositiveImplicitSolution.positive
#print axioms PositiveImplicitSolution.zero_coefficient
#print axioms PositiveImplicitSolution.replay_finite
#print axioms PositiveImplicitSolution.coefficient_cancellation
#print axioms PositiveImplicitSolution.same_correction

end Hilbert16.Blueprint
