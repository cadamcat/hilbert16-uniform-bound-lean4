import Mathlib.LinearAlgebra.Multilinear.Basic
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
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

end Hilbert16.Blueprint
