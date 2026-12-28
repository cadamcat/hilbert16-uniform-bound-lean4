import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Actual complex Taylor tensors of outer coefficient functions

The derivatives hold the source fixed and differentiate the independent
unknown coordinates before evaluating at the outer root. Their finite
coordinate contractions are multilinear over the ring of source functions.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Complex differentiation of a smooth scalar function, with its
anti-Cauchy–Riemann part kept separate for the remainder calculation.
Source: 04-calculus.tex:1012–1029. -/
def unknownWirtingerJet {q : ℕ} : List (Fin q) →
    (ComplexSpace q → ℂ) → ComplexSpace q → ℂ
  | [], f => f
  | i :: word, f => fun x => (1 / 2 : ℂ) *
      (fderiv ℝ (unknownWirtingerJet word f) x (Pi.single i 1) -
        Complex.I * fderiv ℝ (unknownWirtingerJet word f) x (Pi.single i Complex.I))

/-- One actual coordinate Taylor coefficient, including its factorial.
The unknown derivative is evaluated at the outer root.
Source: 04-calculus.tex:1012–1031. -/
def outerTaylorCoordinate {p q : ℕ}
    (f : (ComplexSpace p × ComplexSpace q) → ComplexSpace q)
    (outer : ComplexSpace p → ComplexSpace q) (h : ℕ) (color : Fin h → Fin q)
    (i : Fin q) : ComplexSpace p → ℂ := fun y =>
  (1 / (h.factorial : ℂ)) * unknownWirtingerJet (List.ofFn color)
    (fun x => f (y, x) i) (outer y)

/-- The actual Taylor tensor over the ring of source functions. It is a
finite coordinate sum, so its construction needs no numerical series.
Source: 04-calculus.tex:1020–1048. -/
def outerTaylorTensor {p q : ℕ}
    (f : (ComplexSpace p × ComplexSpace q) → ComplexSpace q)
    (outer : ComplexSpace p → ComplexSpace q) (h : ℕ) :
    MultilinearMap (ComplexSpace p → ℂ)
      (fun _ : Fin h => Fin q → ComplexSpace p → ℂ) (Fin q → ComplexSpace p → ℂ) :=
  MultilinearMap.pi (fun i => ∑ color : Fin h → Fin q,
    (MultilinearMap.mkPiRing (ComplexSpace p → ℂ) (Fin h)
      (outerTaylorCoordinate f outer h color i)).compLinearMap
        (fun j => (LinearMap.proj (color j) :
          (Fin q → ComplexSpace p → ℂ) →ₗ[ComplexSpace p → ℂ] (ComplexSpace p → ℂ))))

/-- Evaluating the tensor is the finite Taylor coordinate contraction,
with all correction vectors evaluated at the same source input. -/
theorem outerTaylorTensor_apply {p q : ℕ}
    (f : (ComplexSpace p × ComplexSpace q) → ComplexSpace q)
    (outer : ComplexSpace p → ComplexSpace q) (h : ℕ)
    (v : Fin h → Fin q → ComplexSpace p → ℂ) (i : Fin q) (y : ComplexSpace p) :
    outerTaylorTensor f outer h v i y =
      ∑ color : Fin h → Fin q, outerTaylorCoordinate f outer h color i y *
        ∏ j, v j (color j) y := by
  classical
  simp only [outerTaylorTensor, MultilinearMap.pi_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
    LinearMap.proj_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  apply Finset.sum_congr rfl
  intro color _
  ac_rfl

/-- Degree zero is the original outer equation value. -/
theorem outerTaylorTensor_zero {p q : ℕ}
    (f : (ComplexSpace p × ComplexSpace q) → ComplexSpace q)
    (outer : ComplexSpace p → ComplexSpace q)
    (v : Fin 0 → Fin q → ComplexSpace p → ℂ) (i : Fin q) (y : ComplexSpace p) :
    outerTaylorTensor f outer 0 v i y = f (y, outer y) i := by
  rw [outerTaylorTensor_apply]
  simp [outerTaylorCoordinate, unknownWirtingerJet]

/-- A finite positive owning support supplies the existing implicit
factory with its exact exponent labels. No infinite prefix is truncated.
Source: 04-calculus.tex:1033–1048. -/
def finiteOwningSeeds (terms : Finset ℝ) (positive : ∀ a ∈ terms, 0 < a) :
    PositiveImplicitSeeds 1 where
  support := owningExponent '' (terms : Set ℝ)
  prefixLeftFinite := Retest.PrefixLeftFinite.of_finite (terms.finite_toSet.image owningExponent)
  positive := by
    rintro _ ⟨a, ha, rfl⟩
    change (0 : ℝ ×ₗ PUnit) < toLex (a, PUnit.unit)
    exact Prod.Lex.left _ _ (positive a ha)

/-- Every one-scale exponent retains its actual real label. -/
theorem owningExponent_head (g : Retest.FlagExponent 1) :
    owningExponent (ofLex g).1 = g := by
  have h : ((ofLex g).1, PUnit.unit) = ofLex g := by
    ext
    rfl
  exact congrArg toLex h

#print axioms unknownWirtingerJet
#print axioms outerTaylorCoordinate
#print axioms outerTaylorTensor
#print axioms outerTaylorTensor_apply
#print axioms outerTaylorTensor_zero
#print axioms finiteOwningSeeds
#print axioms owningExponent_head

end Hilbert16.Blueprint
