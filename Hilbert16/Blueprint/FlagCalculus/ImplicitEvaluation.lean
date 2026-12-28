import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningFormalCorrection
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
/-!
# Evaluation of finite implicit coefficients

Applying a ring map to the actual Jacobian inverse and multilinear Taylor
tensors commutes with the finite coefficient recursion. In particular,
coefficients constructed with an independent outer unknown can be evaluated
on its root only after the construction.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

universe u v w

variable {m q : ℕ} {S : PositiveImplicitSeeds m}
  {R : Type u} {R' : Type v} [CommRing R] [CommRing R']

/-- Apply the actual coefficient-ring map to each unknown coordinate. -/
def implicitVectorMap (ρ : R →+* R') : (Fin q → R) →+ (Fin q → R') where
  toFun a i := ρ (a i)
  map_zero' := by ext i; exact map_zero ρ
  map_add' a b := by ext i; exact map_add ρ (a i) (b i)

/-- Concrete compatibility of the inverse Jacobian and every actual
multilinear tensor under a coefficient-ring map. No relation between
already solved corrections is assumed.
Source: 04-calculus.tex:1033–1048,1080–1105. -/
structure ImplicitEquationMap (ρ : R →+* R')
    (E : PositiveImplicitEquation S R q) (E' : PositiveImplicitEquation S R' q) : Prop where
  inverse : ∀ a, implicitVectorMap ρ (E.jacobian.symm a) =
    E'.jacobian.symm (implicitVectorMap ρ a)
  tensor : ∀ seed h a, implicitVectorMap ρ (E.coefficient seed h a) =
    E'.coefficient seed h (fun j => implicitVectorMap ρ (a j))

/-- One finite nonlinear coefficient calculation commutes with the actual
ring map, including every ordered correction word and its inverse factor. -/
theorem implicitCoefficientStep_map {ρ : R →+* R'}
    {E : PositiveImplicitEquation S R q} {E' : PositiveImplicitEquation S R' q}
    (H : ImplicitEquationMap ρ E E') (G : ImplicitSeedGeometry S)
    (a : Retest.FlagExponent m → Fin q → R) (g : Retest.FlagExponent m) :
    implicitVectorMap ρ (implicitCoefficientStep E G a g) =
      implicitCoefficientStep E' G (fun h => implicitVectorMap ρ (a h)) g := by
  classical
  simp only [implicitCoefficientStep, map_sum, map_neg, H.inverse, H.tensor]

/-- Finite replay commutes with the same ring map from any initial data.
The support-dependent replay depth is unchanged. -/
theorem implicitCoefficientReplay_map {ρ : R →+* R'}
    {E : PositiveImplicitEquation S R q} {E' : PositiveImplicitEquation S R' q}
    (H : ImplicitEquationMap ρ E E') (G : ImplicitSeedGeometry S)
    (a : Retest.FlagExponent m → Fin q → R) (d : ℕ) (g : Retest.FlagExponent m) :
    implicitVectorMap ρ (implicitCoefficientReplay E G a d g) =
      implicitCoefficientReplay E' G (fun h => implicitVectorMap ρ (a h)) d g := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
      simp only [implicitCoefficientReplay, implicitCoefficientStep_map H,
        show (fun h => implicitVectorMap ρ (implicitCoefficientReplay E G a d h)) =
          implicitCoefficientReplay E' G (fun h => implicitVectorMap ρ (a h)) d from funext ih]

/-- The constructed target correction is the coefficientwise image of
the independently constructed source correction. Finite replay proves
this for each exponent without an injectivity or surjectivity hypothesis. -/
theorem positiveImplicitSolution_map {ρ : R →+* R'}
    {E : PositiveImplicitEquation S R q} {E' : PositiveImplicitEquation S R' q}
    (H : ImplicitEquationMap ρ E E') (g : Retest.FlagExponent m) :
    implicitVectorMap ρ ((positiveImplicitSolution E).correction.coeff g) =
      (positiveImplicitSolution E').correction.coeff g := by
  let d := Retest.implicitReplayDepth S.prefixLeftFinite S.positive g
  have h := implicitCoefficientReplay_map H (implicitSeedGeometry S) 0 d g
  rw [(positiveImplicitSolution E).replay 0 g d le_rfl] at h
  have hz : (fun h : Retest.FlagExponent m =>
      implicitVectorMap ρ ((0 : Retest.FlagExponent m → Fin q → R) h)) =
      (0 : Retest.FlagExponent m → Fin q → R') := by
    funext h
    exact map_zero (implicitVectorMap ρ)
  rw [hz, (positiveImplicitSolution E').replay 0 g d le_rfl] at h
  exact h

/-- Every supplied source and target solution has the same transport
identity, independent of its recorded replay bound or construction. -/
theorem PositiveImplicitSolution.map_coeff {ρ : R →+* R'}
    {E : PositiveImplicitEquation S R q} {E' : PositiveImplicitEquation S R' q}
    {G G' : ImplicitSeedGeometry S} {depth depth' : Retest.FlagExponent m → ℕ}
    (A : PositiveImplicitSolution E G depth) (A' : PositiveImplicitSolution E' G' depth')
    (H : ImplicitEquationMap ρ E E') (g : Retest.FlagExponent m) :
    implicitVectorMap ρ (A.correction.coeff g) = A'.correction.coeff g := by
  rw [A.eq_constructedCorrection, A'.eq_constructedCorrection]
  exact positiveImplicitSolution_map H g

/-- Comparing two actual tensor systems through two coefficient maps only
requires agreement of their input images. This permits point evaluations
on a genuine room without identifying arbitrary extensions outside it.
Source: 04-calculus.tex:1033–1048,1080–1105. -/
structure ImplicitEquationComparison {K : Type w} [CommRing K]
    (ρ : R →+* K) (σ : R' →+* K)
    (E : PositiveImplicitEquation S R q) (E' : PositiveImplicitEquation S R' q) : Prop where
  inverse : ∀ a a', implicitVectorMap ρ a = implicitVectorMap σ a' →
    implicitVectorMap ρ (E.jacobian.symm a) = implicitVectorMap σ (E'.jacobian.symm a')
  tensor : ∀ seed h a a', (∀ j, implicitVectorMap ρ (a j) = implicitVectorMap σ (a' j)) →
    implicitVectorMap ρ (E.coefficient seed h a) =
      implicitVectorMap σ (E'.coefficient seed h a')

/-- Two finite replays agree under their actual coefficient maps from
any compatible initial data. No extension off the comparison room is used. -/
theorem implicitCoefficientReplay_compare {K : Type w} [CommRing K]
    {ρ : R →+* K} {σ : R' →+* K}
    {E : PositiveImplicitEquation S R q} {E' : PositiveImplicitEquation S R' q}
    (H : ImplicitEquationComparison ρ σ E E') (G : ImplicitSeedGeometry S)
    (a : Retest.FlagExponent m → Fin q → R)
    (a' : Retest.FlagExponent m → Fin q → R')
    (ha : ∀ g, implicitVectorMap ρ (a g) = implicitVectorMap σ (a' g))
    (d : ℕ) (g : Retest.FlagExponent m) :
    implicitVectorMap ρ (implicitCoefficientReplay E G a d g) =
      implicitVectorMap σ (implicitCoefficientReplay E' G a' d g) := by
  classical
  induction d generalizing g with
  | zero => exact ha g
  | succ d ih =>
      simp only [implicitCoefficientReplay, implicitCoefficientStep, map_sum, map_neg]
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      apply H.inverse
      apply H.tensor
      intro j
      exact ih (p.2.get j)

/-- Local comparison of the actual inverse and tensors identifies the
constructed correction coefficients by their common finite replay depth. -/
theorem positiveImplicitSolution_compare {K : Type w} [CommRing K]
    {ρ : R →+* K} {σ : R' →+* K}
    {E : PositiveImplicitEquation S R q} {E' : PositiveImplicitEquation S R' q}
    (H : ImplicitEquationComparison ρ σ E E') (g : Retest.FlagExponent m) :
    implicitVectorMap ρ ((positiveImplicitSolution E).correction.coeff g) =
      implicitVectorMap σ ((positiveImplicitSolution E').correction.coeff g) := by
  let d := Retest.implicitReplayDepth S.prefixLeftFinite S.positive g
  have h := implicitCoefficientReplay_compare H (implicitSeedGeometry S) 0 0
    (fun _ => (map_zero (implicitVectorMap ρ)).trans (map_zero (implicitVectorMap σ)).symm) d g
  rw [(positiveImplicitSolution E).replay 0 g d le_rfl,
    (positiveImplicitSolution E').replay 0 g d le_rfl] at h
  exact h

/-- Actual substitution of independent source parameters is a ring map. -/
def implicitFunctionPullback {X Y : Type} (φ : Y → X) : (X → ℂ) →+* (Y → ℂ) where
  toFun f := f ∘ φ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Point evaluation uses only the original coefficient function value. -/
def implicitPointEvaluation {X : Type} (x : X) : (X → ℂ) →+* ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The actual ambient coefficient is constructed while the outer unknown
is still independent, by the same finite implicit recursion. -/
def ambientOwningCoefficient {p : ℕ} {S : PositiveImplicitSeeds 1}
    (E : PositiveImplicitEquation S ((ComplexSpace p × ComplexSpace q) → ℂ) q)
    (a : ℝ) (z : ComplexSpace p × ComplexSpace q) : ComplexSpace q :=
  fun i => (positiveImplicitSolution E).correction.coeff (owningExponent a) i z

/-- Evaluating the independently constructed ambient coefficient at the
outer root equals the coefficient constructed on that root. This does not
define the ambient coefficient to ignore its independent unknown input.
Source: 04-calculus.tex:1033–1048,1080–1095. -/
theorem ambientOwningCoefficient_on_root {p : ℕ} {S : PositiveImplicitSeeds 1}
    (E : PositiveImplicitEquation S ((ComplexSpace p × ComplexSpace q) → ℂ) q)
    (J : PositiveImplicitEquation S (ComplexSpace p → ℂ) q)
    (outer : ComplexSpace p → ComplexSpace q)
    (H : ImplicitEquationMap (implicitFunctionPullback (fun y => (y, outer y))) E J)
    (a : ℝ) (y : ComplexSpace p) :
    ambientOwningCoefficient E a (y, outer y) =
      fun i => (owningFormalCorrection S J).solution.correction.coeff (owningExponent a) i y := by
  have h := positiveImplicitSolution_map H (owningExponent a)
  exact congrArg (fun v : Fin q → ComplexSpace p → ℂ => fun i => v i y) h

/-- The identity on the actual source room needs only the two systems'
pointwise tensor and inverse identities there. Their arbitrary extensions
outside their genuine domains may be different.
Source: 04-calculus.tex:1033–1048,1080–1095. -/
theorem ambientOwningCoefficient_at_root {p : ℕ} {S : PositiveImplicitSeeds 1}
    (E : PositiveImplicitEquation S ((ComplexSpace p × ComplexSpace q) → ℂ) q)
    (J : PositiveImplicitEquation S (ComplexSpace p → ℂ) q)
    (y : ComplexSpace p) (x : ComplexSpace q)
    (H : ImplicitEquationComparison (implicitPointEvaluation (y, x))
      (implicitPointEvaluation y) E J) (a : ℝ) :
    ambientOwningCoefficient E a (y, x) =
      fun i => (owningFormalCorrection S J).solution.correction.coeff (owningExponent a) i y :=
  positiveImplicitSolution_compare H (owningExponent a)

#print axioms implicitVectorMap
#print axioms implicitCoefficientStep_map
#print axioms implicitCoefficientReplay_map
#print axioms positiveImplicitSolution_map
#print axioms PositiveImplicitSolution.map_coeff
#print axioms implicitCoefficientReplay_compare
#print axioms positiveImplicitSolution_compare
#print axioms implicitFunctionPullback
#print axioms implicitPointEvaluation
#print axioms ambientOwningCoefficient
#print axioms ambientOwningCoefficient_on_root
#print axioms ambientOwningCoefficient_at_root

end Hilbert16.Blueprint
