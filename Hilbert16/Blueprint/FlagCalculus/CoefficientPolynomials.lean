import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
/-!
# Finite polynomial formulas for implicit outer coefficients

The variables name actual ambient Taylor tensors and entries of the actual
inverse Jacobian. Finite replay compiles each correction coefficient into
a polynomial before the independent outer state is restricted to a root.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The actual old factors used by a finite coefficient calculation. -/
inductive OwningTaylorAtom (q : ℕ) where
  | inverse (row column : Fin q)
  | tensor (seed : ℝ) (degree : ℕ) (color : Fin degree → Fin q) (row : Fin q)

abbrev OwningCoefficientPolynomial (q : ℕ) := MvPolynomial (OwningTaylorAtom q) ℂ

variable {q : ℕ}

/-- One symbolic inverse-normalized nonlinear coefficient calculation.
Every sum and product is finite and uses its complete ordered fiber.
Source: 04-calculus.tex:1020–1048. -/
def owningPolynomialStep (S : PositiveImplicitSeeds 1) (G : ImplicitSeedGeometry S)
    (a : Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q)
    (g : Retest.FlagExponent 1) (i : Fin q) : OwningCoefficientPolynomial q := by
  classical
  exact ∑ v ∈ (finite_positiveImplicitFiber G g).toFinset,
    -(∑ j : Fin q, MvPolynomial.X (.inverse i j) *
      ∑ color : Fin v.2.length → Fin q,
        MvPolynomial.X (.tensor (ofLex v.1).1 v.2.length color j) *
          ∏ t, a (v.2.get t) (color t))

/-- The finite symbolic replay starts from zero, just as the constructed
actual correction. Its depth depends only on the positive seed support. -/
def owningPolynomialReplay (S : PositiveImplicitSeeds 1) :
    ℕ → Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q
  | 0 => 0
  | d + 1 => owningPolynomialStep S (implicitSeedGeometry S) (owningPolynomialReplay S d)

/-- A coefficient has one actual finite polynomial formula. -/
def owningCoefficientPolynomial (S : PositiveImplicitSeeds 1)
    (g : Retest.FlagExponent 1) (i : Fin q) : OwningCoefficientPolynomial q :=
  owningPolynomialReplay S (Retest.implicitReplayDepth S.prefixLeftFinite S.positive g) g i

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {C : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C}

/-- Each polynomial variable is an original tensor coordinate or actual
inverse matrix entry, at the independent old unknown input. -/
def AmbientOuterTaylorSystem.atomValue (A : AmbientOuterTaylorSystem J) :
    OwningTaylorAtom q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ
  | .inverse i j => fun z => (A.equation.jacobian.symm (Pi.single j 1)) i z
  | .tensor a h color i => fun z => if a = 0 ∧ h = 0 then 0 else
      (1 / (h.factorial : ℂ)) * unknownWirtingerJet (List.ofFn color)
        (fun u => C.coefficient a (z.1, u) i) z.2

/-- Finite basis expansion of the inverse is an identity of the actual
ambient functions, before evaluating the independent unknown. -/
theorem AmbientOuterTaylorSystem.inverse_apply (A : AmbientOuterTaylorSystem J)
    (v : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (z : ComplexSpace (n + k) × ComplexSpace q) (i : Fin q) :
    (A.equation.jacobian.symm v) i z =
      ∑ j, A.atomValue (.inverse i j) z * v j z := by
  classical
  have hv : v = ∑ j, v j • Pi.single j (1 : (ComplexSpace (n + k) × ComplexSpace q) → ℂ) := by
    funext j
    simp [Pi.single_apply]
  calc
    _ = (A.equation.jacobian.symm (∑ j, v j • Pi.single j 1)) i z :=
      congrArg (fun w => (A.equation.jacobian.symm w) i z) hv
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomValue]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- The actual multilinear tensor has the same finite coordinate
contraction as the symbolic formula, including its zero ordinary constant. -/
theorem AmbientOuterTaylorSystem.tensor_apply (A : AmbientOuterTaylorSystem J)
    (g : Retest.FlagExponent 1) (h : ℕ)
    (v : Fin h → Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (i : Fin q) (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube) :
    A.equation.coefficient g h v i z =
      ∑ color : Fin h → Fin q,
        A.atomValue (.tensor (ofLex g).1 h color i) z * ∏ t, v t (color t) z := by
  classical
  have ha := A.actual_tensors (ofLex g).1 h v i z.1 z.2 hz
  rw [owningExponent_head] at ha
  rw [ha]
  by_cases hzero : (ofLex g).1 = 0 ∧ h = 0
  · simp [atomValue, hzero.1, hzero.2]
  · simp only [hzero, ite_false, atomValue]

/-- Evaluating one symbolic calculation gives exactly the original
inverse-normalized finite tensor recurrence at this genuine room point. -/
theorem AmbientOuterTaylorSystem.polynomial_step (A : AmbientOuterTaylorSystem J)
    (G : ImplicitSeedGeometry (finiteOwningSeeds C.terms C.positive))
    (a : Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q)
    (v : Retest.FlagExponent 1 → Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube)
    (ha : ∀ g i, MvPolynomial.eval (fun atom => A.atomValue atom z) (a g i) = v g i z)
    (g : Retest.FlagExponent 1) (i : Fin q) :
    MvPolynomial.eval (fun atom => A.atomValue atom z)
      (owningPolynomialStep _ G a g i) = implicitCoefficientStep A.equation G v g i z := by
  classical
  simp only [owningPolynomialStep, implicitCoefficientStep, map_sum, map_neg,
    map_mul, map_prod, MvPolynomial.eval_X, Finset.sum_apply, Pi.neg_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [A.inverse_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [A.tensor_apply p.1 p.2.length _ j z hz]
  simp only [ha]

/-- Complete finite symbolic replay equals actual replay, coefficient by
coefficient, using only pointwise identities on the original room. -/
theorem AmbientOuterTaylorSystem.polynomial_replay (A : AmbientOuterTaylorSystem J)
    (d : ℕ) (g : Retest.FlagExponent 1) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube) :
    MvPolynomial.eval (fun atom => A.atomValue atom z)
      (owningPolynomialReplay (finiteOwningSeeds C.terms C.positive) d g i) =
        implicitCoefficientReplay A.equation (implicitSeedGeometry _) 0 d g i z := by
  induction d generalizing g i with
  | zero => simp only [owningPolynomialReplay, implicitCoefficientReplay, Pi.zero_apply, map_zero]
  | succ d ih =>
      exact A.polynomial_step _ _ _ z hz (fun g i => ih g i) g i

/-- The actual ambient coefficient is this finite polynomial in old
tensors and inverse entries. It is constructed before substituting the
outer root and has no freely assigned coefficient function.
Source: 04-calculus.tex:1033–1048,1080–1087. -/
theorem AmbientOuterTaylorSystem.coefficient_polynomial (A : AmbientOuterTaylorSystem J)
    (a : ℝ) (i : Fin q) (z : ComplexSpace (n + k) × ComplexSpace q)
    (hz : z ∈ C.outer.tube) :
    A.coefficient a z i = MvPolynomial.eval (fun atom => A.atomValue atom z)
      (owningCoefficientPolynomial (finiteOwningSeeds C.terms C.positive) (owningExponent a) i) := by
  let g := owningExponent a
  let d := Retest.implicitReplayDepth (finiteOwningSeeds C.terms C.positive).prefixLeftFinite
    (finiteOwningSeeds C.terms C.positive).positive g
  have hr := congrArg (fun v : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ => v i z)
    ((positiveImplicitSolution A.equation).replay 0 g d le_rfl)
  exact hr.symm.trans (A.polynomial_replay d g i z hz).symm

#print axioms owningPolynomialStep
#print axioms owningPolynomialReplay
#print axioms owningCoefficientPolynomial
#print axioms AmbientOuterTaylorSystem.atomValue
#print axioms AmbientOuterTaylorSystem.inverse_apply
#print axioms AmbientOuterTaylorSystem.tensor_apply
#print axioms AmbientOuterTaylorSystem.polynomial_step
#print axioms AmbientOuterTaylorSystem.polynomial_replay
#print axioms AmbientOuterTaylorSystem.coefficient_polynomial

end Hilbert16.Blueprint
