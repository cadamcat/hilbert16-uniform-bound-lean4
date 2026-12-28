import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Construction and uniqueness of implicit coefficient corrections

The finite nonlinear implicit coefficient formula reads only strict
predecessors in the positive seed semigroup. Well-founded recursion
constructs its correction. Extension by zero gives a valid successive-prefix
array, and the full coefficient equation determines this array uniquely.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u

variable {n : ℕ} {R : Type u} {B : Set (FlagExponent n)}

/-- No nonlinear implicit term can produce an exponent outside the
nonzero additive closure of the seeds. -/
theorem implicitCoefficientFiber_eq_empty_of_not_mem
    (hpos : ∀ b ∈ B, 0 < b) {g : FlagExponent n}
    (hg : g ∉ positiveClosureAlphabet B) : implicitCoefficientFiber B g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hg (implicitCoefficientFiber_output_mem hpos hp)

variable [AddCommMonoid R]

/-- The coefficient functional is zero outside its actual positive
output support, independently of the correction values supplied. -/
theorem implicitCoefficientFunctional_eq_zero_of_not_mem
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (a : FlagExponent n → R) {g : FlagExponent n} (hg : g ∉ positiveClosureAlphabet B) :
    implicitCoefficientFunctional hB hpos weight a g = 0 := by
  classical
  unfold implicitCoefficientFunctional
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p ∈ implicitCoefficientFiber B g := by simpa using hp
  exact False.elim (hg (implicitCoefficientFiber_output_mem hpos hp'))

/-- The recursive step evaluates the actual finite coefficient formula.
Only already constructed strict predecessors are supplied to it. -/
def implicitCorrectionStep (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (g : positiveClosureAlphabet B)
    (read : (h : positiveClosureAlphabet B) → h.val < g.val → R) : R := by
  classical
  exact implicitCoefficientFunctional hB hpos weight
    (fun h => if hh : h ∈ positiveClosureAlphabet B ∧ h < g.val then
      read ⟨h, hh.1⟩ hh.2 else 0) g.val

/-- The correction on the positive seed semigroup is constructed by
the proved well-founded exponent order. -/
def implicitCorrectionOn (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R) :
    positiveClosureAlphabet B → R :=
  (implicitExponentWellFounded hB hpos).fix (implicitCorrectionStep hB hpos weight)

/-- All exponents outside the positive seed semigroup have zero
correction coefficient. -/
def implicitCorrectionCoeff (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (g : FlagExponent n) : R := by
  classical
  exact if hg : g ∈ positiveClosureAlphabet B then
    implicitCorrectionOn hB hpos weight ⟨g, hg⟩ else 0

/-- Extension by zero keeps every constructed semigroup coefficient. -/
theorem implicitCorrectionCoeff_of_mem (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    {g : FlagExponent n} (hg : g ∈ positiveClosureAlphabet B) :
    implicitCorrectionCoeff hB hpos weight g = implicitCorrectionOn hB hpos weight ⟨g, hg⟩ := by
  simp [implicitCorrectionCoeff, hg]

/-- The correction is exactly zero away from its seed semigroup. -/
theorem implicitCorrectionCoeff_of_not_mem (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    {g : FlagExponent n} (hg : g ∉ positiveClosureAlphabet B) :
    implicitCorrectionCoeff hB hpos weight g = 0 := by
  simp [implicitCorrectionCoeff, hg]

/-- The well-founded construction solves the finite coefficient
equation on its positive support. Values at other exponents are irrelevant
by the proved strict-predecessor dependency. -/
theorem implicitCorrectionOn_eq (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (g : positiveClosureAlphabet B) :
    implicitCorrectionOn hB hpos weight g =
      implicitCoefficientFunctional hB hpos weight (implicitCorrectionCoeff hB hpos weight) g.val := by
  classical
  rw [implicitCorrectionOn, WellFounded.fix_eq]
  change implicitCoefficientFunctional hB hpos weight
    (fun h => if hh : h ∈ positiveClosureAlphabet B ∧ h < g.val then
      implicitCorrectionOn hB hpos weight ⟨h, hh.1⟩ else 0) g.val = _
  apply implicitCoefficientFunctional_congr_lt hB hpos weight
  intro h hh hlt
  simp [hh, hlt, implicitCorrectionCoeff]

/-- The actual correction support is contained in the positive seed
semigroup, with no representative chosen outside that semigroup. -/
theorem support_implicitCorrectionCoeff_subset (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R) :
    Function.support (implicitCorrectionCoeff hB hpos weight) ⊆ positiveClosureAlphabet B := by
  intro g hg
  by_contra hnot
  exact hg (implicitCorrectionCoeff_of_not_mem hB hpos weight hnot)

/-- The constructed correction is a valid successive-prefix array,
including for vector-valued ordinary coefficient germs. -/
def implicitCorrection (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R) :
    CoefficientArray n R where
  coeff := implicitCorrectionCoeff hB hpos weight
  prefixLeftFinite := (hB.positiveClosureAlphabet hpos).mono
    (support_implicitCorrectionCoeff_subset hB hpos weight)

/-- Every nonzero correction coefficient has strictly positive exponent. -/
theorem implicitCorrection_support_positive (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R) :
    ∀ g ∈ Function.support (implicitCorrection hB hpos weight).coeff, 0 < g := by
  intro g hg
  exact positiveClosureAlphabet_positive hpos g (support_implicitCorrectionCoeff_subset hB hpos weight hg)

/-- The selected correction has zero ordinary constant term. -/
@[simp]
theorem coeff_implicitCorrection_zero (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R) :
    (implicitCorrection hB hpos weight).coeff 0 = 0 := by
  apply implicitCorrectionCoeff_of_not_mem hB hpos weight
  simp [positiveClosureAlphabet]

/-- The constructed array solves the exact finite implicit coefficient
equation at every exponent, including outside the positive seed semigroup. -/
theorem implicitCorrection_coeff_eq (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (g : FlagExponent n) :
    (implicitCorrection hB hpos weight).coeff g =
      implicitCoefficientFunctional hB hpos weight (implicitCorrection hB hpos weight).coeff g := by
  change implicitCorrectionCoeff hB hpos weight g =
    implicitCoefficientFunctional hB hpos weight (implicitCorrectionCoeff hB hpos weight) g
  by_cases hg : g ∈ positiveClosureAlphabet B
  · rw [implicitCorrectionCoeff_of_mem hB hpos weight hg]
    exact implicitCorrectionOn_eq hB hpos weight ⟨g, hg⟩
  · rw [implicitCorrectionCoeff_of_not_mem hB hpos weight hg,
      implicitCoefficientFunctional_eq_zero_of_not_mem hB hpos weight _ hg]

/-- The strict-predecessor coefficient equation has at most one full
coefficient function. Outside the seed semigroup the equation forces zero. -/
theorem implicitCoefficientSolution_unique (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    {a b : FlagExponent n → R}
    (ha : ∀ g, a g = implicitCoefficientFunctional hB hpos weight a g)
    (hb : ∀ g, b g = implicitCoefficientFunctional hB hpos weight b g) : a = b := by
  have hsame : ∀ g : positiveClosureAlphabet B, a g.val = b g.val := by
    intro g
    apply (implicitExponentWellFounded hB hpos).induction g
    intro h ih
    rw [ha, hb]
    apply implicitCoefficientFunctional_congr_lt hB hpos weight
    intro e he hlt
    exact ih ⟨e, he⟩ hlt
  funext g
  by_cases hg : g ∈ positiveClosureAlphabet B
  · exact hsame ⟨g, hg⟩
  · rw [ha, hb,
      implicitCoefficientFunctional_eq_zero_of_not_mem hB hpos weight a hg,
      implicitCoefficientFunctional_eq_zero_of_not_mem hB hpos weight b hg]

/-- Any array solving the exact coefficient equation is the constructed
correction; prefix support contains no extra choice of solution. -/
theorem implicitCorrection_unique (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (a : CoefficientArray n R)
    (ha : ∀ g, a.coeff g = implicitCoefficientFunctional hB hpos weight a.coeff g) :
    a = implicitCorrection hB hpos weight := by
  apply CoefficientArray.ext
  exact implicitCoefficientSolution_unique hB hpos weight ha (implicitCorrection_coeff_eq hB hpos weight)

/-- Existence and uniqueness follow from the actual well-founded
construction and finite coefficient recursion. -/
theorem existsUnique_implicitCorrection (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R) :
    ∃! a : CoefficientArray n R,
      ∀ g, a.coeff g = implicitCoefficientFunctional hB hpos weight a.coeff g := by
  exact ⟨implicitCorrection hB hpos weight, implicitCorrection_coeff_eq hB hpos weight,
    fun a ha => implicitCorrection_unique hB hpos weight a ha⟩

#print axioms implicitCoefficientFunctional_eq_zero_of_not_mem
#print axioms implicitCorrectionOn
#print axioms implicitCorrectionOn_eq
#print axioms support_implicitCorrectionCoeff_subset
#print axioms implicitCorrection
#print axioms implicitCorrection_support_positive
#print axioms coeff_implicitCorrection_zero
#print axioms implicitCorrection_coeff_eq
#print axioms implicitCoefficientSolution_unique
#print axioms implicitCorrection_unique
#print axioms existsUnique_implicitCorrection

end Hilbert16.Retest
