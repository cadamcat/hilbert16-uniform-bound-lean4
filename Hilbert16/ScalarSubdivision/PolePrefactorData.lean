import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableComplexProductsGoal
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
/-! # Finite denominator prefactors retained before joint preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a : ℕ} {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

/-- Use the coefficient at the fixed degree, so the whole function is
definable before restricting it to its degree stratum.
Source: 09-subdivision.tex:158–194,223–242. -/
def poleBandPrefactor (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) : ℂ :=
  ((fiberPolynomial g v).coeff (F.degree j.val) : ℂ) *
    (stateSign i.2 : ℂ) ^ F.degree j.val *
      poleAmplitude (fun k => poleBandDisplacement F j i k v) large

theorem poleBandPrefactor_eq (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) :
    poleBandPrefactor F j i large v = ((fiberPolynomial g v).leadingCoeff : ℂ) *
      (stateSign i.2 : ℂ) ^ F.degree j.val *
        poleAmplitude (fun k => poleBandDisplacement F j i k v) large := by
  unfold poleBandPrefactor
  have hc : (fiberPolynomial g v).coeff (F.degree j.val) = (fiberPolynomial g v).leadingCoeff := by
    rw [F.degree_actual j.val v hv]
    rfl
  rw [hc]

theorem poleBandPrefactor_definable_of_products (hProducts : DefinableComplexProductsStatement)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (large : Fin (F.degree j.val) → Bool) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandPrefactor F j i large v).re) := by
  have hzero : GloballySubanalyticOn (F.base j.val) (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) 0
  have hone : GloballySubanalyticOn (F.base j.val) (fun _ => (1 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) 1
  have hfactor (k : Fin (F.degree j.val)) :
      GloballySubanalyticOn (F.base j.val)
        (fun v => (poleBaseFactor (poleBandDisplacement F j i k v) (large k)).re) ∧
      GloballySubanalyticOn (F.base j.val)
        (fun v => (poleBaseFactor (poleBandDisplacement F j i k v) (large k)).im) := by
    cases h : large k
    · constructor
      · simpa [poleBaseFactor, h] using globallySubanalyticOn_signed_sub hzero
          (poleBandDisplacement_re_definable F j i k) 1
      · simpa [poleBaseFactor, h] using globallySubanalyticOn_signed_sub hzero
          (poleBandDisplacement_im_definable F j i k) 1
    · simpa [poleBaseFactor, h] using And.intro hone hzero
  have hprod := (hProducts (a + 1) (F.degree j.val) (F.base j.val)
    (F.baseDefinable j.val)
    (fun k v => poleBaseFactor (poleBandDisplacement F j i k v) (large k)) hfactor).1
  have hsign : GloballySubanalyticOn (F.base j.val)
      (fun _ => stateSign i.2 ^ F.degree j.val) := by
    simpa using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val)
      (MvPolynomial.C (stateSign i.2 ^ F.degree j.val))
  have h := globallySubanalyticOn_mul
    (globallySubanalyticOn_mul (fiberPolynomial_definable g (F.baseDefinable j.val)
      (F.degree j.val)) hsign) hprod
  simpa only [poleBandPrefactor, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    poleAmplitude] using h

abbrev poleBandPrefactorCount (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) : ℕ :=
  Fintype.card (Fin (F.degree j.val) → Bool)

/-- Every label pattern is retained before the far factor is chosen.
The old clock and any supplied earlier data follow this finite family.
Source: 09-subdivision.tex:78–105,180–204,254–269. -/
def poleBandRetainedData {m : ℕ} (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (poleBandPrefactorCount F j + (1 + m)) → Space (a + 1) → ℝ :=
  Fin.append (fun k v => (poleBandPrefactor F j i
    ((Fintype.equivFin (Fin (F.degree j.val) → Bool)).symm k) v).re)
    (Fin.append (fun _ : Fin 1 => fun v => v (Fin.last a)) earlier)

def poleBandRetainedDenominatorSlot (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (m : ℕ) (large : Fin (F.degree j.val) → Bool) :
    Fin (poleBandPrefactorCount F j + (1 + m)) :=
  Fin.castAdd (1 + m) ((Fintype.equivFin (Fin (F.degree j.val) → Bool)) large)

def poleBandRetainedClockSlot (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (m : ℕ) : Fin (poleBandPrefactorCount F j + (1 + m)) :=
  Fin.natAdd (poleBandPrefactorCount F j) (Fin.castAdd m (0 : Fin 1))

theorem poleBandRetainedData_denominator {m : ℕ} (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (earlier : Fin m → Space (a + 1) → ℝ) (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) :
    poleBandRetainedData F j i earlier (poleBandRetainedDenominatorSlot F j m large) v =
      (poleBandPrefactor F j i large v).re := by
  simp only [poleBandRetainedData, poleBandRetainedDenominatorSlot, Fin.append_left,
    Equiv.symm_apply_apply]

theorem poleBandRetainedData_clock {m : ℕ} (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (earlier : Fin m → Space (a + 1) → ℝ) (v : Space (a + 1)) :
    poleBandRetainedData F j i earlier (poleBandRetainedClockSlot F j m) v = v (Fin.last a) := by
  simp only [poleBandRetainedData, poleBandRetainedClockSlot, Fin.append_right, Fin.append_left]

theorem poleBandRetainedData_definable_of_products {m : ℕ}
    (hProducts : DefinableComplexProductsStatement)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (poleBandPrefactorCount F j + (1 + m))) :
    GloballySubanalyticOn (F.base j.val) (poleBandRetainedData F j i earlier k) := by
  unfold poleBandRetainedData
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using poleBandPrefactor_definable_of_products hProducts F j i _
  · simp only [Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left, MvPolynomial.eval_X] using
        globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) (MvPolynomial.X (Fin.last a))
    · simpa only [Fin.append_right] using hearlier k

theorem preparedPoleBandWithPrefactors_of_products {m : ℕ}
    (hProducts : DefinableComplexProductsStatement)
    (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k)) :
    Nonempty (PreparedPoleBand f F j i (poleBandRetainedData F j i earlier)) :=
  preparedPoleBand f F j i _
    (poleBandRetainedData_definable_of_products hProducts F j i earlier hearlier)

theorem poleBandPrefactor_definable
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (large : Fin (F.degree j.val) → Bool) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandPrefactor F j i large v).re) :=
  poleBandPrefactor_definable_of_products definable_complex_products F j i large

theorem poleBandRetainedData_definable {m : ℕ}
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (poleBandPrefactorCount F j + (1 + m))) :
    GloballySubanalyticOn (F.base j.val) (poleBandRetainedData F j i earlier k) :=
  poleBandRetainedData_definable_of_products definable_complex_products F j i earlier hearlier k

theorem preparedPoleBandWithPrefactors {m : ℕ}
    (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k)) :
    Nonempty (PreparedPoleBand f F j i (poleBandRetainedData F j i earlier)) :=
  preparedPoleBandWithPrefactors_of_products definable_complex_products f F j i earlier hearlier

#print axioms poleBandPrefactor_definable_of_products
#print axioms poleBandRetainedData_denominator
#print axioms preparedPoleBandWithPrefactors_of_products
#print axioms poleBandPrefactor_definable
#print axioms poleBandRetainedData_definable
#print axioms preparedPoleBandWithPrefactors

end Hilbert16.ScalarSubdivision
