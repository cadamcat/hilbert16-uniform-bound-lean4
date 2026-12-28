import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableComplexProductsGoal
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
/-! # Finite denominator prefactors retained before joint preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a : ℕ} {g : PolyFamily_w (a + 1)}

/-- Use the coefficient at the fixed degree, so the whole function is
definable before restricting it to its degree stratum.
Source: 09-subdivision.tex:158–194,223–242. -/
def poleBandPrefactor_w (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) : ℂ :=
  ((fiberPolynomial_w g v).coeff (F.degree j.val) : ℂ) *
    (stateSign i.2 : ℂ) ^ F.degree j.val *
      poleAmplitude (fun k => poleBandDisplacement_w F j i k v) large

theorem poleBandPrefactor_eq_w (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) :
    poleBandPrefactor_w F j i large v = ((fiberPolynomial_w g v).leadingCoeff : ℂ) *
      (stateSign i.2 : ℂ) ^ F.degree j.val *
        poleAmplitude (fun k => poleBandDisplacement_w F j i k v) large := by
  unfold poleBandPrefactor_w
  have hc : (fiberPolynomial_w g v).coeff (F.degree j.val) = (fiberPolynomial_w g v).leadingCoeff := by
    rw [F.degree_actual j.val v hv]
    rfl
  rw [hc]

theorem poleBandPrefactor_definable_of_products_w (hProducts : DefinableComplexProductsStatement)
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (large : Fin (F.degree j.val) → Bool) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandPrefactor_w F j i large v).re) := by
  have hzero : GloballySubanalyticOn (F.base j.val) (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) 0
  have hone : GloballySubanalyticOn (F.base j.val) (fun _ => (1 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) 1
  have hfactor (k : Fin (F.degree j.val)) :
      GloballySubanalyticOn (F.base j.val)
        (fun v => (poleBaseFactor (poleBandDisplacement_w F j i k v) (large k)).re) ∧
      GloballySubanalyticOn (F.base j.val)
        (fun v => (poleBaseFactor (poleBandDisplacement_w F j i k v) (large k)).im) := by
    cases h : large k
    · constructor
      · simpa [poleBaseFactor, h] using globallySubanalyticOn_signed_sub hzero
          (poleBandDisplacement_re_definable_w F j i k) 1
      · simpa [poleBaseFactor, h] using globallySubanalyticOn_signed_sub hzero
          (poleBandDisplacement_im_definable_w F j i k) 1
    · simpa [poleBaseFactor, h] using And.intro hone hzero
  have hprod := (hProducts (a + 1) (F.degree j.val) (F.base j.val)
    (F.baseDefinable j.val)
    (fun k v => poleBaseFactor (poleBandDisplacement_w F j i k v) (large k)) hfactor).1
  have hsign : GloballySubanalyticOn (F.base j.val)
      (fun _ => stateSign i.2 ^ F.degree j.val) := by
    simpa using globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val)
      (MvPolynomial.C (stateSign i.2 ^ F.degree j.val))
  have h := globallySubanalyticOn_mul
    (globallySubanalyticOn_mul (fiberPolynomial_definable_w g (F.baseDefinable j.val)
      (F.degree j.val)) hsign) hprod
  simpa only [poleBandPrefactor_w, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    poleAmplitude] using h

abbrev poleBandPrefactorCount_w (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) : ℕ :=
  Fintype.card (Fin (F.degree j.val) → Bool)

/-- Every label pattern is retained before the far factor is chosen.
The old clock and any supplied earlier data follow this finite family.
Source: 09-subdivision.tex:78–105,180–204,254–269. -/
def poleBandRetainedData_w {m : ℕ} (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (poleBandPrefactorCount_w F j + (1 + m)) → Space (a + 1) → ℝ :=
  Fin.append (fun k v => (poleBandPrefactor_w F j i
    ((Fintype.equivFin (Fin (F.degree j.val) → Bool)).symm k) v).re)
    (Fin.append (fun _ : Fin 1 => fun v => v (Fin.last a)) earlier)

def poleBandRetainedDenominatorSlot_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (m : ℕ) (large : Fin (F.degree j.val) → Bool) :
    Fin (poleBandPrefactorCount_w F j + (1 + m)) :=
  Fin.castAdd (1 + m) ((Fintype.equivFin (Fin (F.degree j.val) → Bool)) large)

def poleBandRetainedClockSlot_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (m : ℕ) : Fin (poleBandPrefactorCount_w F j + (1 + m)) :=
  Fin.natAdd (poleBandPrefactorCount_w F j) (Fin.castAdd m (0 : Fin 1))

theorem poleBandRetainedData_denominator_w {m : ℕ} (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (earlier : Fin m → Space (a + 1) → ℝ) (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) :
    poleBandRetainedData_w F j i earlier (poleBandRetainedDenominatorSlot_w F j m large) v =
      (poleBandPrefactor_w F j i large v).re := by
  simp only [poleBandRetainedData_w, poleBandRetainedDenominatorSlot_w, Fin.append_left,
    Equiv.symm_apply_apply]

theorem poleBandRetainedData_clock_w {m : ℕ} (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (earlier : Fin m → Space (a + 1) → ℝ) (v : Space (a + 1)) :
    poleBandRetainedData_w F j i earlier (poleBandRetainedClockSlot_w F j m) v = v (Fin.last a) := by
  simp only [poleBandRetainedData_w, poleBandRetainedClockSlot_w, Fin.append_right, Fin.append_left]

theorem poleBandRetainedData_definable_of_products_w {m : ℕ}
    (hProducts : DefinableComplexProductsStatement)
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (poleBandPrefactorCount_w F j + (1 + m))) :
    GloballySubanalyticOn (F.base j.val) (poleBandRetainedData_w F j i earlier k) := by
  unfold poleBandRetainedData_w
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using poleBandPrefactor_definable_of_products_w hProducts F j i _
  · simp only [Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left, MvPolynomial.eval_X] using
        globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val) (MvPolynomial.X (Fin.last a))
    · simpa only [Fin.append_right] using hearlier k

theorem preparedPoleBandWithPrefactors_of_products_w {m : ℕ}
    (hProducts : DefinableComplexProductsStatement)
    (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k)) :
    Nonempty (PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier)) :=
  preparedPoleBand_w f F j i _
    (poleBandRetainedData_definable_of_products_w hProducts F j i earlier hearlier)

theorem poleBandPrefactor_definable_w
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (large : Fin (F.degree j.val) → Bool) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandPrefactor_w F j i large v).re) :=
  poleBandPrefactor_definable_of_products_w definable_complex_products F j i large

theorem poleBandRetainedData_definable_w {m : ℕ}
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (poleBandPrefactorCount_w F j + (1 + m))) :
    GloballySubanalyticOn (F.base j.val) (poleBandRetainedData_w F j i earlier k) :=
  poleBandRetainedData_definable_of_products_w definable_complex_products F j i earlier hearlier k

theorem preparedPoleBandWithPrefactors_w {m : ℕ}
    (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k)) :
    Nonempty (PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier)) :=
  preparedPoleBandWithPrefactors_of_products_w definable_complex_products f F j i earlier hearlier

#print axioms poleBandPrefactor_definable_of_products_w
#print axioms poleBandRetainedData_denominator_w
#print axioms preparedPoleBandWithPrefactors_of_products_w
#print axioms poleBandPrefactor_definable_w
#print axioms poleBandRetainedData_definable_w
#print axioms preparedPoleBandWithPrefactors_w

end Hilbert16.ScalarSubdivision
