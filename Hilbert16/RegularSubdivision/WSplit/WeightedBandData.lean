import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.WeightedBandBase
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedInverseClockDomains
import Hilbert16.ScalarSubdivision.RationalClockCoefficientDefinability
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Rational band data of a weighted pole-band piece

A prepared pole-band piece is the prepared clock piece of a nearest-center
chart of a rational piece. Its scalar field is the translated rational field
in the moving state, multiplied by the Euler multiplier of the prepared clock;
weighting by `τ^α` rescales the state. The resulting numerator and denominator
are polynomial families with definable coefficients on the base points of the
prepared cell in the prepared clock, and the scaled poles factor the weighted
denominator there. Source: 09-subdivision.tex:78–105,148–232,600–624.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The scalar of a piece is an exact quotient of polynomial fibers. -/
def RationalPieceFormula (P : ScalarIdentityPiece A) (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ) :
    Prop :=
  ∀ p τ u, P.scalar p (τ, u) =
    (fiberPolynomial f (Fin.snoc p τ)).eval u / (fiberPolynomial g (Fin.snoc p τ)).eval u

/-- The denominator fiber does not vanish on the piece. -/
def RationalPieceDenominator (P : ScalarIdentityPiece A) (g : MvPolynomial (Fin (a + 1 + 1)) ℝ) :
    Prop :=
  ∀ x ∈ P.region, (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0

/-- The rational data of a nearest-center piece of a rational piece.
Source: 09-subdivision.tex:158–174. -/
def nearestCenterRationalData (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    RationalScalarData (nearestCenterPiece P (regularPoleBandCenters F j) i)
      (max f.totalDegree g.totalDegree) g.totalDegree where
  numerator := poleBandNumerator f F j i
  denominator v := translatedPolynomial (fiberPolynomial g v)
    ((regularPoleBandCenters F j).center i.1 v) (stateSign i.2)
  numerator_degree := poleBandNumerator_degree f F j i
  denominator_degree v :=
    (natDegree_translatedPolynomial_le _ _ _).trans (natDegree_fiberPolynomial_le g v)
  denominator_nonzero x hx := by
    have h := poleBand_translated_denominator_ne P F j i x
      (hD x ((nearestCenterDomain P (regularPoleBandCenters F j) i).subset hx))
    simpa only [nearestCenterPiece_clockBasePoint] using h
  actual x hx := (nearestCenterPiece_rational_scalar_data P f g hR hD F j i).2 x hx

theorem nearestCenterRationalData_definable (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    (nearestCenterRationalData P hR hD F j i).DefinableOn (F.base j.val) := by
  refine ⟨poleBandNumerator_definable f F j i, ?_⟩
  exact translatedFiberPolynomial_definable g (F.baseDefinable j.val)
    ((regularPoleBandCenters F j).center_definable i.1) (stateSign i.2)

/-- Base points of a prepared clock cell in the prepared clock, with positive
clock. -/
def preparedCellBase (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) : Set (Space (a + 1)) :=
  previousClockBase (E.preparation.prepared c.val).center (E.preparation.prepared c.val).side ⁻¹'
      (E.preparation.cell c.val) ∩ {v | 0 < v (Fin.last a)}

theorem preparedCellBase_definable (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) :
    GloballySubanalytic (preparedCellBase E c) := by
  refine (PreparedFamily.previousClockBase_preimage_definable _
    (E.preparation.definableCell c.val)).inter ?_
  have ht : GloballySubanalyticOn univ (fun v : Space (a + 1) => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn (globallySubanalytic_univ _)
      (MvPolynomial.X (Fin.last a))
  simpa only [mem_univ, true_and] using ht.positive

theorem preparedCell_subset_band (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) :
    E.preparation.cell c.val ⊆ F.base j.val :=
  (E.preparation.subset c.val).trans (E.strata.subset _)

/-- The prepared clock piece of one cell of a pole band. -/
abbrev bandCellPiece (P : ScalarIdentityPiece A) (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) : ScalarIdentityPiece A :=
  preparedClockPiece (nearestCenterPiece P (regularPoleBandCenters F j) i)
    (E.preparation.definableCell c.val) c.property (E.preparation.prepared c.val)

/-- The rational data of a prepared clock piece of a pole band.
Source: 09-subdivision.tex:78–105. -/
def bandCellRationalData (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g)
    (E : PreparedPoleBand f F j i earlier) (c : OpenStratifiedClockCell E.preparation) :
    RationalScalarData (bandCellPiece P E c) (max f.totalDegree g.totalDegree) g.totalDegree :=
  (nearestCenterRationalData P hR hD F j i).clockChange (E.preparation.prepared c.val).center
    (E.preparation.prepared c.val).sideSign
    (preparedClockDomain _ (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val))

theorem bandCellRationalData_definable (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g)
    (E : PreparedPoleBand f F j i earlier) (c : OpenStratifiedClockCell E.preparation) :
    (bandCellRationalData P hR hD E c).DefinableOn (preparedCellBase E c) := by
  refine RationalScalarData.clockChange_definable _ _ _ _ (preparedCellBase_definable E c)
    (nearestCenterRationalData_definable P hR hD F j i) ?_ ?_
  · exact globallySubanalyticOn_mono
      (PreparedFamily.previousClockBase_center_definable _ (E.preparation.definableCell c.val))
      (preparedCellBase_definable E c) (fun _ hv => hv.1)
  · exact fun v hv => preparedCell_subset_band E c hv.1

/-- The rational data of the weighted prepared clock piece. -/
def weightedBandRationalData (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g)
    (E : PreparedPoleBand f F j i earlier) (c : OpenStratifiedClockCell E.preparation) (α : ℚ) :
    RationalScalarData (weightedScalarPiece (bandCellPiece P E c) α)
      (max (max f.totalDegree g.totalDegree) (g.totalDegree + 1)) g.totalDegree :=
  (bandCellRationalData P hR hD E c).weight α

theorem weightedBandRationalData_definable (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g)
    (E : PreparedPoleBand f F j i earlier) (c : OpenStratifiedClockCell E.preparation) (α : ℚ) :
    (weightedBandRationalData P hR hD E c α).DefinableOn (preparedCellBase E c) :=
  RationalScalarData.weight_definable _ α (preparedCellBase_definable E c)
    (bandCellRationalData_definable P hR hD E c) (fun _ hv => hv.2)

open Classical in
/-- A polynomial family that agrees with a given one on a definable base and
vanishes elsewhere. -/
def restrictedPolyFamily {n : ℕ} (B : Set (Space n)) (hB : GloballySubanalytic B)
    (P : Space n → Polynomial ℝ) (M : ℕ) (hdeg : ∀ v, (P v).natDegree ≤ M)
    (hdef : DefinablePolynomialFamily B P) : PolyFamily_w n where
  fib v := if v ∈ B then P v else 0
  totalDegree := M
  natDegree_le v := by
    split_ifs
    · exact hdeg v
    · simp
  coeff_definable k := by
    have h0 : GloballySubanalyticOn Bᶜ (fun _ : Space n => (0 : ℝ)) := by
      simpa using globallySubanalytic_polynomialGraphOn hB.compl 0
    have h := globallySubanalyticOn_ite_on hB (hdef k) h0
    convert h using 2 with v
    split_ifs <;> simp

open Classical in
theorem restrictedPolyFamily_fib_of_mem {n : ℕ} {B : Set (Space n)} (hB : GloballySubanalytic B)
    {P : Space n → Polynomial ℝ} {M : ℕ} (hdeg : ∀ v, (P v).natDegree ≤ M)
    (hdef : DefinablePolynomialFamily B P) {v : Space n} (hv : v ∈ B) :
    fiberPolynomial_w (restrictedPolyFamily B hB P M hdeg hdef) v = P v := by
  simp [fiberPolynomial_w, restrictedPolyFamily, hv]

open Classical in
theorem restrictedPolyFamily_fib_of_not_mem {n : ℕ} {B : Set (Space n)} (hB : GloballySubanalytic B)
    {P : Space n → Polynomial ℝ} {M : ℕ} (hdeg : ∀ v, (P v).natDegree ≤ M)
    (hdef : DefinablePolynomialFamily B P) {v : Space n} (hv : v ∉ B) :
    fiberPolynomial_w (restrictedPolyFamily B hB P M hdeg hdef) v = 0 := by
  simp [fiberPolynomial_w, restrictedPolyFamily, hv]

/-- A rescaled denominator with a complex product formula factors over the
rescaled roots. -/
theorem rescaledDenominator_map_eq {D : Polynomial ℝ} {q : ℕ} {r : Fin q → ℂ} {c s : ℝ}
    (hs : s ≠ 0) (hD : ∀ u : ℂ, D.eval₂ Complex.ofRealHom u = (c : ℂ) * ∏ k, (u - r k)) :
    (rescaledDenominator D s).map Complex.ofRealHom =
      Polynomial.C ((s * c * s ^ q : ℝ) : ℂ) * ∏ k, (Polynomial.X - Polynomial.C (r k / s)) := by
  apply Polynomial.funext
  intro z
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [Polynomial.eval_map]
  simp only [rescaledDenominator, translatedPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, map_zero, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  rw [hD]
  have hprod : ∏ k, ((Complex.ofRealHom s) * z - r k) = (s : ℂ) ^ q * ∏ k, (z - r k / s) := by
    rw [← Fin.prod_const q (s : ℂ), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    change (s : ℂ) * z - r k = (s : ℂ) * (z - r k / s)
    field_simp
  rw [hprod]
  push_cast
  simp only [Complex.ofRealHom_eq_coe]
  ring

theorem leadingCoeff_of_map_eq {P : Polynomial ℝ} {q : ℕ} {r : Fin q → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : P.map Complex.ofRealHom = Polynomial.C c * ∏ k, (Polynomial.X - Polynomial.C (r k))) :
    (P.leadingCoeff : ℂ) = c ∧ P.natDegree = q := by
  have hmonic : (∏ k, (Polynomial.X - Polynomial.C (r k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (r k)
  have hlc : (P.map Complex.ofRealHom).leadingCoeff = c := by
    rw [h, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  have hdeg : (P.map Complex.ofRealHom).natDegree = q := by
    rw [h, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_prod_of_monic _ _
      fun k _ => Polynomial.monic_X_sub_C (r k)]
    simp
  refine ⟨?_, ?_⟩
  · rw [← hlc, Polynomial.leadingCoeff_map_of_injective Complex.ofRealHom.injective]
    rfl
  · rw [← hdeg, Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]

/-- The scaled displacement of a pole of the band at a base point of a prepared
cell in the prepared clock. Source: 09-subdivision.tex:600–624. -/
def weightedPole (E : PreparedPoleBand f F j i earlier) (c : OpenStratifiedClockCell E.preparation)
    (α : ℚ) (k : Fin (F.degree j.val)) (v : Space (a + 1)) : ℂ :=
  poleBandDisplacement F j i k
      (previousClockBase (E.preparation.prepared c.val).center
        (E.preparation.prepared c.val).side v) /
    (weightScale α v : ℂ)

/-- The weighted denominator has the scaled poles as complex roots. -/
theorem weightedBandDenominator_map (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g) (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ) {v : Space (a + 1)}
    (hv : v ∈ preparedCellBase E c) :
    ((weightedBandRationalData P hR hD E c α).denominator v).map Complex.ofRealHom =
      Polynomial.C ((weightScale α v *
        ((fiberPolynomial g (previousClockBase (E.preparation.prepared c.val).center
          (E.preparation.prepared c.val).side v)).leadingCoeff * stateSign i.2 ^ F.degree j.val) *
        weightScale α v ^ F.degree j.val : ℝ) : ℂ) *
        ∏ k, (Polynomial.X - Polynomial.C (weightedPole E c α k v)) := by
  have hs : 0 < weightScale α v := Real.rpow_pos_of_pos hv.2 _
  have hw : previousClockBase (E.preparation.prepared c.val).center
      (E.preparation.prepared c.val).side v ∈ F.base j.val := preparedCell_subset_band E c hv.1
  exact rescaledDenominator_map_eq hs.ne' (fun u => by
    have h := poleBandDenominator_product F j i _ hw u
    dsimp only [bandCellRationalData, RationalScalarData.clockChange, nearestCenterRationalData]
    rw [h]
    push_cast
    ring)

end Hilbert16.ResonantRedo
