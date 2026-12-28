import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.Pending.PreparedCellBaseOpen
import Hilbert16.RegularSubdivision.WSplit.Pending.WeightedBandDenominator
import Hilbert16.RegularSubdivision.WSplit.Pending.WeightedBandGeometry
import Hilbert16.RegularSubdivision.WSplit.Pending.WeightedPoleAnalytic
import Hilbert16.RegularSubdivision.WSplit.Pending.WeightedPoleDefinable
import Hilbert16.RegularSubdivision.WSplit.Pending.WeightedPoleSign
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Band data of a weighted pole-band piece

On the base points of one prepared cell in the prepared clock, the weighted
numerator and denominator are polynomial families with definable coefficients;
extended by zero elsewhere they are global families. The weighted denominator
splits over the scaled poles on that base, which is one open pole band with
fixed half-planes. The weighted state is already centered: the zero center of
this band, with positive sign, reproduces the weighted field exactly.
Source: 09-subdivision.tex:148–232,600–624.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

section ZeroCenter

variable {a : ℕ} {fw gw : PolyFamily_w (a + 1)}

theorem regularPoleBandCenters_w_center_last (F : RegularPolynomialFactorizations_w gw)
    (j : OpenPoleBand_w F) (v : Space (a + 1)) :
    (regularPoleBandCenters_w F j).center (Fin.last _) v = 0 := by
  simp [regularPoleBandCenters_w]

/-- The zero center with positive sign does not translate the state. -/
theorem translatedPolynomial_zeroCenter_eval (F : RegularPolynomialFactorizations_w gw)
    (j : OpenPoleBand_w F) (Pol : Polynomial ℝ) (v : Space (a + 1)) (U : ℝ) :
    (translatedPolynomial Pol ((regularPoleBandCenters_w F j).center (Fin.last _) v)
      (stateSign true)).eval U = Pol.eval U := by
  rw [eval_translatedPolynomial, regularPoleBandCenters_w_center_last]
  simp [stateSign]

/-- The zero center with positive sign keeps the numerator. -/
theorem poleBandNumerator_w_zeroCenter_eval (F : RegularPolynomialFactorizations_w gw)
    (j : OpenPoleBand_w F) (v : Space (a + 1)) (U : ℝ) :
    (poleBandNumerator_w fw F j (Fin.last _, true) v).eval U = (fiberPolynomial_w fw v).eval U := by
  have hval : ((regularPoleBandCenters_w F j).single (Fin.last _)).value (Fin.init v) =
      fun _ => 0 := by
    funext t
    simp [ClockBandCenter.value, ClockBandCenters.single, regularPoleBandCenters_w]
  have hc : ((regularPoleBandCenters_w F j).single (Fin.last _)).center v = 0 := by
    simp [ClockBandCenters.single, regularPoleBandCenters_w]
  dsimp only [poleBandNumerator_w]
  rw [hval, hc, deriv_const]
  simp [translatedNumerator, eval_translatedPolynomial, stateSign]

end ZeroCenter

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}

/-- The rational data of a weighted pole-band piece: polynomial families with
definable coefficients, the factorization of the denominator on one band with
fixed half-planes, the zero state center, and the band identities.
Source: 09-subdivision.tex:600–624. -/
structure WeightedBandData (W : ScalarIdentityPiece A) (α : ℚ) where
  f : PolyFamily_w (a + 1)
  g : PolyFamily_w (a + 1)
  F : RegularPolynomialFactorizations_w g
  j : OpenPoleBand_w F
  i : Fin (poleBandCenterCount_w F j) × Bool
  G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)
  hpos : ∀ x ∈ (weightedScalarPiece W α).region, 0 < ((weightedScalarPiece W α).coordinate x).2
  hscalar : ∀ x ∈ (weightedScalarPiece W α).region,
    (weightedScalarPiece W α).scalar (fun l => x (Fin.castAdd 2 l))
        ((weightedScalarPiece W α).coordinate x) =
      (poleBandNumerator_w f F j i (clockBasePoint (weightedScalarPiece W α) x)).eval
          ((weightedScalarPiece W α).coordinate x).2 /
        (translatedPolynomial (fiberPolynomial_w g (clockBasePoint (weightedScalarPiece W α) x))
          ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint (weightedScalarPiece W α) x))
          (stateSign i.2)).eval ((weightedScalarPiece W α).coordinate x).2
  hden : ∀ x ∈ (weightedScalarPiece W α).region,
    (translatedPolynomial (fiberPolynomial_w g (clockBasePoint (weightedScalarPiece W α) x))
      ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint (weightedScalarPiece W α) x))
      (stateSign i.2)).eval ((weightedScalarPiece W α).coordinate x).2 ≠ 0
  hsep : ∀ x ∈ (weightedScalarPiece W α).region, ∀ k,
    ((weightedScalarPiece W α).coordinate x).2 ≤
      ‖(((weightedScalarPiece W α).coordinate x).2 : ℂ) -
        poleBandDisplacement_w F j i k (clockBasePoint (weightedScalarPiece W α) x)‖
  hbase : ∀ x ∈ (weightedScalarPiece W α).region,
    clockBasePoint (weightedScalarPiece W α) x ∈ F.base j.val


section Construction

variable {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}
variable (P : ScalarIdentityPiece A) (hR : RationalPieceFormula P f g)
    (hD : RationalPieceDenominator P g) (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ)

/-- The weighted numerator on the prepared cell base, extended by zero. -/
def weightedBandNumeratorFamily : PolyFamily_w (a + 1) :=
  restrictedPolyFamily (preparedCellBase E c) (preparedCellBase_definable E c)
    (weightedBandRationalData P hR hD E c α).numerator _
    (weightedBandRationalData P hR hD E c α).numerator_degree
    (weightedBandRationalData_definable P hR hD E c α).1

/-- The weighted denominator on the prepared cell base, extended by zero. -/
def weightedBandDenominatorFamily : PolyFamily_w (a + 1) :=
  restrictedPolyFamily (preparedCellBase E c) (preparedCellBase_definable E c)
    (weightedBandRationalData P hR hD E c α).denominator _
    (weightedBandRationalData P hR hD E c α).denominator_degree
    (weightedBandRationalData_definable P hR hD E c α).2

theorem weightedBandNumeratorFamily_fib {v : Space (a + 1)} (hv : v ∈ preparedCellBase E c) :
    fiberPolynomial_w (weightedBandNumeratorFamily P hR hD E c α) v =
      (weightedBandRationalData P hR hD E c α).numerator v :=
  restrictedPolyFamily_fib_of_mem _ _ _ hv

theorem weightedBandDenominatorFamily_fib {v : Space (a + 1)} (hv : v ∈ preparedCellBase E c) :
    fiberPolynomial_w (weightedBandDenominatorFamily P hR hD E c α) v =
      (weightedBandRationalData P hR hD E c α).denominator v :=
  restrictedPolyFamily_fib_of_mem _ _ _ hv

/-- The weighted denominator splits over the scaled poles on one band: the
prepared cell base. Source: 09-subdivision.tex:158–170,600–624. -/
def weightedBandFactorization :
    RegularPolynomialFactorizations_w (weightedBandDenominatorFamily P hR hD E c α) where
  count := 1
  base _ := preparedCellBase E c
  baseDefinable _ := preparedCellBase_definable E c
  degree _ := F.degree j.val
  degree_bounded _ := F.degree_bounded j.val
  degree_actual _ v hv := by
    rw [weightedBandDenominatorFamily_fib P hR hD E c α hv]
    exact (weightedBandDenominator_factor P hR hD E c α hv).2.1.symm
  nonzero _ v hv := by
    rw [weightedBandDenominatorFamily_fib P hR hD E c α hv]
    exact (weightedBandDenominator_factor P hR hD E c α hv).1
  pole _ k := weightedPole E c α k
  pole_real_definable _ k := (weightedPole_definable E c α k).1
  pole_imaginary_definable _ k := (weightedPole_definable E c α k).2
  pole_analytic _ k := weightedPole_analytic E c α k
  factorization _ v hv := by
    rw [weightedBandDenominatorFamily_fib P hR hD E c α hv]
    exact (weightedBandDenominator_factor P hR hD E c α hv).2.2
  covers v := by
    classical
    simp only [polynomialNonzeroBase_w, mem_setOf_eq]
    constructor
    · intro hv
      by_contra h
      push_neg at h
      exact hv (restrictedPolyFamily_fib_of_not_mem _ _ _ (h 0))
    · rintro ⟨_, hv⟩
      rw [weightedBandDenominatorFamily_fib P hR hD E c α hv]
      exact (weightedBandDenominator_factor P hR hD E c α hv).1

/-- The prepared cell base as an open pole band. -/
def weightedBandIndex : OpenPoleBand_w (weightedBandFactorization P hR hD E c α) :=
  ⟨⟨0, Nat.zero_lt_one⟩, fun p => preparedCellBase_fiber_open E c p⟩

/-- The band data of the weighted cell piece: the zero center with positive
sign. Source: 09-subdivision.tex:600–624. -/
def weightedBandDataOf (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)) :
    WeightedBandData (bandCellPiece P E c) α where
  f := weightedBandNumeratorFamily P hR hD E c α
  g := weightedBandDenominatorFamily P hR hD E c α
  F := weightedBandFactorization P hR hD E c α
  j := weightedBandIndex P hR hD E c α
  i := (Fin.last _, true)
  G := fixedPoleHalfplanes _ _ (fun k => weightedPole_im_sign E c α G k)
  hpos x hx := (weightedBand_geometry P E c α x hx).2.1
  hscalar x hx := by
    have hb := (weightedBand_geometry P E c α x hx).1
    rw [(weightedBandRationalData P hR hD E c α).actual x hx,
      poleBandNumerator_w_zeroCenter_eval, translatedPolynomial_zeroCenter_eval,
      weightedBandNumeratorFamily_fib P hR hD E c α hb,
      weightedBandDenominatorFamily_fib P hR hD E c α hb]
  hden x hx := by
    have hb := (weightedBand_geometry P E c α x hx).1
    rw [translatedPolynomial_zeroCenter_eval, weightedBandDenominatorFamily_fib P hR hD E c α hb]
    exact (weightedBandRationalData P hR hD E c α).denominator_nonzero x hx
  hsep x hx k := by
    have h := (weightedBand_geometry P E c α x hx).2.2 k
    have hd : poleBandDisplacement_w (weightedBandFactorization P hR hD E c α)
        (weightedBandIndex P hR hD E c α) (Fin.last _, true) k
        (clockBasePoint (weightedScalarPiece (bandCellPiece P E c) α) x) =
        weightedPole E c α k (clockBasePoint (weightedScalarPiece (bandCellPiece P E c) α) x) := by
      simp only [poleBandDisplacement_w, regularPoleBandCenters_w_center_last, stateSign]
      simp [weightedBandFactorization]
    rw [hd]
    exact h
  hbase x hx := (weightedBand_geometry P E c α x hx).1

end Construction

/-- The weighted pole-band piece of a prepared pole-band piece has rational
band data. Source: 09-subdivision.tex:600–624. -/
theorem exists_weightedBandData {W : ScalarIdentityPiece A} (hW : PreparedBandPiece W)
    (α : ℚ) : Nonempty (WeightedBandData W α) := by
  obtain ⟨P, f, g, F, j, i, m, earlier, E, G, hR, hD, c, rfl⟩ := hW
  exact ⟨weightedBandDataOf P hR hD E c α G⟩

end Hilbert16.ResonantRedo
