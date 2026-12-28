import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.WeightedBandBase
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedInverseClockDomains
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Definability of the scaled poles

Proof sketch:
1. `(z / (s : ℂ)).re = z.re / s` and `.im = z.im / s` for real `s`
   (`Complex.div_ofReal_re`, `Complex.div_ofReal_im`).
2. `poleBandDisplacement_re_definable` / `_im_definable` (ScalarSubdivision/PoleBandData.lean:70,79)
   are definable on `F.base j`; compose with `previousClockBase Q.center Q.side` on
   `preparedCellBase E c` exactly as in `RationalScalarData.clockChange_definable`
   (ScalarSubdivision/RationalClockCoefficientDefinability.lean:29: `htuple` from
   `PreparedFamily.previousClockBase_center_definable`, then `globallySubanalyticOn_comp_tuple`),
   using `preparedCell_subset_band` for the maps-to.
3. `weightScale α` is definable on the base (`globallySubanalyticOn_rpow_rat`, positive last
   coordinate); divide (`globallySubanalyticOn_div`).
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The real and imaginary parts of the scaled poles are definable on the base
points of the prepared cell. -/
theorem weightedPole_definable (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ) (k : Fin (F.degree j.val)) :
    GloballySubanalyticOn (preparedCellBase E c) (fun v => (weightedPole E c α k v).re) ∧
      GloballySubanalyticOn (preparedCellBase E c) (fun v => (weightedPole E c α k v).im) := by
  have hV := preparedCellBase_definable E c
  have ht : GloballySubanalyticOn (preparedCellBase E c) (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X (Fin.last a))
  have hs : GloballySubanalyticOn (preparedCellBase E c) (fun v => weightScale α v) :=
    globallySubanalyticOn_rpow_rat ht (fun _ hv => hv.2.le) α
  let Q := E.preparation.prepared c.val
  have hc : GloballySubanalyticOn (preparedCellBase E c) (fun v => Q.center (Fin.init v)) :=
    globallySubanalyticOn_mono
      (PreparedFamily.previousClockBase_center_definable Q (E.preparation.definableCell c.val))
      hV (fun _ hv => hv.1)
  have hside : GloballySubanalyticOn (preparedCellBase E c) (fun _ => Q.side) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.C Q.side)
  have hst := globallySubanalyticOn_mul hside ht
  have hclock := globallySubanalyticOn_add hc hst
  have htuple (l : Fin (a + 1)) :
      GloballySubanalyticOn (preparedCellBase E c) (fun v => previousClockBase Q.center Q.side v l) := by
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa only [previousClockBase, Fin.snoc_last] using hclock
    · simpa only [previousClockBase, Fin.snoc_castSucc, Fin.init, MvPolynomial.eval_X] using
        globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X l.castSucc)
  have hmap : ∀ v ∈ preparedCellBase E c, previousClockBase Q.center Q.side v ∈ F.base j.val :=
    fun _ hv => preparedCell_subset_band E c hv.1
  have h_re_comp := globallySubanalyticOn_comp_tuple hV
    (fun l v => previousClockBase Q.center Q.side v l) htuple
    (poleBandDisplacement_re_definable F j i k)
  have h_re := globallySubanalyticOn_mono h_re_comp hV (fun v hv => ⟨hv, hmap v hv⟩)
  have h_im_comp := globallySubanalyticOn_comp_tuple hV
    (fun l v => previousClockBase Q.center Q.side v l) htuple
    (poleBandDisplacement_im_definable F j i k)
  have h_im := globallySubanalyticOn_mono h_im_comp hV (fun v hv => ⟨hv, hmap v hv⟩)
  have h_re_div := globallySubanalyticOn_div h_re hs
  have h_im_div := globallySubanalyticOn_div h_im hs
  have h_re_eq : (fun v => (weightedPole E c α k v).re) =
      fun v => (poleBandDisplacement F j i k
        (previousClockBase (E.preparation.prepared c.val).center
          (E.preparation.prepared c.val).side v)).re / weightScale α v := by
    ext v
    simp only [weightedPole, Complex.div_ofReal_re]
  have h_im_eq : (fun v => (weightedPole E c α k v).im) =
      fun v => (poleBandDisplacement F j i k
        (previousClockBase (E.preparation.prepared c.val).center
          (E.preparation.prepared c.val).side v)).im / weightScale α v := by
    ext v
    simp only [weightedPole, Complex.div_ofReal_im]
  rw [h_re_eq, h_im_eq]
  exact ⟨h_re_div, h_im_div⟩

end Hilbert16.ResonantRedo
