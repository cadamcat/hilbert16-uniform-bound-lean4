import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Open clock fibers of a prepared cell base

Proof sketch:
1. `previousClockBase Q.center Q.side (Fin.snoc p t) = Fin.snoc p (Q.center p + Q.side * t)`
   (`Fin.init_snoc`, `Fin.snoc_last`), with `Q = E.preparation.prepared c.val`.
2. Hence the fiber is `(fun t => Q.center p + Q.side * t) ⁻¹' {t | Fin.snoc p t ∈ cell} ∩ Ioi 0`.
3. The cell fiber is open (`c.property p`), the affine map is continuous
   (`IsOpen.preimage`), and `isOpen_Ioi`; intersect (`IsOpen.inter`).
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

private lemma preparedCellBase_fiber_eq (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (p : Space a) :
    {t : ℝ | Fin.snoc p t ∈ preparedCellBase E c} =
      (fun t => (E.preparation.prepared c.val).center p + (E.preparation.prepared c.val).side * t) ⁻¹'
        {u : ℝ | Fin.snoc p u ∈ E.preparation.cell c.val} ∩ Ioi 0 := by
  ext t
  simp only [preparedCellBase, mem_ofPred_eq, mem_inter_iff, mem_preimage,
    previousClockBase, Fin.init_snoc, Fin.snoc_last, mem_Ioi]

/-- The base points of a prepared cell in the prepared clock have open clock
fibers. Source: 09-subdivision.tex:78–105. -/
theorem preparedCellBase_fiber_open (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (p : Space a) :
    IsOpen {t : ℝ | Fin.snoc p t ∈ preparedCellBase E c} := by
  rw [preparedCellBase_fiber_eq]
  refine IsOpen.inter ?_ isOpen_Ioi
  exact (c.property p).preimage (continuous_const.add (continuous_const.mul continuous_id))

end Hilbert16.ResonantRedo
