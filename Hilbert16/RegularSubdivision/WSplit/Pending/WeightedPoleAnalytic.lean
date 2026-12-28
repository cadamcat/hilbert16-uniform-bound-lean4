import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.WeightedBandBase
import Hilbert16.RegularSubdivision.WSplit.WeightedBandData
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PureScaleCalculus
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Analyticity of the scaled poles

Proof sketch:
1. For `v ∈ preparedCellBase E c`, `Fin.init v ∈ parameterBase (cell)` (witness: the last
   coordinate of `previousClockBase … v`), and `previousClockBase Q.center Q.side v ∈ cell ⊆ F.base`
   (`preparedCell_subset_band`).
2. `previousClockBase Q.center Q.side` is analytic within the base: its last coordinate is
   `Q.center (Fin.init v) + Q.side * v (Fin.last a)` with `Q.centerAnalytic` (AnalyticOn on
   `parameterBase`) composed with `Fin.init` (`AnalyticWithinAt.comp`, maps-to from 1); the other
   coordinates are projections (`analyticWithinAt_pi_iff` / `AnalyticAt.pi`).
3. `poleBandDisplacement F j i k = stateSign * (F.pole j k − center)` is analytic within `F.base`
   (`F.pole_analytic`, `(regularPoleBandCenters F j).center_analytic` cast to ℂ); compose.
4. `weightScale α v = Real.rpow (v last) α` is analytic at positive last coordinate
   (`real_rpow_analyticAt`, ScalarSubdivision/PureScaleCalculus.lean:10) and nonzero; divide
   (`AnalyticWithinAt.div`), casting the real scale to ℂ (`Complex.ofRealCLM`).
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

private theorem poleBandDisplacement_analytic
    {g : MvPolynomial (Fin (a + 1 + 1)) ℝ} (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool) (k : Fin (F.degree j.val)) :
    AnalyticOn ℝ (poleBandDisplacement F j i k) (F.base j.val) := by
  intro w hw
  have h1 : AnalyticWithinAt ℝ (F.pole j.val k) (F.base j.val) w := F.pole_analytic j.val k w hw
  have h2 : AnalyticWithinAt ℝ (fun v => ((regularPoleBandCenters F j).center i.1 v : ℂ)) (F.base j.val) w :=
    (Complex.ofRealCLM.analyticAt _).comp_analyticWithinAt
      ((regularPoleBandCenters F j).center_analytic i.1 w hw)
  have hsub : AnalyticWithinAt ℝ
      (fun v => F.pole j.val k v - ((regularPoleBandCenters F j).center i.1 v : ℂ)) (F.base j.val) w :=
    h1.sub h2
  exact analyticWithinAt_const.mul hsub

/-- The scaled poles are analytic on the base points of the prepared cell. -/
theorem weightedPole_analytic (E : PreparedPoleBand f F j i earlier)
    (c : OpenStratifiedClockCell E.preparation) (α : ℚ) (k : Fin (F.degree j.val)) :
    AnalyticOn ℝ (weightedPole E c α k) (preparedCellBase E c) := by
  intro v hv
  let Q := E.preparation.prepared c.val
  let S := preparedCellBase E c
  have hmaps : Set.MapsTo (Fin.init : Space (a + 1) → Space a) S
      (Hilbert16.Preparation.parameterBase (E.preparation.cell c.val)) := fun w hw => ⟨_, hw.1⟩
  have hinit_at : AnalyticAt ℝ (Fin.init : Space (a + 1) → Space a) v := by
    apply AnalyticAt.pi
    intro l
    exact (ContinuousLinearMap.proj (Fin.castSucc l) : Space (a + 1) →L[ℝ] ℝ).analyticAt v
  have hc_an := Q.centerAnalytic (Fin.init v) (hmaps hv)
  have hc_comp : AnalyticWithinAt ℝ (fun w => Q.center (Fin.init w)) S v :=
    hc_an.comp hinit_at.analyticWithinAt hmaps
  have hlast : AnalyticAt ℝ (fun w : Space (a + 1) => w (Fin.last a)) v :=
    (ContinuousLinearMap.proj (Fin.last a) : Space (a + 1) →L[ℝ] ℝ).analyticAt v
  have hside : AnalyticWithinAt ℝ (fun w => Q.side * w (Fin.last a)) S v :=
    analyticWithinAt_const.mul hlast.analyticWithinAt
  have hlast_coord : AnalyticWithinAt ℝ (fun w => Q.center (Fin.init w) + Q.side * w (Fin.last a)) S v :=
    hc_comp.add hside
  have hψ_an : AnalyticWithinAt ℝ (previousClockBase Q.center Q.side) S v := by
    rw [analyticWithinAt_pi_iff]
    intro m
    refine Fin.lastCases ?_ (fun l => ?_) m
    · have heq : (fun w => previousClockBase Q.center Q.side w (Fin.last a)) =
          (fun w => Q.center (Fin.init w) + Q.side * w (Fin.last a)) := by
        ext w
        simp only [previousClockBase, Fin.snoc_last]
      rw [heq]
      exact hlast_coord
    · have hl : AnalyticAt ℝ (fun w : Space (a + 1) => w (Fin.castSucc l)) v :=
        (ContinuousLinearMap.proj (Fin.castSucc l) : Space (a + 1) →L[ℝ] ℝ).analyticAt v
      have heq : (fun w => previousClockBase Q.center Q.side w (Fin.castSucc l)) =
          (fun w => w (Fin.castSucc l)) := by
        ext w
        simp only [previousClockBase, Fin.snoc_castSucc, Fin.init]
      rw [heq]
      exact hl.analyticWithinAt
  have hψ_maps : Set.MapsTo (previousClockBase Q.center Q.side) S (F.base j.val) :=
    fun w hw => preparedCell_subset_band E c hw.1
  have hdisp := poleBandDisplacement_analytic F j i k
  have hnum : AnalyticWithinAt ℝ (fun w => poleBandDisplacement F j i k (previousClockBase Q.center Q.side w)) S v :=
    (hdisp _ (hψ_maps hv)).comp hψ_an hψ_maps
  have hrpow_at : AnalyticAt ℝ (fun w => Real.rpow (w (Fin.last a)) (α : ℝ)) v :=
    (real_rpow_analyticAt hv.2 (α : ℝ)).comp_of_eq hlast rfl
  have hden_at : AnalyticAt ℝ (fun w => ((weightScale α w : ℝ) : ℂ)) v :=
    (Complex.ofRealCLM.analyticAt _).comp hrpow_at
  have hden_ne : (weightScale α v : ℂ) ≠ 0 := by
    have hpos : 0 < weightScale α v := Real.rpow_pos_of_pos hv.2 _
    exact_mod_cast hpos.ne'
  have hdiv := hnum.div hden_at.analyticWithinAt hden_ne
  exact hdiv

end Hilbert16.ResonantRedo
