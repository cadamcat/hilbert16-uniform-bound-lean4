import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.SegmentTaylor
/-!
# Full jets bounded by the jets of the first partial derivatives

The derivative of a scalar function on `Space n` is the sum of its partial
derivatives times the coordinate projections, so one more full jet is
bounded by the sum of the full jets of the first partials.
-/

noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `norm_iteratedFDeriv_fderiv` turns the left side into
`‖iteratedFDeriv ℝ j (fderiv ℝ h) a‖`. Near `a`, `fderiv ℝ h y = ∑ i, (ambientJet [i] h y) •
ContinuousLinearMap.proj i` (expand `v = ∑ i, v i • Pi.single i 1`; `ambientJet [i] h y =
fderiv ℝ h y (Pi.single i 1)` by definition). Use `iteratedFDeriv_sum_apply` and the smul-by-
constant rule (`iteratedFDeriv_smul_const_apply` or `norm_iteratedFDeriv_smul_le` with a constant
second factor), `‖ContinuousLinearMap.proj i‖ ≤ 1`, and analyticity of each partial
(`EliminationCharts.analyticAt_ambientJet`) for the `ContDiffAt` side conditions; the identity
holds on a neighbourhood, so pass through `Filter.EventuallyEq.iteratedFDeriv`. -/
theorem norm_iteratedFDeriv_succ_le_partials {n : ℕ} {h : Space n → ℝ} {a : Space n}
    (hh : AnalyticAt ℝ h a) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j + 1) h a‖ ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ j (ambientJet [i] h) a‖ := by
  have hproj (i : Fin n) : ‖(ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa using norm_le_pi_norm x i
  have hrepr (y : Space n) :
      fderiv ℝ h y = ∑ i : Fin n, (ambientJet [i] h y) • ContinuousLinearMap.proj i := by
    ext v
    have hv : (∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Space n)) = v := by
      calc
        _ = ∑ i : Fin n, Pi.single i (v i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ext k
          by_cases hk : k = i <;> simp [hk, smul_eq_mul]
        _ = v := by rw [Finset.univ_sum_single]
    simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ambientJet, smul_eq_mul]
    calc
      fderiv ℝ h y v = fderiv ℝ h y (∑ i : Fin n, v i • Pi.single i (1 : ℝ)) := by
        rw [hv]
      _ = ∑ i : Fin n, v i • fderiv ℝ h y (Pi.single i (1 : ℝ)) := by
        rw [map_sum]
        simp only [map_smul]
      _ = ∑ i : Fin n, fderiv ℝ h y (Pi.single i (1 : ℝ)) * v i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_eq_mul, mul_comm]
  have hterm (i : Fin n) :
      ‖iteratedFDeriv ℝ j (fun y => (ambientJet [i] h y) •
        (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a‖ ≤
      ‖iteratedFDeriv ℝ j (ambientJet [i] h) a‖ := by
    let L : ℝ →L[ℝ] (Space n →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)
    have hL : ‖L‖ ≤ 1 := by
      calc
        ‖L‖ ≤ ‖ContinuousLinearMap.proj i‖ := by
          apply L.opNorm_le_bound (norm_nonneg _)
          intro c
          change ‖c • ContinuousLinearMap.proj i‖ ≤
            ‖ContinuousLinearMap.proj i‖ * ‖c‖
          rw [norm_smul]
          exact le_of_eq (mul_comm _ _)
        _ ≤ 1 := hproj i
    have hfun : (fun y => (ambientJet [i] h y) •
        (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) =
        L ∘ (fun y => ambientJet [i] h y) := by
      funext y
      simp [L]
    have hiter : iteratedFDeriv ℝ j
        (fun y => (ambientJet [i] h y) •
          (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (ambientJet [i] h) a) := by
      rw [hfun]
      exact L.iteratedFDeriv_comp_left
        (Hilbert16.EliminationCharts.analyticAt_ambientJet hh [i]).contDiffAt le_top
    calc
      _ = ‖L.compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (ambientJet [i] h) a)‖ := congrArg norm hiter
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (ambientJet [i] h) a‖ :=
        L.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ j (ambientJet [i] h) a‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ = _ := one_mul _
  have hsum :
      iteratedFDeriv ℝ j
        (fun y => ∑ i : Fin n, (ambientJet [i] h y) •
          (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a =
      ∑ i : Fin n, iteratedFDeriv ℝ j
        (fun y => (ambientJet [i] h y) •
          (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a := by
    simpa using iteratedFDeriv_fun_sum_apply
      (u := Finset.univ) (n := j) (x := a)
      (f := fun i y => (ambientJet [i] h y) •
        (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ))
      (fun i hi =>
        (Hilbert16.EliminationCharts.analyticAt_ambientJet hh [i]).contDiffAt.smul_const _)
  calc
    ‖iteratedFDeriv ℝ (j + 1) h a‖ = ‖iteratedFDeriv ℝ j (fderiv ℝ h) a‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
    _ = ‖iteratedFDeriv ℝ j
        (fun y => ∑ i : Fin n, (ambientJet [i] h y) •
          (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a‖ := by
      rw [funext hrepr]
    _ = ‖∑ i : Fin n, iteratedFDeriv ℝ j
        (fun y => (ambientJet [i] h y) •
          (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a‖ := by
      rw [hsum]
    _ ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ j
        (fun y => (ambientJet [i] h y) •
          (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ)) a‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ j (ambientJet [i] h) a‖ :=
      Finset.sum_le_sum fun i _ => hterm i

end Hilbert16.EliminationCenterPackages
