import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.Pending.FastFiberAnalytic
import Hilbert16.MixedLayers.Pending.FastFiberOneZero
import Hilbert16.MixedLayers.Pending.FastFiberStage
import Hilbert16.MixedLayers.Pending.FastFiberUniformLargeSlope
import Hilbert16.MixedLayers.Pending.FiberCompositionAnalytic
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
import Hilbert16.MixedLayers.Pending.InverseDerivAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
/-!
# Holomorphy of the output fibers in the scalar slot at a large slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- On the fast indices of degree at most `D`, a reduced divisor of order `m ≥ 2` has norm at least one on the
disk `‖z'‖ ≤ ‖c‖ / 4`, once `2 Λ D ≤ ‖c‖` and `4 ≤ ‖c‖`. -/
private theorem reduced_divisor_norm_ge_one_disk (S : MixedSpec) {m : ℕ} (hm : 2 ≤ m)
    (μ : MixedFastIndex S) {c z' : ℂ} {D : ℕ} (hμ : additiveFastDegree μ ≤ D)
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖) (hz : ‖z'‖ ≤ ‖c‖ / 4) (hc : 4 ≤ ‖c‖) :
    1 ≤ ‖(mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (c - z')‖ := by
  -- the imbalance is at most `‖c‖ / 2` on the indices of degree at most `D`
  have hΔ : ‖(mixedChartImbalance S μ : ℂ)‖ ≤ ‖c‖ / 2 := by
    have h1 : ‖(mixedChartImbalance S μ : ℂ)‖ ≤
        (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := norm_imbW_le_degree S μ
    have h2 : (additiveFastDegree μ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hμ
    have h3 : (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) ≤
        (fastImbalanceSize S : ℝ) * (D : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
    linarith
  -- the slot difference has norm at least `3 ‖c‖ / 4`
  have hcz : 3 / 4 * ‖c‖ ≤ ‖c - z'‖ := by
    have := norm_sub_norm_le c z'
    linarith
  have hk : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hnorm_coeff : ‖(m : ℂ) - 1‖ = (m : ℝ) - 1 := by
    have e : (m : ℂ) - 1 = (((m : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hprod : 3 / 4 * ‖c‖ ≤ ‖((m : ℂ) - 1) * (c - z')‖ := by
    rw [norm_mul, hnorm_coeff]
    nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (c - z'))]
  -- reverse triangle inequality for the divisor
  have htri := norm_sub_norm_le (((m : ℂ) - 1) * (c - z')) (mixedChartImbalance S μ : ℂ)
  rw [norm_sub_rev (((m : ℂ) - 1) * (c - z')) (mixedChartImbalance S μ : ℂ)] at htri
  linarith

/-- Degree is monotone along the coefficientwise order on fast indices. -/
private theorem additiveFastDegree_le_of_le_disk {n : ℕ} {ν κ : Fin n → ℕ} (h : ν ≤ κ) :
    additiveFastDegree ν ≤ additiveFastDegree κ := by
  unfold additiveFastDegree
  exact Finset.sum_le_sum fun i _ => h i

/-- The normalized linear output fiber does not depend on the scalar slot, so it is analytic in it. -/
private theorem analyticOn_fastFiberOne_scalar (S : MixedSpec) (μ : MixedFastIndex S) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => fastFiberOne S μ (c, z, η)) U := by
  have e : (fun z : ℂ => fastFiberOne S μ (c, z, η)) = fun _ => fastFiberOne S μ (c, 0, η) := rfl
  rw [e]
  exact analyticOnNhd_const

/-- The output graph does not depend on the scalar slot, so it is analytic in it. -/
private theorem analyticOn_fastGraph_scalar (S : MixedSpec) (μ : MixedFastIndex S) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => fastGraph S μ (c, z, η)) U := by
  have e : (fun z : ℂ => fastGraph S μ (c, z, η)) = fun _ => fastGraph S μ (c, 0, η) := rfl
  rw [e]
  exact analyticOnNhd_const

/-- The reduced fiber of order `n + 1` is a coefficient product divided by the divisor
`Δ_ν - n (c - z)`, with the lower fibers of order at most `n`. -/
private theorem fastReducedFiber_succ_apply (S : MixedSpec) (n : ℕ) (ν : MixedFastIndex S) (c z : ℂ)
    (η : ComplexSpace S.ordinaryDimension) :
    fastReducedFiber S (n + 1) ν (c, z, η) =
      mixedCoefficientProduct
          (fun ν' => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
            (fun κ' => fastFiberOne S κ' (c, z, η)) ν')
          (fun ν' => mixedFiberComposition S (mixedChartField S η) (fun κ' => fastGraph S κ' (c, z, η))
            (fun k κ' => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0) (n + 1) ν') ν /
        ((mixedChartImbalance S ν : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) * (c - z)) := rfl

/-- Strong induction on the order. The output fiber of order `m` at a fast index of degree at most `D` is
analytic in the scalar slot on the disk of radius `‖c‖ / 4`. -/
private theorem analyticOn_fastFiber_scalar_disk (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (D : ℕ)
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖) (hc : 4 ≤ ‖c‖) (m : ℕ) :
    ∀ κ : MixedFastIndex S, additiveFastDegree κ ≤ D →
      AnalyticOnNhd ℂ (fun z : ℂ => fastFiber S m κ (c, z, η)) (Metric.ball 0 (‖c‖ / 4)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro κ hκ
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · have e : (fun z : ℂ => fastFiber S 0 κ (c, z, η)) = fun _ => (0 : ℂ) := by
          funext z
          simp [fastFiber, fastFiberStage]
        rw [e]
        exact analyticOnNhd_const
      · rw [fastFiber_one (S := S)]
        exact analyticOn_fastFiberOne_scalar S κ c η _
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hn : n ≠ 0 := by omega
      -- the output fiber is the linear fiber times the reduced fiber
      have hfac : ∀ z : ℂ, fastFiber S (n + 1) κ (c, z, η) =
          mixedCoefficientProduct (fun ν => fastFiberOne S ν (c, z, η))
            (fun ν => fastReducedFiber S (n + 1) ν (c, z, η)) κ := by
        intro z
        simp [fastFiber, fastFiberStage, fastReducedFiber, hn]
      have hfun : (fun z : ℂ => fastFiber S (n + 1) κ (c, z, η)) =
          fun z : ℂ => mixedCoefficientProduct (fun ν => fastFiberOne S ν (c, z, η))
            (fun ν => fastReducedFiber S (n + 1) ν (c, z, η)) κ := funext hfac
      rw [hfun]
      apply analyticOnNhd_mixedCoefficientProduct
        (a := fun ν z => fastFiberOne S ν (c, z, η))
        (b := fun ν z => fastReducedFiber S (n + 1) ν (c, z, η))
      · intro ν _
        exact analyticOn_fastFiberOne_scalar S ν c η _
      · intro ν hν
        have hdeg : additiveFastDegree ν ≤ D := le_trans (additiveFastDegree_le_of_le_disk hν) hκ
        -- the numerator of the reduced fiber
        have hnum : AnalyticOnNhd ℂ (fun z : ℂ =>
            mixedCoefficientProduct
              (fun ν' => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
                (fun κ' => fastFiberOne S κ' (c, z, η)) ν')
              (fun ν' => mixedFiberComposition S (mixedChartField S η)
                (fun κ' => fastGraph S κ' (c, z, η))
                (fun k κ' => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0) (n + 1) ν')
              ν) (Metric.ball 0 (‖c‖ / 4)) := by
          apply analyticOnNhd_mixedCoefficientProduct
            (a := fun ν' z => mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
              (fun κ' => fastFiberOne S κ' (c, z, η)) ν')
            (b := fun ν' z => mixedFiberComposition S (mixedChartField S η)
              (fun κ' => fastGraph S κ' (c, z, η))
              (fun k κ' => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0) (n + 1) ν')
          · intro ν' _
            have hg : AnalyticOnNhd ℂ (fun z : ℂ => fastFiberOne S 0 (c, z, η))
                (Metric.ball 0 (‖c‖ / 4)) :=
              analyticOn_fastFiberOne_scalar S 0 c η _
            have hg0 : ∀ z ∈ Metric.ball (0 : ℂ) (‖c‖ / 4), fastFiberOne S 0 (c, z, η) ≠ 0 := by
              intro z _
              rw [fastFiberOne_zero S (c, z, η)]
              exact one_ne_zero
            exact analyticOnNhd_mixedCoefficientAnalytic (fun w : ℂ => w⁻¹)
              (a := fun κ' z => fastFiberOne S κ' (c, z, η))
              (fun κ' _ => analyticOn_fastFiberOne_scalar S κ' c η _)
              (fun j => analyticOnNhd_iteratedDeriv_inv hg hg0 j)
          · intro ν' hν'
            refine analyticOnNhd_mixedFiberComposition S (U := Metric.ball 0 (‖c‖ / 4))
              (F := fun _ => mixedChartField S η) (φ := fun z κ' => fastGraph S κ' (c, z, η))
              (t := fun z k κ' => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0)
              (m := n + 1) (μ := ν') ?_ ?_ ?_
            · intro κ' _ j
              show AnalyticOnNhd ℂ (fun _ : ℂ => iteratedDeriv j (mixedChartField S η κ') 0)
                (Metric.ball 0 (‖c‖ / 4))
              exact analyticOnNhd_const
            · intro κ' _
              exact analyticOn_fastGraph_scalar S κ' c η _
            · intro k hk1 hkm κ' hκ'
              show AnalyticOnNhd ℂ
                (fun z : ℂ => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0)
                (Metric.ball 0 (‖c‖ / 4))
              have hκdeg : additiveFastDegree κ' ≤ D :=
                le_trans (additiveFastDegree_le_of_le_disk (le_trans hκ' (le_trans hν' hν))) hκ
              by_cases hk : k < n + 1
              · have hkn : k ≤ n := by omega
                have hfun' : (fun z : ℂ => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0) =
                    fun z : ℂ => fastFiber S k κ' (c, z, η) := by
                  funext z
                  simp only [hk, ↓reduceIte]
                  rw [congrFun (congrFun (fastFiberStage_eq S hkn) κ') (c, z, η)]
                rw [hfun']
                exact ih k (by omega) κ' hκdeg
              · have hfun' : (fun z : ℂ => if k < n + 1 then fastFiberStage S n k κ' (c, z, η) else 0) =
                    fun _ : ℂ => (0 : ℂ) := by
                  funext z
                  simp only [hk, ↓reduceIte]
                rw [hfun']
                exact analyticOnNhd_const
        -- the denominator is analytic and does not vanish on the disk
        have hden : AnalyticOnNhd ℂ
            (fun z : ℂ => (mixedChartImbalance S ν : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) * (c - z))
            (Metric.ball 0 (‖c‖ / 4)) := by
          intro z _
          exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
        have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) (‖c‖ / 4),
            (mixedChartImbalance S ν : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) * (c - z) ≠ 0 := by
          intro z hz
          have hzn : ‖z‖ ≤ ‖c‖ / 4 := by
            rw [mem_ball_zero_iff] at hz
            exact hz.le
          have h1 := reduced_divisor_norm_ge_one_disk S (m := n + 1) (by omega) ν hdeg hD hzn hc
          intro h0
          rw [h0, norm_zero] at h1
          linarith
        have hfin := hnum.div hden hden_ne
        simpa only [fastReducedFiber_succ_apply] using hfin

/-- At a large complex slope the output fibers are holomorphic in the scalar slot on the disk of radius a quarter of
the slope, at every fast index of degree at most `D`. Source: `08-mixed.tex:918–927,1094–1118`. -/
theorem fastFiber_differentiableOn_large_slope (S : MixedSpec) (h : S.damped = true) :
    ∃ L0 : ℝ, ∀ (m : ℕ) (κ : MixedFastIndex S) (c : ℂ) (D : ℕ) (η : ComplexSpace S.ordinaryDimension),
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L0 ≤ ‖c‖ → additiveFastDegree κ ≤ D →
      DifferentiableOn ℂ (fun z : ℂ => fastFiber S m κ (c, z, η)) (Metric.ball 0 (‖c‖ / 4)) := by
  refine ⟨4, fun m κ c D η _ hD hL hκ => ?_⟩
  exact (analyticOn_fastFiber_scalar_disk S c η D hD hL m κ hκ).differentiableOn

end Hilbert16.MixedLayers
