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
import Hilbert16.MixedLayers.FastMeroFibers
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastCompositionLargeSlope
import Hilbert16.MixedLayers.Pending.FastFiberOneInvLargeSlope
import Hilbert16.MixedLayers.Pending.FastFiberOneLargeSlope
import Hilbert16.MixedLayers.Pending.FastFiberStage
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.SnormCongr
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/-- On the fast indices of degree at most `D`, a reduced divisor `Δ_μ - (m - 1)(c - z')` of order `m ≥ 2`
has norm at least one, once the slope satisfies `2 Λ D ≤ ‖c‖`, `‖c‖ ≥ 4` and `‖z'‖ ≤ ‖c‖ / 4`. -/
private theorem reduced_divisor_norm_ge_one (S : MixedSpec) {m : ℕ} (hm : 2 ≤ m)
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

/-- Division by a divisor of norm at least one does not increase the norm. -/
private theorem norm_div_le_of_one_le {a d : ℂ} (hd : 1 ≤ ‖d‖) : ‖a / d‖ ≤ ‖a‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) hd

/-- The output fiber of order `j + 1 ≥ 2` is the linear fiber times the reduced fiber, and the reduced
fiber is the balanced product of the reciprocal of the linear fiber with the substitution coefficient,
divided by a divisor of norm at least one on `T`. On a lower set `T` the norm is submultiplicative. -/
private theorem fiber_succ_le_product (S : MixedSpec) {T : Set (Fin (S.left.count + S.right.count) → ℕ)}
    (hT : IsLowerSet T) (w : ℝ≥0) {j : ℕ} (hj : 1 ≤ j) (η : ComplexSpace S.ordinaryDimension)
    (c z' : ℂ)
    (hdiv : ∀ μ ∈ T, 1 ≤ ‖(mixedChartImbalance S μ : ℂ) - (((j + 1 : ℕ) : ℂ) - 1) * (c - z')‖) :
    snorm T w (ser fun κ => fastFiber S (j + 1) κ (c, z', η)) ≤
      snorm T w (ser fun κ => fastFiberOne S κ (c, z', η)) *
        (snorm T w (ser fun κ => mixedCoefficientAnalytic (fun z => z⁻¹)
            (fun κ' => fastFiberOne S κ' (c, z', η)) κ) *
          snorm T w (ser fun ν => mixedFiberComposition S (mixedChartField S η)
            (fun κ => fastGraph S κ (c, z', η))
            (fun l κ => if l < j + 1 then fastFiber S l κ (c, z', η) else 0) (j + 1) ν)) := by
  let a : (Fin (S.left.count + S.right.count) → ℕ) → ℂ := fun κ => fastFiberOne S κ (c, z', η)
  let inv : (Fin (S.left.count + S.right.count) → ℕ) → ℂ := fun κ =>
    mixedCoefficientAnalytic (fun z => z⁻¹) (fun κ' => fastFiberOne S κ' (c, z', η)) κ
  let comp : (Fin (S.left.count + S.right.count) → ℕ) → ℂ := fun ν =>
    mixedFiberComposition S (mixedChartField S η) (fun κ => fastGraph S κ (c, z', η))
      (fun l κ => if l < j + 1 then fastFiber S l κ (c, z', η) else 0) (j + 1) ν
  let b : (Fin (S.left.count + S.right.count) → ℕ) → ℂ := fun ν =>
    fastReducedStep S (j + 1) (fastFiberStage S j) ν (c, z', η)
  have hj0 : j ≠ 0 := by omega
  -- the order-`(j+1)` fiber is the product of the linear fiber and the reduced fiber
  have hfib : snorm T w (ser fun κ => fastFiber S (j + 1) κ (c, z', η)) =
      snorm T w (ser a * ser b) := by
    refine snorm_congr fun κ _ => ?_
    have h1 : fastFiber S (j + 1) κ (c, z', η) = mixedCoefficientProduct a b κ := by
      simp [fastFiber, fastFiberStage, hj0, a, b]
    rw [cf_ser, h1, mixedCoefficientProduct_eq_cf]
  -- the reduced fiber, with the lower fibers read from the stage `j`
  have hbcoef : ∀ ν, b ν = mixedCoefficientProduct inv comp ν /
      ((mixedChartImbalance S ν : ℂ) - (((j + 1 : ℕ) : ℂ) - 1) * (c - z')) := by
    have hcf : (fun k κ => if k < j + 1 then fastFiberStage S j k κ (c, z', η) else 0) =
        (fun l κ => if l < j + 1 then fastFiber S l κ (c, z', η) else 0) := by
      funext k κ
      by_cases hk : k < j + 1
      · simp [hk, fastFiberStage_eq S (show k ≤ j by omega)]
      · simp [hk]
    intro ν
    simp only [b, inv, comp, fastReducedStep]
    rw [hcf]
  have hbnd : snorm T w (ser b) ≤ snorm T w (ser fun ν => mixedCoefficientProduct inv comp ν) := by
    have h := snorm_le_of_coeff_le (T := T) (w := w) (s := ser b)
      (t := ser fun ν => mixedCoefficientProduct inv comp ν) (K := 1) (fun μ hμ => by
        rw [cf_ser, cf_ser, hbcoef μ]
        simp only [NNReal.coe_one, one_mul]
        exact norm_div_le_of_one_le (hdiv μ hμ))
    simpa using h
  have hnum : snorm T w (ser fun ν => mixedCoefficientProduct inv comp ν) ≤
      snorm T w (ser inv) * snorm T w (ser comp) := by
    have e : snorm T w (ser fun ν => mixedCoefficientProduct inv comp ν) =
        snorm T w (ser inv * ser comp) :=
      snorm_congr fun μ _ => by rw [cf_ser, mixedCoefficientProduct_eq_cf]
    rw [e]
    exact snorm_mul_le hT w _ _
  calc snorm T w (ser fun κ => fastFiber S (j + 1) κ (c, z', η))
      = snorm T w (ser a * ser b) := hfib
    _ ≤ snorm T w (ser a) * snorm T w (ser b) := snorm_mul_le hT w _ _
    _ ≤ snorm T w (ser a) * snorm T w (ser fun ν => mixedCoefficientProduct inv comp ν) :=
        mul_le_mul' le_rfl hbnd
    _ ≤ snorm T w (ser a) * (snorm T w (ser inv) * snorm T w (ser comp)) :=
        mul_le_mul' le_rfl hnum

/-- At a large complex slope an output fiber has a weighted bound on the fast indices of bounded degree, uniformly for
the scalar slot in a disk of radius a quarter of the slope; the slope threshold does not depend on the order.
Source: `08-mixed.tex:878–927,1094–1118`. -/
theorem fastFiber_snorm_le_of_large_slope_uniform (S : MixedSpec) (h : S.damped = true) (w : ℝ≥0)
    (hw : 4 * (w : ℝ) ≤ S.profileRadius) :
    ∃ L : ℝ, ∀ k : ℕ, ∃ C : ℝ, ∀ η : ComplexSpace S.ordinaryDimension,
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      ∀ (c z' : ℂ) (D : ℕ), 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L ≤ ‖c‖ → ‖z'‖ ≤ ‖c‖ / 4 →
        snorm (degLE Set.univ D) w (ser fun κ => fastFiber S k κ (c, z', η)) ≤ ENNReal.ofReal C := by
  -- Proof outline. Fix one slope threshold `L` above the thresholds of the three large-slope producers
  -- and `4`. By induction on `j`, for a bound `B` depending only on `S, w, j`, every fiber of order at most
  -- `j` is bounded by `B` on `degLE univ D`. The order-`(j+1)` fiber is bounded by the product of the linear
  -- fiber, the reciprocal of the linear fiber and the substitution coefficient; the latter is bounded by the
  -- composition producer with the lower bound `B`. The divisor has norm at least one, so the reduced fiber is
  -- no larger than the product of its numerator.
  obtain ⟨L₁, C₁, h₁⟩ := fastFiberOne_snorm_le_of_large_slope S h w hw
  obtain ⟨Linv, Cinv, hinv⟩ := fastFiberOne_inv_snorm_le_of_large_slope S h w hw
  obtain ⟨Lcomp, hcomp⟩ := snorm_fiberComposition_le_of_large_slope S h w hw
  obtain ⟨L, hL₁, hLinv, hLcomp, hL4⟩ : ∃ L : ℝ, L₁ ≤ L ∧ Linv ≤ L ∧ Lcomp ≤ L ∧ 4 ≤ L :=
    ⟨max (max L₁ Linv) (max Lcomp 4), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have key : ∀ j : ℕ, ∃ B : ℝ≥0, ∀ l, l ≤ j → ∀ η : ComplexSpace S.ordinaryDimension,
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      ∀ (c z' : ℂ) (D : ℕ), 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L ≤ ‖c‖ → ‖z'‖ ≤ ‖c‖ / 4 →
        snorm (degLE Set.univ D) w (ser fun κ => fastFiber S l κ (c, z', η)) ≤ (B : ℝ≥0∞) := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, fun l hl η _ c z' D _ _ _ => ?_⟩
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl
      have e : (fun κ => fastFiber S 0 κ (c, z', η)) = fun _ => (0 : ℂ) := by
        funext κ
        simp [fastFiber, fastFiberStage]
      rw [e, snorm_ser_zero]
      exact zero_le
    | succ j ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨Bnew, hnew⟩ : ∃ Bnew : ℝ≥0, ∀ η : ComplexSpace S.ordinaryDimension,
          ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
          ∀ (c z' : ℂ) (D : ℕ), 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L ≤ ‖c‖ → ‖z'‖ ≤ ‖c‖ / 4 →
            snorm (degLE Set.univ D) w (ser fun κ => fastFiber S (j + 1) κ (c, z', η)) ≤ (Bnew : ℝ≥0∞) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · refine ⟨C₁.toNNReal, fun η hη c z' D hD hLc _ => ?_⟩
          have e : (fun κ => fastFiber S (0 + 1) κ (c, z', η)) =
              fun κ => fastFiberOne S κ (c, z', η) := by
            funext κ
            rw [show (0 : ℕ) + 1 = 1 from rfl, fastFiber_one (S := S)]
          rw [e]
          exact h₁ η hη c z' D hD (le_trans hL₁ hLc)
        · obtain ⟨Q, hQ⟩ := hcomp (j + 1) B
          refine ⟨C₁.toNNReal * (Cinv.toNNReal * Q), fun η hη c z' D hD hLc hz => ?_⟩
          have hc4 : 4 ≤ ‖c‖ := le_trans hL4 hLc
          have hdiv : ∀ μ ∈ degLE Set.univ D,
              1 ≤ ‖(mixedChartImbalance S μ : ℂ) - (((j + 1 : ℕ) : ℂ) - 1) * (c - z')‖ :=
            fun μ hμ => reduced_divisor_norm_ge_one S (m := j + 1) (by omega) μ hμ.2 hD hz hc4
          have hfiber := fiber_succ_le_product S (isLowerSet_degLE isLowerSet_univ D) w hj η c z' hdiv
          have hA := h₁ η hη c z' D hD (le_trans hL₁ hLc)
          have hI := hinv η hη c z' D hD (le_trans hLinv hLc)
          have hC := hQ η hη c z' D hD (le_trans hLcomp hLc) (fun k hk1 hk2 =>
            hB k (by omega) η hη c z' D hD hLc hz)
          refine hfiber.trans ?_
          calc _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal Cinv * (Q : ℝ≥0∞)) :=
                mul_le_mul' hA (mul_le_mul' hI hC)
            _ = ((C₁.toNNReal * (Cinv.toNNReal * Q) : ℝ≥0) : ℝ≥0∞) := by
                rw [ENNReal.coe_mul, ENNReal.coe_mul]
                rfl
      refine ⟨max B Bnew, fun l hl η hη c z' D hD hLc hz => ?_⟩
      rcases Nat.lt_or_ge l (j + 1) with hlt | hge
      · exact (hB l (by omega) η hη c z' D hD hLc hz).trans
          (ENNReal.coe_le_coe.mpr (le_max_left _ _))
      · obtain rfl : l = j + 1 := by omega
        exact (hnew η hη c z' D hD hLc hz).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  refine ⟨L, fun k => ?_⟩
  obtain ⟨B, hB⟩ := key k
  refine ⟨(B : ℝ), fun η hη c z' D hD hLc hz => ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact hB k le_rfl η hη c z' D hD hLc hz

end Hilbert16.MixedLayers
