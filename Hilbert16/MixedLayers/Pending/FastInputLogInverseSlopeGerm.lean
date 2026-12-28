import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastInputInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastInputLargeSlope
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ENNReal NNReal

private theorem inverseSlope_norm_of_ennreal_bound {a : ℂ} {w ε : ℝ≥0} {k : ℕ}
    (hw : 0 < w)
    (hle : (‖a‖₊ : ℝ≥0∞) * (w : ℝ≥0∞) ^ k ≤ (ε : ℝ≥0∞)) :
    ‖a‖ ≤ (ε : ℝ) * ((w : ℝ)⁻¹) ^ k := by
  have h1 : ‖a‖₊ * w ^ k ≤ ε := by exact_mod_cast hle
  have h2 : ‖a‖ * (w : ℝ) ^ k ≤ ε := by exact_mod_cast h1
  have hwk : 0 < (w : ℝ) ^ k := pow_pos (by exact_mod_cast hw) _
  calc
    ‖a‖ ≤ (ε : ℝ) / (w : ℝ) ^ k := (le_div_iff₀ hwk).2 h2
    _ = (ε : ℝ) * ((w : ℝ)⁻¹) ^ k := by rw [div_eq_mul_inv, inv_pow]

private theorem inverseSlope_real_of_ennreal_weighted_bound {a : ℂ} {w r ε : ℝ≥0}
    {k m : ℕ}
    (hle : (‖a‖₊ : ℝ≥0∞) * (w : ℝ≥0∞) ^ k * (r : ℝ≥0∞) ^ m ≤
      (ε : ℝ≥0∞)) :
    ‖a‖ * (w : ℝ) ^ k * (r : ℝ) ^ m ≤ (ε : ℝ) := by
  have h1 : ‖a‖₊ * w ^ k * r ^ m ≤ ε := by exact_mod_cast hle
  exact_mod_cast h1

private theorem inverseSlope_fastInputCoeff_succ_norm_le {S : MixedSpec}
    (x : MixedChartParameter S) (μ : MixedFastIndex S) (m : ℕ) :
    ‖fastInputCoeff S x.1 x.2.2 μ (m + 1)‖ ≤
      ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ‖ := by
  rw [cf_derivative_inputSer, norm_mul]
  have hm : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  nlinarith [norm_nonneg (fastInputCoeff S x.1 x.2.2 μ (m + 1))]

/-- Each fixed fast coefficient of the input logarithm, read in the inverse slope, extends analytically
across zero jointly with the state and the field parameters, on a disk of radius proportional to the
reciprocal of its fast degree. Source: `08-mixed.tex:836–850,1073–1137`. -/
theorem fastInputLog_inverseSlope_germ (S : MixedSpec) (h : S.damped = true) {rv reta c : ℝ}
    (hrv : rv ≤ S.stateRadius / 16) (hreta : reta ≤ S.parameterRadius) (hc : 0 < c)
    (hcK : c * (2 * (fastImbalanceSize S : ℝ) +
      32 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1) /
        S.stateRadius) ≤ 1)
    (ν : MixedFastIndex S) :
    ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta →
          g (z, y) = fastInputLog S ν ((z⁻¹, 0, y.2), y.1) := by
  classical
  let D : ℕ := additiveFastDegree ν
  let T : Set (MixedFastIndex S) := degLE Set.univ D
  let w : ℝ≥0 := (S.profileRadius / 4).toNNReal
  let r : ℝ≥0 := (S.stateRadius / 8).toNNReal
  let A : ℝ := (imbalanceGap (mixedRoomData S))⁻¹ *
    (2 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
      (2 / S.stateRadius + 1))
  let ε : ℝ≥0 := A.toNNReal
  let C : ℝ := ((w : ℝ)⁻¹) ^ D * (A + (r : ℝ) + 1)
  let ρ : ℝ := S.stateRadius / 8
  let I : ℝ := (fastImbalanceSize S : ℝ)
  let M : ℝ := 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
    (2 / S.stateRadius + 1) / S.stateRadius
  have hcenter : S.stateCenter = 0 := S.damped_center h
  have hprofile : 0 < S.profileRadius := S.profileRadius_positive
  have hstateRadius : 0 < S.stateRadius := S.stateRadius_positive
  have hfieldBound : 0 < S.field.bound := S.field.bound_positive
  have hwco : (w : ℝ) = S.profileRadius / 4 := by
    dsimp [w]
    exact Real.coe_toNNReal _ (by positivity)
  have hrco : (r : ℝ) = ρ := by
    dsimp [r, ρ]
    exact Real.coe_toNNReal _ (by positivity)
  have hwpos : 0 < w := by
    have hp : (0 : ℝ) < (w : ℝ) := by rw [hwco]; positivity
    exact_mod_cast hp
  have hrpos : 0 < r := by
    have hp : (0 : ℝ) < (r : ℝ) := by rw [hrco]; dsimp [ρ]; positivity
    exact_mod_cast hp
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hw : 4 * (w : ℝ) ≤ S.profileRadius := by rw [hwco]; linarith
  have hA0 : 0 ≤ A := by
    have hgap : 0 < imbalanceGap (mixedRoomData S) := imbalanceGap_pos _
    dsimp [A]
    positivity
  have hεco : (ε : ℝ) = A := by
    dsimp [ε]
    exact Real.coe_toNNReal _ hA0
  have hεof : ENNReal.ofReal A = (ε : ℝ≥0∞) := by
    rw [← hεco]
    exact ENNReal.ofReal_coe_nnreal
  have hWInv : 0 ≤ ((w : ℝ)⁻¹) ^ D := by positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hCA : A * ((w : ℝ)⁻¹) ^ D ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hA0 hWInv]
  have hCr : (r : ℝ) * ((w : ℝ)⁻¹) ^ D ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (r : ℝ)) hWInv]
  have hI0 : 0 ≤ I := by dsimp [I]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hcΛ : 2 * c * I ≤ 1 := by
    have hcM : 0 ≤ c * M := mul_nonneg hc.le hM0
    dsimp [I, M] at hcK ⊢
    nlinarith
  have hthreshold : 2 * I + M ≤ 1 / c := by
    apply (le_div_iff₀ hc).2
    simpa [I, M, mul_comm, mul_left_comm, mul_assoc] using hcK
  have hDpos : 0 < (D : ℝ) + 1 := by positivity
  have hballRadius : 0 < c / ((D : ℝ) + 1) := by positivity
  have hInvBounds : ∀ z : ℂ,
      z ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) → z ≠ 0 →
        2 * I * (D : ℝ) ≤ ‖z⁻¹‖ ∧ M ≤ ‖z⁻¹‖ := by
    intro z hz hz0
    have hzNorm : ‖z‖ < c / ((D : ℝ) + 1) := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have hzNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hinv : (c / ((D : ℝ) + 1))⁻¹ < ‖z‖⁻¹ :=
      (inv_lt_inv₀ hballRadius hzNormPos).2 hzNorm
    have hinv' : ((D : ℝ) + 1) / c < ‖z⁻¹‖ := by
      calc
        ((D : ℝ) + 1) / c = (c / ((D : ℝ) + 1))⁻¹ := by
          field_simp [ne_of_gt hc, ne_of_gt hDpos]
        _ < ‖z‖⁻¹ := hinv
        _ = ‖z⁻¹‖ := (norm_inv z).symm
    have hscaled : ((D : ℝ) + 1) * (2 * I + M) ≤ ((D : ℝ) + 1) / c := by
      calc
        _ ≤ ((D : ℝ) + 1) * (1 / c) :=
          mul_le_mul_of_nonneg_left hthreshold (by positivity)
        _ = _ := by ring
    constructor
    · apply le_of_lt
      calc
        2 * I * (D : ℝ) ≤ ((D : ℝ) + 1) * (2 * I + M) := by
          have hDM : 0 ≤ (D : ℝ) * M := mul_nonneg (Nat.cast_nonneg D) hM0
          nlinarith [hI0, hM0, hDM]
        _ ≤ ((D : ℝ) + 1) / c := hscaled
        _ < ‖z⁻¹‖ := hinv'
    · apply le_of_lt
      calc
        M ≤ ((D : ℝ) + 1) * (2 * I + M) := by
          have hDM : 0 ≤ (D : ℝ) * M := mul_nonneg (Nat.cast_nonneg D) hM0
          nlinarith [hI0, hM0, hDM]
        _ ≤ ((D : ℝ) + 1) / c := hscaled
        _ < ‖z⁻¹‖ := hinv'
  let G : ℕ → (ℂ × FastEndpointOrdinaryPoint S) → ℂ := fun m =>
    Classical.choose
      (fastInputCoeff_inverseSlope_germ S h (rv := rv) (reta := reta) (c := c)
        hreta hc hcΛ ν m)
  have hGdata : ∀ m,
      AnalyticOnNhd ℂ (G m)
          (Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta →
            G m (z, y) = fastInputCoeff S z⁻¹ y.2 ν m := by
    intro m
    exact Classical.choose_spec
      (fastInputCoeff_inverseSlope_germ S h (rv := rv) (reta := reta) (c := c)
        hreta hc hcΛ ν m)
  have hνT : ν ∈ T := by
    dsimp [T, D]
    exact ⟨Set.mem_univ _, le_rfl⟩
  have hcoefBound : ∀ z y m,
      z ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta →
          ‖fastInputCoeff S z⁻¹ y.2 ν m‖ ≤ C * (ρ⁻¹) ^ m := by
    intro z y m hz hz0 hy
    have hη : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
      lt_of_lt_of_le hy.2 hreta
    have hthresholds := hInvBounds z hz hz0
    have hlarge := inputSer_norm_le_of_large_slope S h hη hw
      (c := z⁻¹) (D := D) hthresholds.1 hthresholds.2
    have hzeroCoeff :
        (‖fastInputCoeff S z⁻¹ y.2 ν 0‖₊ : ℝ≥0∞) *
            (w : ℝ≥0∞) ^ additiveFastDegree ν ≤ (ε : ℝ≥0∞) := by
      have hcoeff := coeff_le_snorm (degLE Set.univ D) w
        (PowerSeries.coeff 0 (inputSer S (z⁻¹, 0, y.2))) hνT
      rw [cf_inputSer] at hcoeff
      calc
        _ ≤ snorm (degLE Set.univ D) w
            (PowerSeries.coeff 0 (inputSer S (z⁻¹, 0, y.2))) := hcoeff
        _ ≤ ENNReal.ofReal A := hlarge.2.1
        _ = (ε : ℝ≥0∞) := hεof
    have hzeroNorm := inverseSlope_norm_of_ennreal_bound hwpos hzeroCoeff
    have hzeroReal :
        ‖fastInputCoeff S z⁻¹ y.2 ν 0‖ ≤ A * ((w : ℝ)⁻¹) ^ additiveFastDegree ν := by
      simpa [hεco] using hzeroNorm
    have hyNorm : ‖y.1‖ < S.stateRadius / 16 := by
      have hy0 : ‖y.1‖ < rv := by
        simpa [hcenter, sub_zero] using hy.1
      have hrvpos : 0 < rv := lt_of_le_of_lt (norm_nonneg y.1) hy0
      exact lt_of_lt_of_le hy0 hrv
    have hstateBound : ∀ k,
        ‖fastInputCoeff S z⁻¹ y.2 ν k‖ ≤ C * (ρ⁻¹) ^ k := by
      intro k
      cases k with
      | zero =>
          simpa using hzeroReal.trans (by
            dsimp [C]
            nlinarith [hCA])
      | succ m =>
          let x : MixedChartParameter S := (z⁻¹, 0, y.2)
          have hderivCoeff :
              (‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) ν‖₊ :
                  ℝ≥0∞) * (w : ℝ≥0∞) ^ additiveFastDegree ν *
                  (r : ℝ≥0∞) ^ m ≤ 1 := by
            have hcoeff := coeff_le_snorm (degLE Set.univ D) w
              (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) hνT
            calc
              _ ≤ snorm (degLE Set.univ D) w
                  (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) *
                    (r : ℝ≥0∞) ^ m :=
                mul_le_mul_of_nonneg_right hcoeff zero_le
              _ ≤ jnorm (degLE Set.univ D) w r
                  (PowerSeries.derivative (inputSer S x)) :=
                snorm_coeff_le_jnorm (degLE Set.univ D) w r
                  (PowerSeries.derivative (inputSer S x)) m
              _ ≤ 1 := hlarge.1
          have hsucc :
              ‖fastInputCoeff S z⁻¹ y.2 ν (m + 1)‖ ≤
                ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) ν‖ := by
            exact inverseSlope_fastInputCoeff_succ_norm_le x ν m
          have hsuccNN :
              ‖fastInputCoeff S z⁻¹ y.2 ν (m + 1)‖₊ ≤
                ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) ν‖₊ := by
            exact_mod_cast hsucc
          have hweightedNN :
              (‖fastInputCoeff S z⁻¹ y.2 ν (m + 1)‖₊ : ℝ≥0∞) *
                  (w : ℝ≥0∞) ^ additiveFastDegree ν * (r : ℝ≥0∞) ^ m ≤ 1 := by
            calc
              _ ≤ (‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) ν‖₊ :
                    ℝ≥0∞) * (w : ℝ≥0∞) ^ additiveFastDegree ν *
                    (r : ℝ≥0∞) ^ m := by gcongr
              _ ≤ 1 := hderivCoeff
          have hweighted := inverseSlope_real_of_ennreal_weighted_bound hweightedNN
          rw [hwco, hrco] at hweighted
          have hden : 0 < (S.profileRadius / 4) ^ additiveFastDegree ν *
              (S.stateRadius / 8) ^ m := by positivity
          have hdiv :
              ‖fastInputCoeff S z⁻¹ y.2 ν (m + 1)‖ ≤
                1 / ((S.profileRadius / 4) ^ additiveFastDegree ν *
                  (S.stateRadius / 8) ^ m) :=
            (le_div_iff₀ hden).2 (by simpa [mul_assoc] using hweighted)
          have hinvpow :
              1 / ((S.profileRadius / 4) ^ additiveFastDegree ν *
                (S.stateRadius / 8) ^ m) =
                ((S.profileRadius / 4 : ℝ)⁻¹) ^ additiveFastDegree ν *
                  ((S.stateRadius / 8 : ℝ)⁻¹) ^ m := by
            rw [one_div, mul_inv, inv_pow, inv_pow]
          have hbase :
              ‖fastInputCoeff S z⁻¹ y.2 ν (m + 1)‖ ≤
                ((w : ℝ)⁻¹) ^ additiveFastDegree ν * ρ⁻¹ ^ m := by
            calc
              ‖fastInputCoeff S z⁻¹ y.2 ν (m + 1)‖ ≤
                  1 / ((S.profileRadius / 4) ^ additiveFastDegree ν *
                    (S.stateRadius / 8) ^ m) := hdiv
              _ = ((w : ℝ)⁻¹) ^ additiveFastDegree ν * ρ⁻¹ ^ m := by
                simpa [ρ, hwco] using hinvpow
          have hcancel : ρ * (ρ⁻¹) ^ (m + 1) = (ρ⁻¹) ^ m := by
            rw [pow_succ]
            calc
              ρ * ((ρ⁻¹) ^ m * ρ⁻¹) = (ρ * ρ⁻¹) * (ρ⁻¹) ^ m := by ring
              _ = (ρ⁻¹) ^ m := by rw [mul_inv_cancel₀ (ne_of_gt hρ), one_mul]
          have hhigh :
              ((w : ℝ)⁻¹) ^ additiveFastDegree ν * ρ⁻¹ ^ m ≤
                C * ρ⁻¹ ^ (m + 1) := by
            have hCr' : ((w : ℝ)⁻¹) ^ D * ρ ≤ C := by
              calc
                ((w : ℝ)⁻¹) ^ D * ρ = (r : ℝ) * ((w : ℝ)⁻¹) ^ D := by
                  rw [hrco]
                  ring
                _ ≤ C := hCr
            calc
              _ = ((w : ℝ)⁻¹) ^ additiveFastDegree ν *
                    (ρ * ρ⁻¹ ^ (m + 1)) := by rw [hcancel]
              _ = (((w : ℝ)⁻¹) ^ additiveFastDegree ν * ρ) *
                    ρ⁻¹ ^ (m + 1) := by ring
              _ ≤ C * ρ⁻¹ ^ (m + 1) :=
                mul_le_mul_of_nonneg_right hCr' (pow_nonneg (by positivity) _)
          exact hbase.trans hhigh
    exact hstateBound m
  let U : Set (ℂ × FastEndpointOrdinaryPoint S) :=
    Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ×ˢ
      fastEndpointOrdinaryRoom S rv reta
  let f : ℕ → (ℂ × FastEndpointOrdinaryPoint S) → ℂ :=
    fun m p => G m p * p.2.1 ^ m
  have hroomOpen : IsOpen (fastEndpointOrdinaryRoom S rv reta) := by
    have hstate : Continuous fun y : FastEndpointOrdinaryPoint S =>
        ‖y.1 - (S.stateCenter : ℂ)‖ :=
      continuous_norm.comp (continuous_fst.sub continuous_const)
    have hparameter : Continuous fun y : FastEndpointOrdinaryPoint S =>
        ‖y.2 - complexify S.parameterCenter‖ :=
      continuous_norm.comp (continuous_snd.sub continuous_const)
    simpa [fastEndpointOrdinaryRoom, setOf_and] using
      (isOpen_lt hstate continuous_const).inter (isOpen_lt hparameter continuous_const)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball.prod hroomOpen
  have hstateAll :
      AnalyticOnNhd ℂ (fun p : ℂ × FastEndpointOrdinaryPoint S => p.2.1) Set.univ := by
    exact analyticOnNhd_fst.comp analyticOnNhd_snd (fun _ _ => Set.mem_univ _)
  have hterms : ∀ m, AnalyticOnNhd ℂ (f m) U := by
    intro m
    exact (hGdata m).1.mul ((hstateAll.mono (Set.subset_univ U)).pow m)
  have hsum : Summable (fun m : ℕ => C * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hbound : ∀ m p, p ∈ U → ‖f m p‖ ≤ C * (1 / 2 : ℝ) ^ m := by
    intro m p hp
    rcases p with ⟨z, y⟩
    rcases hp with ⟨hz, hy⟩
    have hGm : ‖G m (z, y)‖ ≤ C * ρ⁻¹ ^ m := by
      by_cases hz0 : z = 0
      · subst z
        let φ : ℂ → ℂ × FastEndpointOrdinaryPoint S := fun z => (z, y)
        have hmap : ContinuousAt φ 0 := by
          exact (continuous_id.prodMk
            (continuous_const : Continuous fun _ : ℂ => y)).continuousAt
        have hGAt : AnalyticAt ℂ (G m) (φ 0) := by
          simpa [φ] using
            (hGdata m).1 (0, y) ⟨Metric.mem_ball_self hballRadius, hy⟩
        have hcont : ContinuousAt (fun z : ℂ => G m (z, y)) 0 := by
          change ContinuousAt (G m ∘ φ) 0
          exact hGAt.continuousAt.comp hmap
        have hnormTendsto :
            Tendsto (fun z : ℂ => ‖G m (z, y)‖) (𝓝[≠] (0 : ℂ))
              (𝓝 (‖G m (0, y)‖)) :=
          ((continuous_norm.continuousAt).comp hcont).tendsto.mono_left
            nhdsWithin_le_nhds
        have hballEvent : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
            z ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) := by
          have hballNear : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
              z ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) := by
            change Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ∈ 𝓝 (0 : ℂ)
            exact Metric.ball_mem_nhds (0 : ℂ) hballRadius
          exact hballNear.filter_mono nhdsWithin_le_nhds
        have hneEvent : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          simpa using hz
        have hboundEvent : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
            ‖G m (z, y)‖ ≤ C * ρ⁻¹ ^ m := by
          filter_upwards [hballEvent, hneEvent] with z hzball hzne
          rw [(hGdata m).2 z y hzball hzne hy]
          exact hcoefBound z y m hzball hzne hy
        exact isClosed_Iic.mem_of_tendsto hnormTendsto hboundEvent
      · rw [(hGdata m).2 z y hz hz0 hy]
        exact hcoefBound z y m hz hz0 hy
    have hyNorm : ‖y.1‖ ≤ S.stateRadius / 16 := by
      have hcenter' : (S.stateCenter : ℂ) = 0 := by exact_mod_cast hcenter
      have hy' : ‖y.1‖ < rv := by
        simpa [fastEndpointOrdinaryRoom, hcenter', sub_zero] using hy.1
      exact (le_of_lt (lt_of_lt_of_le hy' hrv))
    calc
      ‖f m (z, y)‖ = ‖G m (z, y)‖ * ‖y.1‖ ^ m := by
        simp [f, norm_mul, norm_pow]
      _ ≤ (C * ρ⁻¹ ^ m) * (S.stateRadius / 16) ^ m := by
        exact mul_le_mul hGm (pow_le_pow_left₀ (norm_nonneg _) hyNorm m)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = C * (1 / 2 : ℝ) ^ m := by
        calc
          (C * ρ⁻¹ ^ m) * (S.stateRadius / 16) ^ m =
              C * (ρ⁻¹ * (S.stateRadius / 16)) ^ m := by
            rw [mul_assoc, ← mul_pow]
          _ = C * (1 / 2 : ℝ) ^ m := by
            rw [show ρ⁻¹ * (S.stateRadius / 16) = (1 / 2 : ℝ) by
              dsimp [ρ]
              field_simp [S.stateRadius_positive.ne'] <;> norm_num]
  refine ⟨fun p => ∑' m, f m p, ?_, ?_⟩
  · exact Hilbert16.OneRateLayers.analyticOnNhd_tsum_of_bound hUopen hterms hsum hbound
  · intro z y hz hz0 hy
    have hsumEq : (∑' m, f m (z, y)) =
        fastInputLog S ν ((z⁻¹, 0, y.2), y.1) := by
      simp only [f, fastInputLog]
      apply tsum_congr
      intro m
      rw [(hGdata m).2 z y hz hz0 hy]
    exact hsumEq

end Hilbert16.MixedLayers
