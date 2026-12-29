import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.OutputPolygon
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralCover
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FiberTrunc
import Hilbert16.MixedLayers.Weighted.Pending.FastOverlapAgree
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioInitial
import Hilbert16.MixedLayers.Weighted.Pending.FastStraightSolution
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.BalancedSteps
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.Bootstrap
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.ChargeSteps
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.CoefficientInverse
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.ConjProductShift
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.CosGapShift
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.DampedGronwall
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.ExpDiff
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FiberLayerScale
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FiberNone
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FiberScale
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FiberSeries
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FiberTop
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FringeCosine
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.IntegralExp
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.LinearForced
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.NearExpProduct
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.NearExpProductHalf
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.NearExpRatio
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.PolygonAngleShift
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.Primitive
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.RatioHalfPlaneShift
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.RatioImaginary
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.RayIntegral
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.StateAddConst
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.StateLayerScale
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.TsumIntegral
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simp [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

private theorem flagScales_dependent_eq {E : FlagChartExtension D} (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (flagScaleVector_fixed F (E.background (complexOrdinaryPart x))
    (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem fastRatioUnit_lower_ball' {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hdiv : 0 < g.leadingCoeff 1 / g.leadingCoeff 0 := div_pos h1 h0
  have hb1 : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 1)).re := by
    have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (κ.ball_background w hw (g.leadingNode 1)))
    linarith
  have hb0 : ((fastExtension D).background w (g.leadingNode 0)).re ≤ κ.backgroundBound :=
    (Complex.re_le_norm _).trans (κ.ball_background w hw (g.leadingNode 0))
  have hbk : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
    (Complex.re_le_norm _).trans (κ.ball_background w hw g.ratioNode)
  have hre : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w (g.leadingNode (otherMixedClock 1)) -
        (fastExtension D).background w g.ratioNode).re := by
    have hother : otherMixedClock 1 = 0 := rfl
    rw [hother]
    simp only [Complex.sub_re]
    linarith
  unfold MixedUnbalancedGeometry.ratioUnit
  have hother : otherMixedClock 1 = 0 := rfl
  rw [hother, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdiv, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hdiv.le

private theorem fastRatioUnit_room_floor' {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ)
    {u : ℝ} (hu : g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤ u) :
    2048 * κ.cutoff < u := by
  have h1 := κ.cutoff_small
  have h2 := κ.cutoff_pos
  linarith

private theorem fastCutoff_margin' {ε cn : ℝ} {p : ℤ} (hε : 0 < ε)
    (h1 : 3 / 5 * (4096 * ε) * (2 : ℝ) ^ (p - 2) ≤ cn) (h2 : 256 ≤ cn) :
    96 * ((fastCutoff ε p : ℝ) + 1) + 1 ≤ cn := by
  have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
  simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
  rcases lt_or_ge (ε * (2 : ℝ) ^ p) 1 with hlt | hge
  · rw [Nat.floor_eq_zero.mpr hlt]; push_cast; linarith
  · have hfl : (⌊ε * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ ε * (2 : ℝ) ^ p := Nat.floor_le (by positivity)
    rw [hp2] at h1
    nlinarith

private theorem fastTransition_ordinary_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {w₀ w : ComplexSpace n} (hw₀ : w₀ ∈ κ.box) (hw : ‖w - w₀‖ < κ.radius / 2) :
    w ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
      w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ∧
      w ∈ (fastChartData A).ordinaryDomain ∧
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) w)‖ < κ.amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.1‖ < κ.state ∧
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.2 - complexify S.parameterCenter‖ < κ.parameter ∧
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) w‖ := by
  have hrpos := κ.radius_pos
  have hw₀ball : dist w₀ (fun j => (b j : ℂ)) < κ.radius / 2 :=
    Metric.mem_ball.mp (κ.box_inner hw₀)
  have hwball : w ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius := by
    rw [Metric.mem_ball]
    calc
      dist w (fun j => (b j : ℂ)) ≤ dist w w₀ + dist w₀ (fun j => (b j : ℂ)) :=
        dist_triangle w w₀ _
      _ = ‖w - w₀‖ + dist w₀ (fun j => (b j : ℂ)) := by rw [dist_eq_norm]
      _ < κ.radius / 2 + κ.radius / 2 := add_lt_add hw hw₀ball
      _ = κ.radius := by ring
  have hwball2 : w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hwball
  have hwball4 : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hwball
  have hwcball2 : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hwball2
  obtain ⟨hamp, hst, hpar⟩ := κ.ball_cover w hwball2
  exact ⟨hwball, hwball2, κ.ball_inside hwball4, hamp, hst, hpar,
    fastRatioUnit_room_floor' κ (fastRatioUnit_lower_ball' g Φ κ w hwcball2)⟩

private theorem fastTransition_binModulus_mem_binRange {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {x₀ x : ComplexSpace (n + k)} {p : ℤ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hεlog : (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ ≤ Real.log 2)
    (hB : ‖(fastExtension D).background (complexOrdinaryPart x) g.ratioNode -
        (fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode‖ ≤ ε₀)
    (hZ : ∀ l : Fin m, g.leadingNode 1 ≤ l →
        ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε₀)
    (hbin₀ : binModulus (fastExtension D) g.ratioNode x₀ ∈
        Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1))) :
    binModulus (fastExtension D) g.ratioNode x ∈ binRange p ∧
      (2 : ℝ) ^ (p - 3) < binModulus (fastExtension D) g.ratioNode x ∧
      binModulus (fastExtension D) g.ratioNode x < (2 : ℝ) ^ (p + 3) := by
  classical
  let E := fastExtension D
  let k₀ := g.ratioNode
  let Z := flagScales E x
  let Z₀ := flagScales E x₀
  have hkx : Z k₀ = Complex.exp (∑ l, (F.coefficient k₀ l : ℂ) * Z l +
      E.background (complexOrdinaryPart x) k₀) :=
    flagScales_dependent_eq x g.ratio_dependent
  have hkx₀ : Z₀ k₀ = Complex.exp (∑ l, (F.coefficient k₀ l : ℂ) * Z₀ l +
      E.background (complexOrdinaryPart x₀) k₀) :=
    flagScales_dependent_eq x₀ g.ratio_dependent
  let Δ : ℂ := (∑ l, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)) +
      (E.background (complexOrdinaryPart x) k₀ - E.background (complexOrdinaryPart x₀) k₀)
  have hsum_eq :
      (∑ l, (F.coefficient k₀ l : ℂ) * Z l + E.background (complexOrdinaryPart x) k₀) =
        (∑ l, (F.coefficient k₀ l : ℂ) * Z₀ l + E.background (complexOrdinaryPart x₀) k₀) + Δ := by
    dsimp [Δ]
    have hcongr : ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * Z₀ l +
        ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l) =
        ∑ l : Fin m, (F.coefficient k₀ l : ℂ) * Z l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    linear_combination -hcongr
  have hZexp : Z k₀ = Z₀ k₀ * Complex.exp Δ := by
    rw [hkx, hkx₀, hsum_eq, Complex.exp_add]
  have hmod_eq : binModulus E k₀ x = binModulus E k₀ x₀ * Real.exp Δ.re := by
    change ‖Z k₀‖ = ‖Z₀ k₀‖ * Real.exp Δ.re
    rw [hZexp, norm_mul, Complex.norm_exp]
  have hterm_le : ∀ l : Fin m,
      ‖(F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤ |F.coefficient k₀ l| * ε₀ := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hle : l ≤ k₀
    · rw [F.triangular k₀ l hle, abs_zero, zero_mul, zero_mul]
    · have hlt : k₀ < l := not_le.mp hle
      have hlead : g.leadingNode 1 ≤ l := le_of_lt (lt_trans g.leading_lt_ratio hlt)
      exact mul_le_mul_of_nonneg_left (hZ l hlead) (abs_nonneg _)
  have hsum_norm :
      ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤
        (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by
    calc
      ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ ≤
          ∑ l : Fin m, ‖(F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |F.coefficient k₀ l| * ε₀ := Finset.sum_le_sum (fun l _ => hterm_le l)
      _ = (∑ l : Fin m, |F.coefficient k₀ l|) * ε₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by
        refine mul_le_mul_of_nonneg_right ?_ hε₀
        exact Finset.single_le_sum (f := fun i : Fin m => ∑ l : Fin m, |F.coefficient i l|)
          (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg (F.coefficient i l)))
          (Finset.mem_univ k₀)
  have hΔnorm : ‖Δ‖ ≤ Real.log 2 := by
    calc
      ‖Δ‖ ≤ ‖∑ l : Fin m, (F.coefficient k₀ l : ℂ) * (Z l - Z₀ l)‖ +
          ‖E.background (complexOrdinaryPart x) k₀ - E.background (complexOrdinaryPart x₀) k₀‖ :=
        norm_add_le _ _
      _ ≤ (∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ + ε₀ := add_le_add hsum_norm hB
      _ = (1 + ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|) * ε₀ := by ring
      _ ≤ Real.log 2 := hεlog
  have hΔre_abs : |Δ.re| ≤ Real.log 2 := (Complex.abs_re_le_norm Δ).trans hΔnorm
  have hΔre_low : -Real.log 2 ≤ Δ.re := neg_le_of_abs_le hΔre_abs
  have hΔre_high : Δ.re ≤ Real.log 2 := le_of_abs_le hΔre_abs
  have hexp_low : (2 : ℝ)⁻¹ ≤ Real.exp Δ.re := by
    calc
      (2 : ℝ)⁻¹ = (Real.exp (Real.log 2))⁻¹ := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (-Real.log 2) := (Real.exp_neg _).symm
      _ ≤ Real.exp Δ.re := Real.exp_le_exp.mpr hΔre_low
  have hexp_high : Real.exp Δ.re ≤ 2 := by
    calc
      Real.exp Δ.re ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hΔre_high
      _ = 2 := Real.exp_log (by norm_num)
  have ht₀_nonneg : 0 ≤ binModulus E k₀ x₀ := norm_nonneg _
  have hmod_low : (2 : ℝ) ^ (p - 2) ≤ binModulus E k₀ x := by
    have hp : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (p - 1) * (2 : ℝ)⁻¹ := by
      have : p - 2 = (p - 1) - 1 := by ring
      rw [this, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, div_eq_mul_inv]
    rw [hmod_eq, hp]
    exact mul_le_mul hbin₀.1 hexp_low (by norm_num) ht₀_nonneg
  have hmod_high : binModulus E k₀ x ≤ (2 : ℝ) ^ (p + 2) := by
    have hp : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ (p + 1) * 2 := by
      have : p + 2 = (p + 1) + 1 := by ring
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [hmod_eq, hp]
    exact mul_le_mul hbin₀.2 hexp_high (Real.exp_pos _).le (by positivity)
  have hlt_low : (2 : ℝ) ^ (p - 3) < (2 : ℝ) ^ (p - 2) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hlt_high : (2 : ℝ) ^ (p + 2) < (2 : ℝ) ^ (p + 3) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  exact ⟨⟨hmod_low, hmod_high⟩, lt_of_lt_of_le hlt_low hmod_low, lt_of_le_of_lt hmod_high hlt_high⟩

private theorem fastExtraWeight_ge_clockRow_sum {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    4 * (∑ l : Fin m, |g.clockRow 1 l|) / g.leadingCoeff 1 ≤ fastExtraWeight g := by
  classical
  let s₀ : FastSlotIndex g := ⟨FastSlot.charge, trivial⟩
  let l₀ : Fin m := g.leadingNode 1
  have hl₀_pos : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hexp : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l = g.clockRow 1 l := by
    intro l
    have hcw : fastChargeWeight 1 = 1 := by unfold fastChargeWeight; norm_num
    simp [s₀, fastSlotExponent, hcw]
  have hexp₀ : |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l₀| = g.leadingCoeff 1 := by
    rw [hexp l₀]
    exact abs_of_pos hl₀_pos
  have hsum_s₀ :
      ∑ l : Fin m, |g.clockRow 1 l| / g.leadingCoeff 1 ≤
        ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'| := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have hmem : l₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ l₀
    have hle := Finset.single_le_sum
      (f := fun l' : Fin m => |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
        |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    simpa [hexp l, hexp₀] using hle
  have hsum_all :
      ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'| ≤
        ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    refine Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun s _ => ?_) (Finset.mem_univ s₀)
    exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun l' _ =>
      div_nonneg (abs_nonneg _) (abs_nonneg _)))
  unfold fastExtraWeight
  have hdiv : 4 * (∑ l : Fin m, |g.clockRow 1 l|) / g.leadingCoeff 1 =
      4 * (∑ l : Fin m, |g.clockRow 1 l| / g.leadingCoeff 1) := by
    rw [← Finset.sum_div]
    ring
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (hsum_s₀.trans hsum_all) (by norm_num)

private theorem fastPreChart_pole_unit_ne_zero' {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (w : ComplexSpace n) :
    g.ratioUnit (fastExtension D) w ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  have hother : otherMixedClock 1 = 0 := rfl
  rw [hother]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (g.leading_pos 1).ne' (g.leading_pos 0).ne'))
    (Complex.exp_ne_zero _)

private theorem fastSlotShift_inverse {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g ω ν v z (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
  unfold fastSlotShift
  have hinv : (fastSlotEquiv g).symm (fastPoleRatio g E).inverseSlot =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [hinv]

private theorem fastSlotAt_shift_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (fastSlotShift g ω ν v z) .shift trivial =
      fastSlotAt g z .shift trivial *
        Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d)) := by
  unfold fastSlotAt fastSlotShift
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [heq]

private theorem fastSlotAt_charge_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (fastSlotShift g ω ν v z) .charge trivial =
      fastSlotAt g z .charge trivial *
        Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d) := by
  unfold fastSlotAt fastSlotShift
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.charge, trivial⟩) = ⟨.charge, trivial⟩ :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [heq]

private theorem fastLDValue_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastLDValue g (fastSlotShift g ω ν v z) =
      (fastLDValue g z +
          fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial) *
        Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d)) := by
  classical
  let E_shift : ℂ := Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))
  let s_ord : FastSlotIndex g := ⟨.shiftOrdinary, trivial⟩
  have hterm : ∀ s : FastSlotIndex g,
      (match s.1 with | .shiftNode _ => 1 | .shiftOrdinary => 1 | _ => 0) *
        fastSlotShift g ω ν v z (fastSlotEquiv g s) =
      ((match s.1 with | .shiftNode _ => 1 | .shiftOrdinary => 1 | _ => 0) *
        z (fastSlotEquiv g s) +
        if s = s_ord then fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial
        else 0) * E_shift := by
    intro s
    have heq : (fastSlotEquiv g).symm (fastSlotEquiv g s) = s :=
      (fastSlotEquiv g).symm_apply_apply s
    have hso : s = s_ord ↔ s.1 = .shiftOrdinary :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [hso]
    rcases s with ⟨sv, hsv⟩
    cases sv <;> simp [fastSlotShift, heq, E_shift, add_mul]
  calc
    fastLDValue g (fastSlotShift g ω ν v z) =
      ∑ s : FastSlotIndex g,
        (match s.1 with | .shiftNode _ => 1 | .shiftOrdinary => 1 | _ => 0) *
          fastSlotShift g ω ν v z (fastSlotEquiv g s) := rfl
    _ = ∑ s : FastSlotIndex g,
        (((match s.1 with | .shiftNode _ => 1 | .shiftOrdinary => 1 | _ => 0) *
            z (fastSlotEquiv g s) +
          if s = s_ord then fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial
          else 0) * E_shift) :=
      Finset.sum_congr rfl (fun s _ => hterm s)
    _ = (fastLDValue g z +
        ∑ s : FastSlotIndex g,
          if s = s_ord then fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial
          else 0) * E_shift := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      rfl
    _ = _ := by
      rw [Finset.sum_ite_eq' Finset.univ s_ord]
      simp [E_shift]

private theorem fastThetaCoeff_sum_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (v : ℂ × ℂ) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * fastSlotShift g ω ν v z t) =
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t) +
        (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
          (fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial) := by
  classical
  let t_ord : Fin (Fintype.card (FastSlotIndex g)) :=
    fastSlotEquiv g ⟨.thetaOrdinary c, trivial⟩
  have hterm : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * fastSlotShift g ω ν v z t =
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
        if t = t_ord then
          (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
            (fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial)
        else 0 := by
    intro t
    rcases hst : (fastSlotEquiv g).symm t with ⟨s, hs⟩
    have ht_iff : t = t_ord ↔ s = .thetaOrdinary c := by
      constructor
      · intro h
        have h1 : (fastSlotEquiv g).symm t = ⟨.thetaOrdinary c, trivial⟩ := by
          rw [h]
          exact (fastSlotEquiv g).symm_apply_apply (⟨.thetaOrdinary c, trivial⟩ : FastSlotIndex g)
        rw [hst] at h1
        exact congrArg Subtype.val h1
      · intro h
        subst h
        have h1 : (fastSlotEquiv g).symm t = (fastSlotEquiv g).symm t_ord := by
          rw [hst]
          exact ((fastSlotEquiv g).symm_apply_apply (⟨.thetaOrdinary c, trivial⟩ : FastSlotIndex g)).symm
        exact (fastSlotEquiv g).symm.injective h1
    simp only [ht_iff]
    cases s with
    | thetaNode c' l =>
      by_cases hc : c' = c <;> simp [fastSlotShift, hst, fastThetaCoeff, hc]
    | thetaOrdinary c' =>
      by_cases hc : c' = c
      · subst hc
        simp [fastSlotShift, hst, fastThetaCoeff, mul_add]
      · simp [fastSlotShift, hst, fastThetaCoeff, hc]
    | _ => simp [fastSlotShift, hst, fastThetaCoeff]
  calc
    (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * fastSlotShift g ω ν v z t) =
      ∑ t, (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
        if t = t_ord then
          (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
            (fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial)
        else 0) := Finset.sum_congr rfl (fun t _ => hterm t)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t_ord]; simp

private theorem fast_pointAt_zero_slot {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k))
    (s : FastSlotIndex g) :
    ((fastBasePres g Y hω ν hν).pointAt 0 x).1 (fastSlotEquiv g s) =
      Complex.exp (-∑ l : Fin m, (fastSlotExponent g ω ν s.1 l : ℂ) * flagScales E x l) *
        fastSlotFactor g Y ω ν s.1 (complexOrdinaryPart x) := by
  have h0 : ((fastBasePres g Y hω ν hν).pointAt 0 x).1 (fastSlotEquiv g s) =
      (fastBasePres g Y hω ν hν).argument (fastSlotEquiv g s) x := by
    simp [FlagPresentation.pointAt, FlagPresentation.Early]
  rw [h0]
  change flagShiftFrom E 0 (fastSlotExponent g ω ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) x *
    fastSlotFactor g Y ω ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1 (complexOrdinaryPart x) = _
  rw [(fastSlotEquiv g).symm_apply_apply]
  rfl

private theorem fastSlotAt_leadInverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) (c : Fin 2) :
    fastSlotAt g ((fastBasePres g Y hω ν hν).pointAt 0 x).1 (.leadInverse c) trivial =
      (flagScales E x (g.leadingNode c))⁻¹ := by
  unfold fastSlotAt
  rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.leadInverse c, trivial⟩]
  simp only [fastSlotExponent, fastSlotFactor]
  have hdep := flagScales_dependent_eq (E := E) x (g.leading_dependent c)
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem fastSlotAt_inverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    ((fastBasePres g Y hω ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot =
      (flagScales E x g.ratioNode)⁻¹ := by
  change ((fastBasePres g Y hω ν hν).pointAt 0 x).1 (fastSlotEquiv g ⟨.inverse, trivial⟩) = _
  rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.inverse, trivial⟩]
  simp only [fastSlotExponent, fastSlotFactor]
  have hdep := flagScales_dependent_eq (E := E) x g.ratio_dependent
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem fast_clock_decompose {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
    MixedUnbalancedGeometry.clockRow, g.primary_eq c]

private theorem fastSlotAt_shift_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    fastSlotAt g ((fastBasePres g Y hω ν hν).pointAt 0 x).1 .shift trivial =
      Complex.exp (-(ω : ℂ) * flagComplexClock E (A.clockExpression (otherMixedClock d))
        (Y.clock (otherMixedClock d)) x) := by
  unfold fastSlotAt
  rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.shift, trivial⟩,
    fast_clock_decompose g Y (otherMixedClock d) x]
  simp only [fastSlotExponent, fastSlotFactor, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← Complex.exp_add]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private theorem fastSlotAt_charge_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    fastSlotAt g ((fastBasePres g Y hω ν hν).pointAt 0 x).1 .charge trivial =
      Complex.exp (-(fastChargeWeight ν : ℂ) *
        flagComplexClock E (A.clockExpression d) (Y.clock d) x) := by
  unfold fastSlotAt
  rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.charge, trivial⟩, fast_clock_decompose g Y d x]
  simp only [fastSlotExponent, fastSlotFactor, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← Complex.exp_add]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private theorem fastLDValue_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    fastLDValue g ((fastBasePres g Y hω ν hν).pointAt 0 x).1 =
      flagComplexClock E (A.clockExpression (otherMixedClock d))
          (Y.clock (otherMixedClock d)) x *
        Complex.exp (-(ω : ℂ) * flagComplexClock E (A.clockExpression (otherMixedClock d))
          (Y.clock (otherMixedClock d)) x) := by
  classical
  let o := otherMixedClock d
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let R := (Y.clock o).value (complexOrdinaryPart x)
  let Dv := Complex.exp (-(ω : ℂ) * flagComplexClock E (A.clockExpression o) (Y.clock o) x)
  let y := ((fastBasePres g Y hω ν hν).pointAt 0 x).1
  have hshift_eq : Complex.exp (-∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) *
      Complex.exp (-(ω : ℂ) * R) = Dv := by
    have h := fastSlotAt_shift_pointAt_zero g Y hω ν hν x
    unfold fastSlotAt at h
    rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.shift, trivial⟩] at h
    simpa [fastSlotExponent, fastSlotFactor, o, Z, R, Dv] using h
  have hnode : ∀ (l : Fin m) (hl : g.clockRow o l ≠ 0),
      y (fastSlotEquiv g ⟨.shiftNode l, hl⟩) = (g.clockRow o l : ℂ) * Z l * Dv := by
    intro l hl
    have hdep : l ∉ Set.range F.freeNode :=
      (A.primary (g.primaryIndex o)).primary_logs l hl
    have hZl := flagScales_dependent_eq (E := E) x hdep
    dsimp [y]
    rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.shiftNode l, hl⟩]
    simp only [fastSlotExponent, fastSlotFactor, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hexp :
        Complex.exp (-∑ j : Fin m, ((ω * g.clockRow o j - F.coefficient l j : ℝ) : ℂ) * Z j) *
          ((g.clockRow o l : ℂ) * Complex.exp (B l - (ω : ℂ) * R)) =
        (g.clockRow o l : ℂ) *
          Complex.exp (∑ j : Fin m, (F.coefficient l j : ℂ) * Z j + B l) *
          (Complex.exp (-∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) *
            Complex.exp (-(ω : ℂ) * R)) := by
      have hsum :
          (∑ j : Fin m, ((ω * g.clockRow o j - F.coefficient l j : ℝ) : ℂ) * Z j) =
            (∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) -
              (∑ j : Fin m, (F.coefficient l j : ℂ) * Z j) := by
        simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      calc
        _ = (g.clockRow o l : ℂ) *
            (Complex.exp (-∑ j : Fin m, ((ω * g.clockRow o j - F.coefficient l j : ℝ) : ℂ) * Z j) *
              Complex.exp (B l - (ω : ℂ) * R)) := by ring
        _ = (g.clockRow o l : ℂ) *
            Complex.exp ((-∑ j : Fin m, ((ω * g.clockRow o j - F.coefficient l j : ℝ) : ℂ) * Z j) +
              (B l - (ω : ℂ) * R)) := by rw [← Complex.exp_add]
        _ = (g.clockRow o l : ℂ) *
            Complex.exp ((∑ j : Fin m, (F.coefficient l j : ℂ) * Z j + B l) +
              ((-∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) + (-(ω : ℂ) * R))) := by
          congr 2
          rw [hsum]
          ring
        _ = _ := by
          rw [Complex.exp_add,
            Complex.exp_add (-∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) (-(ω : ℂ) * R)]
          ring
    rw [hexp, ← hZl, hshift_eq]
  have hord : y (fastSlotEquiv g ⟨.shiftOrdinary, trivial⟩) = R * Dv := by
    dsimp [y]
    rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.shiftOrdinary, trivial⟩]
    simp only [fastSlotExponent, fastSlotFactor, Pi.smul_apply, smul_eq_mul]
    calc
      Complex.exp (-∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) *
          (R * Complex.exp (-(ω : ℂ) * R)) =
        R * (Complex.exp (-∑ j : Fin m, ((ω * g.clockRow o j : ℝ) : ℂ) * Z j) *
          Complex.exp (-(ω : ℂ) * R)) := by ring
      _ = R * Dv := by rw [hshift_eq]
  let s_ord : FastSlotIndex g := ⟨.shiftOrdinary, trivial⟩
  have hterm : ∀ s : FastSlotIndex g,
      (match s.1 with | .shiftNode _ => 1 | .shiftOrdinary => 1 | _ => 0) * y (fastSlotEquiv g s) =
      (∑ l : Fin m, if s.1 = .shiftNode l then (g.clockRow o l : ℂ) * Z l * Dv else 0) +
        if s = s_ord then R * Dv else 0 := by
    intro s
    have hso : s = s_ord ↔ s.1 = .shiftOrdinary :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [hso]
    rcases s with ⟨sv, hsv⟩
    cases sv with
    | shiftNode l =>
      have hl : g.clockRow o l ≠ 0 := hsv
      simp [hnode l hl]
    | shiftOrdinary =>
      have : (⟨FastSlot.shiftOrdinary, hsv⟩ : FastSlotIndex g) = ⟨.shiftOrdinary, trivial⟩ := rfl
      rw [this, hord]
      simp
    | _ => simp
  have hinner : ∀ l : Fin m,
      (∑ s : FastSlotIndex g, if s.1 = .shiftNode l then (g.clockRow o l : ℂ) * Z l * Dv else 0) =
        (g.clockRow o l : ℂ) * Z l * Dv := by
    intro l
    by_cases hl : g.clockRow o l = 0
    · simp [hl]
    · let s_l : FastSlotIndex g := ⟨.shiftNode l, hl⟩
      have hiff : ∀ s : FastSlotIndex g, s.1 = .shiftNode l ↔ s = s_l :=
        fun s => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp_rw [hiff]
      rw [Finset.sum_ite_eq' Finset.univ s_l]
      simp
  unfold fastLDValue
  calc
    ∑ s : FastSlotIndex g,
        (match s.1 with | .shiftNode _ => 1 | .shiftOrdinary => 1 | _ => 0) * y (fastSlotEquiv g s) =
      ∑ s : FastSlotIndex g,
        ((∑ l : Fin m, if s.1 = .shiftNode l then (g.clockRow o l : ℂ) * Z l * Dv else 0) +
          if s = s_ord then R * Dv else 0) :=
      Finset.sum_congr rfl (fun s _ => hterm s)
    _ = (∑ l : Fin m, ∑ s : FastSlotIndex g,
          if s.1 = .shiftNode l then (g.clockRow o l : ℂ) * Z l * Dv else 0) +
        ∑ s : FastSlotIndex g, if s = s_ord then R * Dv else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (∑ l : Fin m, (g.clockRow o l : ℂ) * Z l * Dv) + R * Dv := by
      rw [Finset.sum_congr rfl (fun l _ => hinner l), Finset.sum_ite_eq' Finset.univ s_ord]
      simp
    _ = ((∑ l : Fin m, (g.clockRow o l : ℂ) * Z l) + R) * Dv := by
      rw [← Finset.sum_mul, add_mul]
    _ = _ := by rw [← fast_clock_decompose g Y o x]

private theorem fastThetaCoeff_sum_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (x : ComplexSpace (n + k)) :
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t) =
      flagComplexClock E (A.clockExpression c) (Y.clock c) x /
        ((g.leadingCoeff c : ℂ) * flagScales E x (g.leadingNode c)) := by
  classical
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let R := (Y.clock c).value (complexOrdinaryPart x)
  let lead := g.leadingNode c
  let a := g.leadingCoeff c
  let den : ℂ := (a : ℂ) * Z lead
  let y := ((fastBasePres g Y hω ν hν).pointAt 0 x).1
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (g.leading_pos c))
  have hZlead_eq := flagScales_dependent_eq (E := E) x (g.leading_dependent c)
  have hZlead : Z lead ≠ 0 := by
    dsimp [Z, lead]
    rw [hZlead_eq]
    exact Complex.exp_ne_zero _
  have hden : den ≠ 0 := mul_ne_zero ha hZlead
  have hnode : ∀ (l : Fin m) (hl : g.clockRow c l ≠ 0 ∧ l ≠ lead),
      fastThetaCoeff g c (.thetaNode c l) * y (fastSlotEquiv g ⟨.thetaNode c l, hl⟩) =
        ((g.clockRow c l : ℂ) * Z l) / den := by
    intro l hl
    have hdepL : l ∉ Set.range F.freeNode :=
      (A.primary (g.primaryIndex c)).primary_logs l hl.1
    have hZl := flagScales_dependent_eq (E := E) x hdepL
    dsimp [y]
    rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.thetaNode c l, hl⟩]
    simp only [fastThetaCoeff, fastSlotExponent, fastSlotFactor,
      Pi.sub_apply, Complex.ofReal_div]
    have hsum :
        (∑ j : Fin m, ((F.coefficient lead j - F.coefficient l j : ℝ) : ℂ) * Z j) =
          (∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j) -
            (∑ j : Fin m, (F.coefficient l j : ℂ) * Z j) := by
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    have hexp :
        Complex.exp (-∑ j : Fin m, ((F.coefficient lead j - F.coefficient l j : ℝ) : ℂ) * Z j) *
          Complex.exp (B l - B lead) = Z l / Z lead := by
      calc
        _ = Complex.exp ((-∑ j : Fin m, ((F.coefficient lead j - F.coefficient l j : ℝ) : ℂ) * Z j) +
              (B l - B lead)) := by rw [← Complex.exp_add]
        _ = Complex.exp ((∑ j : Fin m, (F.coefficient l j : ℂ) * Z j + B l) -
              (∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j + B lead)) := by
          congr 1; rw [hsum]; ring
        _ = Z l / Z lead := by
          rw [Complex.exp_sub]
          dsimp [Z, B, lead]
          rw [← hZl, ← hZlead_eq]
    rw [hexp]
    dsimp [den, a]
    exact div_mul_div_comm _ _ _ _
  let s_ord : FastSlotIndex g := ⟨.thetaOrdinary c, trivial⟩
  have hord : fastThetaCoeff g c (.thetaOrdinary c) * y (fastSlotEquiv g s_ord) = R / den := by
    dsimp [y, s_ord]
    rw [fast_pointAt_zero_slot g Y hω ν hν x ⟨.thetaOrdinary c, trivial⟩]
    simp only [fastThetaCoeff, fastSlotExponent, fastSlotFactor, Complex.ofReal_inv]
    have hexp :
        Complex.exp (-∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j) *
          (R * Complex.exp (-B lead)) = R * (Z lead)⁻¹ := by
      calc
        _ = R * (Complex.exp (-∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j) *
              Complex.exp (-B lead)) := by ring
        _ = R * Complex.exp (-(∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j + B lead)) := by
          rw [← Complex.exp_add]; congr 2; ring
        _ = R * (Z lead)⁻¹ := by
          rw [Complex.exp_neg]
          dsimp [Z, B, lead]
          rw [← hZlead_eq]
    rw [hexp]
    dsimp [den, a]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hterm : ∀ s : FastSlotIndex g,
      fastThetaCoeff g c s.1 * y (fastSlotEquiv g s) =
      (∑ l : Fin m, if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
        if s = s_ord then R / den else 0 := by
    intro s
    have hso : s = s_ord ↔ s.1 = .thetaOrdinary c :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [hso]
    rcases s with ⟨sv, hsv⟩
    cases sv with
    | thetaNode c' l =>
      by_cases hc : c = c'
      · subst hc
        have hl : g.clockRow c l ≠ 0 ∧ l ≠ lead := hsv
        have : (⟨FastSlot.thetaNode c l, hsv⟩ : FastSlotIndex g) = ⟨.thetaNode c l, hl⟩ := rfl
        rw [this]
        simp [hnode l hl]
      · simp [fastThetaCoeff, Ne.symm hc]
    | thetaOrdinary c' =>
      by_cases hc : c = c'
      · subst hc
        calc
          fastThetaCoeff g c (.thetaOrdinary c) * y (fastSlotEquiv g ⟨.thetaOrdinary c, hsv⟩)
            = fastThetaCoeff g c (.thetaOrdinary c) * y (fastSlotEquiv g s_ord) := rfl
          _ = R / den := hord
          _ = (∑ l : Fin m, if (⟨FastSlot.thetaOrdinary c, hsv⟩ : FastSlotIndex g).1 = .thetaNode c l then
                ((g.clockRow c l : ℂ) * Z l) / den else 0) +
              if (⟨FastSlot.thetaOrdinary c, hsv⟩ : FastSlotIndex g).1 = .thetaOrdinary c then R / den else 0 := by
            simp
      · simp [fastThetaCoeff, Ne.symm hc]
    | _ => simp [fastThetaCoeff]
  have hinner : ∀ l : Fin m,
      (∑ s : FastSlotIndex g,
          if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) =
        if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den := by
    intro l
    by_cases hlead : l = lead
    · subst hlead
      have hnot : ∀ s : FastSlotIndex g, s.1 ≠ .thetaNode c lead := by
        rintro ⟨sv, hsv⟩ h
        cases sv <;> cases h
        exact hsv.2 rfl
      simp [hnot]
    · by_cases hrow : g.clockRow c l = 0
      · simp [hlead, hrow]
      · let s_l : FastSlotIndex g := ⟨.thetaNode c l, ⟨hrow, hlead⟩⟩
        have hiff : ∀ s : FastSlotIndex g, s.1 = .thetaNode c l ↔ s = s_l :=
          fun s => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp_rw [hiff]
        rw [Finset.sum_ite_eq' Finset.univ s_l]
        simp [hlead]
  have hreindex :
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (fastSlotEquiv g s) := by
    simpa using (fastSlotEquiv g).symm.sum_comp
      (fun s : FastSlotIndex g => fastThetaCoeff g c s.1 * y (fastSlotEquiv g s))
  have hsum_split :
      1 + (∑ l : Fin m, if l = lead then (0 : ℂ) else ((g.clockRow c l : ℂ) * Z l) / den) =
        (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) / den := by
    have h1 : (1 : ℂ) = ∑ l : Fin m, if l = lead then ((g.clockRow c l : ℂ) * Z l) / den else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ lead]
      simp only [Finset.mem_univ, ite_true]
      have hlead_row : g.clockRow c lead = a := rfl
      rw [hlead_row]
      exact (div_self hden).symm
    calc
      1 + (∑ l : Fin m, if l = lead then (0 : ℂ) else ((g.clockRow c l : ℂ) * Z l) / den) =
        (∑ l : Fin m, if l = lead then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
          (∑ l : Fin m, if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den) := by
        rw [← h1]
      _ = ∑ l : Fin m, ((if l = lead then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
            (if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den)) := by
        rw [← Finset.sum_add_distrib]
      _ = ∑ l : Fin m, ((g.clockRow c l : ℂ) * Z l) / den := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : l = lead <;> simp [h]
      _ = (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) / den := by
        rw [← Finset.sum_div]
  calc
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t) =
      1 + ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (fastSlotEquiv g s) := by
      rw [hreindex]
    _ = 1 + ∑ s : FastSlotIndex g,
        ((∑ l : Fin m, if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
          if s = s_ord then R / den else 0) := by
      rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    _ = 1 + ((∑ l : Fin m, ∑ s : FastSlotIndex g,
          if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
        ∑ s : FastSlotIndex g, if s = s_ord then R / den else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (1 + ∑ l : Fin m, if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den) +
        R / den := by
      rw [Finset.sum_congr rfl (fun l _ => hinner l), Finset.sum_ite_eq' Finset.univ s_ord]
      simp [add_assoc]
    _ = (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) / den + R / den := by
      rw [hsum_split]
    _ = ((∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) + R) / den := by
      rw [← add_div]
    _ = _ := by rw [← fast_clock_decompose g Y c x]

private theorem fastThetaCoeff_sum_slotShift_pointAt_zero
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (v : ℂ × ℂ) (c : Fin 2)
    (x : ComplexSpace (n + k)) :
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        fastSlotShift g ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t) =
      (flagComplexClock E (A.clockExpression c) (Y.clock c) x + fastClockShift v c) /
        ((g.leadingCoeff c : ℂ) * flagScales E x (g.leadingNode c)) := by
  rw [fastThetaCoeff_sum_slotShift g ω ν v c ((fastBasePres g Y hω ν hν).pointAt 0 x).1,
    ← add_assoc, fastThetaCoeff_sum_pointAt_zero g Y hω ν hν c x,
    fastSlotAt_leadInverse_pointAt_zero g Y hω ν hν x c, Complex.ofReal_inv,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private theorem fastPoleRatio_value_slotShift_pointAt_zero
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (v : ℂ × ℂ) (x : ComplexSpace (n + k)) :
    (fastPoleRatio g E).value
        (fastSlotShift g ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1,
          complexOrdinaryPart x) =
      (flagComplexClock E (A.clockExpression d) (Y.clock d) x + fastClockShift v d) /
        (flagComplexClock E (A.clockExpression (otherMixedClock d))
            (Y.clock (otherMixedClock d)) x +
          fastClockShift v (otherMixedClock d)) := by
  let o := otherMixedClock d
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let S_row (i : Fin m) := ∑ j : Fin m, (F.coefficient i j : ℂ) * Z j
  have hrow : S_row (g.leadingNode d) = S_row (g.leadingNode o) + S_row g.ratioNode := by
    have h := congrArg (fun u : Space m => ∑ j : Fin m, (u j : ℂ) * Z j) g.log_row_tie
    simpa [S_row, Complex.ofReal_add, add_mul, Finset.sum_add_distrib] using h
  have hsD := flagScales_dependent_eq (E := E) x (g.leading_dependent d)
  have hsO := flagScales_dependent_eq (E := E) x (g.leading_dependent o)
  have hsK := flagScales_dependent_eq (E := E) x g.ratio_dependent
  have hexp_tie :
      Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) *
        Z (g.leadingNode o) * Z g.ratioNode = Z (g.leadingNode d) := by
    dsimp [Z, B]
    rw [hsO, hsK, hsD, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    change (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) +
        (S_row (g.leadingNode o) + B (g.leadingNode o)) +
        (S_row g.ratioNode + B g.ratioNode) =
      S_row (g.leadingNode d) + B (g.leadingNode d)
    rw [hrow]
    ring
  have haO : (g.leadingCoeff o : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (g.leading_pos o))
  have haD : (g.leadingCoeff d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (g.leading_pos d))
  have hZO : Z (g.leadingNode o) ≠ 0 := by
    dsimp [Z]; rw [hsO]; exact Complex.exp_ne_zero _
  have hZK : Z g.ratioNode ≠ 0 := by
    dsimp [Z]; rw [hsK]; exact Complex.exp_ne_zero _
  have htie :
      g.ratioUnit E (complexOrdinaryPart x) *
        ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode) =
      (g.leadingCoeff d : ℂ) * Z (g.leadingNode d) := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [Complex.ofReal_div]
    calc
      ((g.leadingCoeff d : ℂ) / (g.leadingCoeff o : ℂ) *
          Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode)) *
          ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode) =
        ((g.leadingCoeff d : ℂ) / (g.leadingCoeff o : ℂ) * (g.leadingCoeff o : ℂ)) *
          (Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) *
            Z (g.leadingNode o) * Z g.ratioNode) := by ring
      _ = (g.leadingCoeff d : ℂ) * Z (g.leadingNode d) := by
        rw [div_mul_cancel₀ _ haO, hexp_tie]
  have hunit_ne : g.ratioUnit E (complexOrdinaryPart x) ≠ 0 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [Complex.ofReal_div]
    exact mul_ne_zero (div_ne_zero haD haO) (Complex.exp_ne_zero _)
  have hD_ne : (g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode ≠ 0 :=
    mul_ne_zero (mul_ne_zero haO hZO) hZK
  have hnum := fastThetaCoeff_sum_slotShift_pointAt_zero g Y hω ν hν v d x
  have hden := fastThetaCoeff_sum_slotShift_pointAt_zero g Y hω ν hν v o x
  have hinv :
      fastSlotShift g ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1
        (fastPoleRatio g E).inverseSlot = (Z g.ratioNode)⁻¹ := by
    rw [fastSlotShift_inverse g E ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1,
      fastSlotAt_inverse_pointAt_zero g Y hω ν hν x]
  change g.ratioUnit E (complexOrdinaryPart x) *
      (1 + ∑ t, fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 *
        fastSlotShift g ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t) /
    (fastSlotShift g ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1
        (fastPoleRatio g E).inverseSlot *
      (1 + ∑ t, fastThetaCoeff g o ((fastSlotEquiv g).symm t).1 *
        fastSlotShift g ω ν v ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t)) = _
  rw [hnum, hden, hinv]
  let cd := flagComplexClock E (A.clockExpression d) (Y.clock d) x + fastClockShift v d
  let co := flagComplexClock E (A.clockExpression o) (Y.clock o) x + fastClockShift v o
  let D_com := (g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode
  change g.ratioUnit E (complexOrdinaryPart x) * (cd / ((g.leadingCoeff d : ℂ) * Z (g.leadingNode d))) /
      ((Z g.ratioNode)⁻¹ * (co / ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o)))) =
    cd / co
  have hnum_eq :
      g.ratioUnit E (complexOrdinaryPart x) * (cd / ((g.leadingCoeff d : ℂ) * Z (g.leadingNode d))) =
        cd * D_com⁻¹ := by
    rw [← htie, div_eq_mul_inv, mul_inv]
    calc
      g.ratioUnit E (complexOrdinaryPart x) *
          (cd * ((g.ratioUnit E (complexOrdinaryPart x))⁻¹ * D_com⁻¹)) =
        (g.ratioUnit E (complexOrdinaryPart x) * (g.ratioUnit E (complexOrdinaryPart x))⁻¹) *
          (cd * D_com⁻¹) := by ring
      _ = cd * D_com⁻¹ := by rw [mul_inv_cancel₀ hunit_ne, one_mul]
  have hden_eq :
      (Z g.ratioNode)⁻¹ * (co / ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o))) =
        co * D_com⁻¹ := by
    dsimp [D_com]
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hnum_eq, hden_eq, mul_div_mul_right cd co (inv_ne_zero hD_ne)]

private theorem fastValueShift_eq_fastChargeTerm
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' : ℝ) (j : ℕ) (p : ℤ) (x : ComplexSpace (n + k))
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    let q := (fastChartData A).point x + v
    let χ := Φ.chart (fastCutoff ε p) (fastFiberOrder (j : ℝ)) (Nat.le_add_left 1 _) (le_max_right _ _)
    let Dv := Complex.exp (-((fastOmega S : ℝ) : ℂ) * q.1.1)
    fastValueShift g (fastChartData A) Φ ε ε' (j : ℝ) false p
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j)).pointAt 0 x) v =
      fastChargeTerm S χ.graph χ.beta (χ.fiber j) χ.inputLog χ.inputConstant j
        (q.1.2 / q.1.1) Dv (q.1.1 * Dv) (Complex.exp (-(j : ℂ) * q.1.2)) q.2 := by
  have hj : ∃ i : ℕ, (i : ℝ) = (j : ℝ) := ⟨j, rfl⟩
  have hj_choose : hj.choose = j := Nat.cast_injective hj.choose_spec
  change fastBaseValueAt g (fastExtension D) Φ ε ε' (j : ℝ) false p
      (fastSlotShift g (fastOmega S : ℝ) (j : ℝ) v.1
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j)).pointAt 0 x).1,
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j)).pointAt 0 x).2)
      (fastCoefficientPoint (fastChartData A)
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j)).pointAt 0 x).2 + v.2) = _
  unfold fastBaseValueAt
  rw [dif_pos hj, if_neg Bool.false_ne_true]
  simp only [hj_choose]
  let y₀ := ((fastBasePres g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j)).pointAt 0 x).1
  have hpt : ((fastBasePres g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j)).pointAt 0 x).2 =
      complexOrdinaryPart x := rfl
  have hcoeff : fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) + v.2 =
      ((fastChartData A).point x + v).2 := rfl
  have hL : flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 1))
        ((fastChartData A).clock (otherMixedClock 1)) x +
      fastClockShift v.1 (otherMixedClock 1) =
      ((fastChartData A).point x + v).1.1 := rfl
  have hW : flagComplexClock (fastExtension D) (A.clockExpression 1)
        ((fastChartData A).clock 1) x +
      fastClockShift v.1 1 =
      ((fastChartData A).point x + v).1.2 := rfl
  have hc : (fastPoleRatio g (fastExtension D)).value
      (fastSlotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀, complexOrdinaryPart x) =
      ((fastChartData A).point x + v).1.2 / ((fastChartData A).point x + v).1.1 := by
    rw [fastPoleRatio_value_slotShift_pointAt_zero g (fastChartData A) (fastOmega_pos S)
      (j : ℝ) (Nat.cast_nonneg j) v.1 x, hW, hL]
  have hDv : fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀) .shift trivial =
      Complex.exp (-((fastOmega S : ℝ) : ℂ) * ((fastChartData A).point x + v).1.1) := by
    rw [fastSlotAt_shift_slotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀,
      fastSlotAt_shift_pointAt_zero g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j) x,
      ← Complex.exp_add]
    congr 1
    rw [← hL]
    ring
  have hLD : fastLDValue g (fastSlotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀) =
      ((fastChartData A).point x + v).1.1 *
        Complex.exp (-((fastOmega S : ℝ) : ℂ) * ((fastChartData A).point x + v).1.1) := by
    rw [fastLDValue_slotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀,
      fastLDValue_pointAt_zero g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j) x,
      fastSlotAt_shift_pointAt_zero g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j) x,
      ← add_mul, mul_assoc, ← Complex.exp_add, hL]
    congr 2
    rw [← hL]
    ring
  have hq : fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀) .charge trivial =
      Complex.exp (-(fastChargeWeight (j : ℝ) : ℂ) * ((fastChartData A).point x + v).1.2) := by
    rw [fastSlotAt_charge_slotShift g (fastOmega S : ℝ) (j : ℝ) v.1 y₀,
      fastSlotAt_charge_pointAt_zero g (fastChartData A) (fastOmega_pos S) (j : ℝ) (Nat.cast_nonneg j) x,
      ← Complex.exp_add]
    congr 1
    rw [← hW]
    ring
  rw [hpt, hcoeff, hc, hDv, hLD, hq]
  by_cases hj0 : j = 0
  · unfold fastChargeTerm
    simp [hj0]
  · have hcw : (fastChargeWeight (j : ℝ) : ℂ) = (j : ℂ) := by
      unfold fastChargeWeight
      rw [if_neg (Nat.cast_ne_zero.mpr hj0)]
      push_cast
      rfl
    rw [hcw]

private theorem fastSlotShift_slot_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ω ν N r₀ ρ : ℝ}
    (hω : 0 ≤ ω) (hν : 0 ≤ ν) (hνN : ν ≤ N) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ ρ)
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ r₀)
    (t : Fin (Fintype.card (FastSlotIndex g))) :
    ‖fastSlotShift g ω ν v z t‖ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) := by
  have hcs : ∀ c : Fin 2, ‖fastClockShift v c‖ ≤ ρ := by
    intro c
    unfold fastClockShift
    split_ifs
    · exact (norm_fst_le v).trans hv
    · exact (norm_snd_le v).trans hv
  have hM : 0 ≤ max (max N 1) ω := by positivity
  have hexp_ge_one : 1 ≤ Real.exp (max (max N 1) ω * ρ) :=
    Real.one_le_exp (mul_nonneg hM hρ)
  have hcw : |fastChargeWeight ν| ≤ max (max N 1) ω := by
    unfold fastChargeWeight
    split_ifs with h0
    · rw [abs_one]
      exact (le_max_right N 1).trans (le_max_left _ _)
    · rw [abs_of_nonneg hν]
      exact (hνN.trans (le_max_left N 1)).trans (le_max_left _ _)
  have hexp_charge :
      ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖ ≤
        Real.exp (max (max N 1) ω * ρ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(fastChargeWeight ν : ℂ) * fastClockShift v d).re
        ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d‖ := Complex.re_le_norm _
      _ = |fastChargeWeight ν| * ‖fastClockShift v d‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ max (max N 1) ω * ρ := mul_le_mul hcw (hcs d) (norm_nonneg _) hM
  have hexp_shift :
      ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ ≤
        Real.exp (max (max N 1) ω * ρ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(ω : ℂ) * fastClockShift v (otherMixedClock d)).re
        ≤ ‖-(ω : ℂ) * fastClockShift v (otherMixedClock d)‖ := Complex.re_le_norm _
      _ = ω * ‖fastClockShift v (otherMixedClock d)‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hω]
      _ ≤ max (max N 1) ω * ρ :=
        mul_le_mul (le_max_right _ _) (hcs _) (norm_nonneg _) hM
  have hzt := hz t
  have h1ρ : ∀ u : ℝ, 0 ≤ u → r₀ * u ≤ (1 + ρ) * r₀ * u := fun u hu => by
    have : r₀ * u + ρ * (r₀ * u) = (1 + ρ) * r₀ * u := by ring
    nlinarith [mul_nonneg hr₀ hu]
  rcases hst : ((fastSlotEquiv g).symm t).1 with _ | _ | l | _ | _ | ⟨c, l⟩ | c | c <;>
    simp only [fastSlotShift, hst]
  · calc
      ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖
        = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_charge (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · calc
      ‖z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_shift (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · calc
      ‖z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_shift (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · have hsh : ‖fastSlotAt g z .shift trivial‖ ≤ r₀ := hz _
    have hadd : ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * r₀ := by
      calc
        ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v (otherMixedClock d)‖ * ‖fastSlotAt g z .shift trivial‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ r₀ + ρ * r₀ := add_le_add hzt (mul_le_mul (hcs _) hsh (norm_nonneg _) hρ)
        _ = (1 + ρ) * r₀ := by ring
    calc
      ‖(z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial) *
          Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ *
            ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hadd hexp_shift (norm_nonneg _) (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · have hli : ‖fastSlotAt g z (.leadInverse c) trivial‖ ≤ r₀ := hz _
    calc
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖
        ≤ ‖z t‖ + ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) trivial‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ r₀ + ρ * r₀ := add_le_add hzt (mul_le_mul (hcs c) hli (norm_nonneg _) hρ)
      _ = (1 + ρ) * r₀ * 1 := by ring
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)

private theorem norm_fastAmplitudes_le (u : MixedCoefficientPoint S) :
    ‖fastAmplitudes u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [fastAmplitudes, Fin.append_left]
    exact (norm_le_pi_norm u.1 j).trans (norm_fst_le u)
  · simp only [fastAmplitudes, Fin.append_right]
    exact (norm_le_pi_norm u.2.1 j).trans ((norm_fst_le u.2).trans (norm_snd_le u))

private theorem fastAmplitudes_add (pt u : MixedCoefficientPoint S) :
    fastAmplitudes (pt + u) = fastAmplitudes pt + fastAmplitudes u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [fastAmplitudes]

private theorem mixedFastOuterBox_of_inner_shift {pt u : MixedCoefficientPoint S}
    (hpt : pt ∈ mixedFastInnerBox S)
    (hu : ‖u‖ ≤ min (mixedFastPassageAmplitude (mixedRoomData S))
      (min (S.stateRadius / 8) (S.parameterRadius / 4))) :
    pt + u ∈ mixedFastOuterBox S := by
  obtain ⟨h1, h2, h3, h4⟩ := hpt
  have hu1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have hu21 : ‖u.2.1‖ ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
  have hu221 : ‖u.2.2.1‖ ≤ ‖u‖ :=
    (norm_fst_le u.2.2).trans ((norm_snd_le u.2).trans (norm_snd_le u))
  have hu222 : ‖u.2.2.2‖ ≤ ‖u‖ :=
    (norm_snd_le u.2.2).trans ((norm_snd_le u.2).trans (norm_snd_le u))
  have ha : ‖u‖ ≤ mixedFastPassageAmplitude (mixedRoomData S) := hu.trans (min_le_left _ _)
  have hs : ‖u‖ ≤ S.stateRadius / 8 :=
    hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp : ‖u‖ ≤ S.parameterRadius / 4 :=
    hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ‖(pt + u).1‖ = ‖pt.1 + u.1‖ := rfl
      _ ≤ ‖pt.1‖ + ‖u.1‖ := norm_add_le _ _
      _ < mixedFastPassageAmplitude (mixedRoomData S) +
          mixedFastPassageAmplitude (mixedRoomData S) := by linarith
      _ = 2 * mixedFastPassageAmplitude (mixedRoomData S) := by ring
  · calc
      ‖(pt + u).2.1‖ = ‖pt.2.1 + u.2.1‖ := rfl
      _ ≤ ‖pt.2.1‖ + ‖u.2.1‖ := norm_add_le _ _
      _ < mixedFastPassageAmplitude (mixedRoomData S) +
          mixedFastPassageAmplitude (mixedRoomData S) := by linarith
      _ = 2 * mixedFastPassageAmplitude (mixedRoomData S) := by ring
  · have hsub : (pt + u).2.2.1 - (S.stateCenter : ℂ) =
        (pt.2.2.1 - (S.stateCenter : ℂ)) + u.2.2.1 := by
      change pt.2.2.1 + u.2.2.1 - (S.stateCenter : ℂ) = _
      ring
    calc
      ‖(pt + u).2.2.1 - (S.stateCenter : ℂ)‖ =
          ‖(pt.2.2.1 - (S.stateCenter : ℂ)) + u.2.2.1‖ := by rw [hsub]
      _ ≤ ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ + ‖u.2.2.1‖ := norm_add_le _ _
      _ < S.stateRadius / 8 + S.stateRadius / 8 := by linarith
      _ = S.stateRadius / 4 := by ring
  · have hsub : (pt + u).2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + u.2.2.2 := by
      change pt.2.2.2 + u.2.2.2 - complexify S.parameterCenter = _
      abel
    calc
      ‖(pt + u).2.2.2 - complexify S.parameterCenter‖ =
          ‖(pt.2.2.2 - complexify S.parameterCenter) + u.2.2.2‖ := by rw [hsub]
      _ ≤ ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖u.2.2.2‖ := norm_add_le _ _
      _ < S.parameterRadius / 4 + S.parameterRadius / 4 := by linarith
      _ = S.parameterRadius / 2 := by ring

private theorem fastChargeSet_below_empty_of_nonpos {N ν : ℝ} (hN : N ≤ 0)
    (hν : ν ∈ fastChargeSet) (h : ν < N) : False := by
  rcases hν with ⟨j, rfl⟩
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

private theorem fastSlotShift_mem_fastJointWideRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {ν N ρ : ℝ} (hν : 0 ≤ ν) (hνN : ν ≤ N) (hρ0 : 0 ≤ ρ)
    (hρ_coeff : ρ ≤ min κ.amplitude (min κ.state κ.parameter))
    (hρ_slot : (1 + ρ) * Real.exp (max (max N 1) (fastOmega S : ℝ) * ρ) ≤ 3)
    {p : ℤ} {x : ComplexSpace (n + k)} {v : (ℂ × ℂ) × MixedCoefficientPoint S} (hv : ‖v‖ < ρ)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (hslot : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 t‖ ≤ κ.slot / 2)
    (hsec : -‖(fastPoleRatio g (fastExtension D)).value
      (fastSlotShift g (fastOmega S : ℝ) ν v.1
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
        complexOrdinaryPart x)‖ / 2 <
      ((fastPoleRatio g (fastExtension D)).value
        (fastSlotShift g (fastOmega S : ℝ) ν v.1
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
          complexOrdinaryPart x)).re)
    (hc256 : 256 ≤ ‖(fastPoleRatio g (fastExtension D)).value
      (fastSlotShift g (fastOmega S : ℝ) ν v.1
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
        complexOrdinaryPart x)‖)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g
        (fastSlotShift g (fastOmega S : ℝ) ν v.1
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1)
        .shift trivial‖ →
      mixedChartPoleFree S (fastFiberOrder ν)
        ((fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
            complexOrdinaryPart x)) z) :
    ((fastSlotShift g (fastOmega S : ℝ) ν v.1
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).2),
      fastCoefficientPoint (fastChartData A)
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).2 + v.2) ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y₀ := (B.pointAt 0 x).1 with hy₀
  set yv : (Fin B.count → ℂ) × ComplexSpace n :=
    (fastSlotShift g (fastOmega S : ℝ) ν v.1 y₀, complexOrdinaryPart x) with hyv
  set pt := fastCoefficientPoint Y (complexOrdinaryPart x) with hpt
  have hr := κ.slot_pos
  have hrpos := κ.radius_pos
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hxb
  have hxb4 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hxb
  have hxc2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hxb2
  have hxo : complexOrdinaryPart x ∈ Y.ordinaryDomain := κ.ball_inside hxb4
  obtain ⟨hamp₀, hst₀, hpar₀⟩ := κ.ball_cover (complexOrdinaryPart x) hxb2
  have hv1 : ‖v.1‖ ≤ ρ := (norm_fst_le v).trans hv.le
  have hv2 : ‖v.2‖ < ρ := (norm_snd_le v).trans_lt hv
  have hρa : ρ ≤ κ.amplitude := hρ_coeff.trans (min_le_left _ _)
  have hρs : ρ ≤ κ.state := hρ_coeff.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρp : ρ ≤ κ.parameter := hρ_coeff.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hamp : ‖fastAmplitudes (pt + v.2)‖ < 2 * κ.amplitude := by
    rw [fastAmplitudes_add]
    have h1 := norm_add_le (fastAmplitudes pt) (fastAmplitudes v.2)
    have h2 := (norm_fastAmplitudes_le v.2).trans_lt hv2
    linarith
  have hst : ‖(pt + v.2).2.2.1‖ < 2 * κ.state := by
    have h1 : ‖(pt + v.2).2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := norm_add_le _ _
    have h2 : ‖v.2.2.2.1‖ < ρ :=
      ((norm_fst_le v.2.2.2).trans ((norm_snd_le v.2.2).trans (norm_snd_le v.2))).trans_lt hv2
    linarith
  have hpar : ‖(pt + v.2).2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
    have hsub : (pt + v.2).2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2 := by
      change pt.2.2.2 + v.2.2.2.2 - complexify S.parameterCenter = _
      abel
    rw [hsub]
    have h1 := norm_add_le (pt.2.2.2 - complexify S.parameterCenter) v.2.2.2.2
    have h2 : ‖v.2.2.2.2‖ < ρ :=
      ((norm_snd_le v.2.2.2).trans ((norm_snd_le v.2.2).trans (norm_snd_le v.2))).trans_lt hv2
    linarith
  have hslot_v : ∀ t, ‖yv.1 t‖ ≤ 3 / 2 * κ.slot := by
    intro t
    have hle := fastSlotShift_slot_norm_le g (fastOmega_pos S).le hν hνN (by positivity) hρ0
      v.1 hv1 y₀ hslot t
    have hmul : (1 + ρ) * (κ.slot / 2) * Real.exp (max (max N 1) (fastOmega S : ℝ) * ρ) ≤
        3 / 2 * κ.slot := by
      have : (1 + ρ) * (κ.slot / 2) * Real.exp (max (max N 1) (fastOmega S : ℝ) * ρ) =
          (κ.slot / 2) * ((1 + ρ) * Real.exp (max (max N 1) (fastOmega S : ℝ) * ρ)) := by ring
      rw [this]
      nlinarith
    exact hle.trans hmul
  obtain ⟨hN_small, hDn_small⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) yv.1
    (fun t => by linarith [hslot_v t]) yv.2
  have hunit_ne := fastPreChart_pole_unit_ne_zero' g (complexOrdinaryPart x)
  have hne : g.ratioUnit (fastExtension D) yv.2 * (1 + ∑ t, Q.numerator t yv.2 * yv.1 t) ≠ 0 := by
    refine mul_ne_zero hunit_ne ?_
    intro h0
    have h1 : ∑ t, Q.numerator t yv.2 * yv.1 t = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hN_small
    norm_num at hN_small
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ := hbin.1
  have hpos2 : 0 < (2 : ℝ) ^ (p - 2) := zpow_pos (by norm_num) _
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le hpos2 hbin1
  have hyinv : yv.1 Q.inverseSlot = Z⁻¹ := by
    dsimp [yv, y₀, B, Q, Y, Z]
    rw [fastSlotShift_inverse g (fastExtension D) (fastOmega S : ℝ) ν v.1
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
      fastSlotAt_inverse_pointAt_zero g (fastChartData A) (fastOmega_pos S) ν hν x]
  have hyinvpos : 0 < ‖yv.1 Q.inverseSlot‖ := by
    rw [hyinv, norm_inv, inv_pos]
    exact hZpos
  have hN' : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t yv.2 * yv.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t yv.2 * yv.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD' : ‖1 + ∑ t, Q.denominator t yv.2 * yv.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t yv.2 * yv.1 t)
    rw [norm_one] at this
    linarith
  have hD_low : 3 / 4 ≤ ‖1 + ∑ t, Q.denominator t yv.2 * yv.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.denominator t yv.2 * yv.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t yv.2 * yv.1 t‖ := by linarith
  have hreg : Q.Regular yv := ⟨norm_pos_iff.mp hyinvpos, norm_pos_iff.mp hDpos⟩
  have hu := fastRatioUnit_lower_ball' g Φ κ (complexOrdinaryPart x) hxc2
  have hunorm : 4096 * κ.cutoff ≤ ‖Q.unit yv.2‖ := le_trans κ.cutoff_small hu
  set c := Q.value yv with hc
  have hcval : c = Q.unit yv.2 * (1 + ∑ t, Q.numerator t yv.2 * yv.1 t) /
      (yv.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t yv.2 * yv.1 t)) := rfl
  have hclow : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    rw [hcval, norm_div, norm_mul, norm_mul]
    rw [le_div_iff₀ (mul_pos hyinvpos hDpos)]
    rw [hyinv, norm_inv]
    have hcut := κ.cutoff_pos
    have h1 : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * (5 / 4)) ≤
        ‖Q.unit yv.2‖ * (3 / 4) := by
      have h2 : (2 : ℝ) ^ (p - 2) * ‖Z‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hZpos]; exact hbin1
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) (by positivity : (0 : ℝ) ≤ 4096 * κ.cutoff))
        (sub_nonneg.mpr h2)]
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * ‖1 + ∑ t, Q.denominator t yv.2 * yv.1 t‖)
        ≤ 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * (5 / 4)) := by gcongr
      _ ≤ ‖Q.unit yv.2‖ * (3 / 4) := h1
      _ ≤ ‖Q.unit yv.2‖ * ‖1 + ∑ t, Q.numerator t yv.2 * yv.1 t‖ := by gcongr
  have hcut : 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) < ‖c‖ := by
    have hcm := fastCutoff_margin' κ.cutoff_pos hclow hc256
    linarith
  have hpf0 : mixedChartPoleFree S (fastFiberOrder ν) c 0 := by
    refine hdisc 0 ?_
    rw [norm_zero]
    exact norm_nonneg _
  refine ⟨hxo, hamp, hst, hpar, fun t => lt_of_le_of_lt (hslot_v t) (by linarith), hne,
    fun _ => ⟨hreg, ⟨hcut, hsec, by simp, hpar, hpf0, hpf0⟩, hdisc⟩,
    fastRatioUnit_room_floor' κ hu⟩

private theorem mixedFastClocks_margin_local {T K : ℝ} (hK : 1 ≤ K) (hT : 64 * K + 68 ≤ T) :
    ∀ p ∈ mixedFastClocks T K 1, Metric.ball p 1 ⊆ mixedFastClocks (T / 2) (K / 2) 17 := by
  intro p hp
  rcases p with ⟨L, W⟩
  change (L, W) ∈ mixedFastStraightClocks T 1 ∪ mixedFastPolygonClocks T K 1 at hp
  have hTr : T < L.re := by
    rcases hp with hs | hg
    · exact hs.1
    · exact hg.1
  have hTw : T < W.re := by
    rcases hp with hs | hg
    · exact hs.2.2
    · exact hg.2.1
  have hT132 : 132 ≤ T := by linarith [hK, hT]
  have hTpos : 0 < T := by linarith
  let r : ℝ := L.re
  let w : ℝ := W.re
  let n : ℝ := ‖L‖
  let m : ℝ := ‖W‖
  have hrn : r ≤ n := by simpa [r, n] using Complex.re_le_norm L
  have hwm : w ≤ m := by simpa [w, m] using Complex.re_le_norm W
  have hrLarge : 132 < r := by dsimp [r] at *; linarith
  have hwLarge : 132 < w := by dsimp [w] at *; linarith
  have hnLarge : 132 < n := lt_of_lt_of_le hrLarge hrn
  have hmLarge : 132 < m := lt_of_lt_of_le hwLarge hwm
  have hell_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by dsimp [n]; linarith [hrn, hTr, hT132])
  have hnp_large : 1 ≤ n := by linarith
  have hmp_large : 1 ≤ m := by linarith
  have hKpos : 0 < K := by linarith
  have hKhalf : 0 ≤ K / 2 := by positivity
  have hRK : K + 2 ≤ r := by dsimp [r] at *; linarith [hK, hT, hTr]
  intro q hq
  rcases q with ⟨L', W'⟩
  change dist (L', W') (L, W) < 1 at hq
  have hqnorm : ‖(L', W') - (L, W)‖ < 1 := by simpa [dist_eq_norm] using hq
  have hLd : ‖L' - L‖ < 1 := by
    have h := (norm_fst_le (x := (L', W') - (L, W))).trans_lt hqnorm
    simpa using h
  have hWd : ‖W' - W‖ < 1 := by
    have h := (norm_snd_le (x := (L', W') - (L, W))).trans_lt hqnorm
    simpa using h
  let rp : ℝ := L'.re
  let wp : ℝ := W'.re
  let np : ℝ := ‖L'‖
  let mp : ℝ := ‖W'‖
  let ell : ℝ := Real.log n
  have hReLd : |rp - r| < 1 := by
    have h := (Complex.abs_re_le_norm (L' - L)).trans_lt hLd
    simpa [rp, r] using h
  have hReWd : |wp - w| < 1 := by
    have h := (Complex.abs_re_le_norm (W' - W)).trans_lt hWd
    simpa [wp, w] using h
  have hReLlo : r - 1 < rp := by have := abs_lt.mp hReLd; linarith
  have hReLhi : rp < r + 1 := by have := abs_lt.mp hReLd; linarith
  have hReWlo : w - 1 < wp := by have := abs_lt.mp hReWd; linarith
  have hReWhi : wp < w + 1 := by have := abs_lt.mp hReWd; linarith
  have hNormLhi : np < n + 1 := by
    dsimp [np, n]
    calc
      ‖L'‖ = ‖(L' - L) + L‖ := by congr 1; abel
      _ ≤ ‖L' - L‖ + ‖L‖ := norm_add_le _ _
      _ < 1 + ‖L‖ := by linarith [hLd]
      _ = ‖L‖ + 1 := by ring
  have hNormWhi : mp < m + 1 := by
    dsimp [mp, m]
    calc
      ‖W'‖ = ‖(W' - W) + W‖ := by congr 1; abel
      _ ≤ ‖W' - W‖ + ‖W‖ := norm_add_le _ _
      _ < 1 + ‖W‖ := by linarith [hWd]
      _ = ‖W‖ + 1 := by ring
  have hNormLlo : n - 1 < np := by
    have h : n < 1 + np := by
      dsimp [n, np]
      calc
        ‖L‖ = ‖(L - L') + L'‖ := by congr 1; abel
        _ ≤ ‖L - L'‖ + ‖L'‖ := norm_add_le _ _
        _ = ‖L' - L‖ + ‖L'‖ := by rw [norm_sub_rev]
        _ < 1 + ‖L'‖ := by linarith [hLd]
    linarith
  have hNormWlo : m - 1 < mp := by
    have h : m < 1 + mp := by
      dsimp [m, mp]
      calc
        ‖W‖ = ‖(W - W') + W'‖ := by congr 1; abel
        _ ≤ ‖W - W'‖ + ‖W'‖ := norm_add_le _ _
        _ = ‖W' - W‖ + ‖W'‖ := by rw [norm_sub_rev]
        _ < 1 + ‖W'‖ := by linarith [hWd]
    linarith
  have hnpos : 0 < n := by linarith
  have hnppos : 0 < np := by linarith
  have hratioPos : 0 < 1 + 1 / n := by positivity
  have hlogRatio : Real.log (1 + 1 / n) ≤ 1 / n := by
    calc
      Real.log (1 + 1 / n) ≤ (1 + 1 / n) - 1 := Real.log_le_sub_one_of_pos hratioPos
      _ = 1 / n := by ring
  have hinv : 1 / n ≤ 1 := (div_le_iff₀ hnpos).2 (by nlinarith [hnp_large])
  have hlogNplus : Real.log (n + 1) = Real.log n + Real.log (1 + 1 / n) := by
    have harg : n + 1 = n * (1 + 1 / n) := by field_simp
    rw [harg, Real.log_mul hnpos.ne' (ne_of_gt hratioPos)]
  have hlogNp : Real.log np ≤ ell + 1 := by
    calc
      Real.log np ≤ Real.log (n + 1) := Real.log_le_log hnppos hNormLhi.le
      _ = Real.log n + Real.log (1 + 1 / n) := hlogNplus
      _ ≤ ell + 1 := by dsimp [ell]; linarith [hlogRatio, hinv]
  have hsumLo : n + m - 2 < np + mp := by linarith [hNormLlo, hNormWlo]
  have hsumHi : np + mp < n + m + 2 := by linarith [hNormLhi, hNormWhi]
  have hProdPert : |((W' * (starRingEnd ℂ) L').re - (W * (starRingEnd ℂ) L).re)| < n + m + 1 := by
    have hconj : (starRingEnd ℂ) L' = (starRingEnd ℂ) L + (starRingEnd ℂ) (L' - L) := by
      calc
        (starRingEnd ℂ) L' = (starRingEnd ℂ) (L + (L' - L)) := by congr 1; abel
        _ = (starRingEnd ℂ) L + (starRingEnd ℂ) (L' - L) := map_add _ _ _
    have hcomplex : W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L =
        (W' - W) * (starRingEnd ℂ) L + W' * (starRingEnd ℂ) (L' - L) := by
      rw [hconj]
      ring
    have hterm₁ : ‖W' - W‖ * n < n := by
      have hn' : 0 < n := hnpos
      nlinarith [mul_lt_mul_of_pos_right hWd hn']
    have hterm₂ : ‖W'‖ * ‖L' - L‖ ≤ (m + 1) := by
      calc
        ‖W'‖ * ‖L' - L‖ ≤ (m + 1) * ‖L' - L‖ :=
          mul_le_mul_of_nonneg_right hNormWhi.le (norm_nonneg _)
        _ ≤ (m + 1) * 1 := mul_le_mul_of_nonneg_left hLd.le (by linarith [hmLarge])
        _ = m + 1 := by ring
    have hconjL : ‖(starRingEnd ℂ) L‖ = n := by simp [n]
    have hconjDiff : ‖(starRingEnd ℂ) (L' - L)‖ = ‖L' - L‖ := by
      simpa using Complex.norm_conj (L' - L)
    have hnorm : ‖W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L‖ < n + m + 1 := by
      calc
        _ = ‖(W' - W) * (starRingEnd ℂ) L + W' * (starRingEnd ℂ) (L' - L)‖ := by rw [hcomplex]
        _ ≤ ‖(W' - W) * (starRingEnd ℂ) L‖ + ‖W' * (starRingEnd ℂ) (L' - L)‖ := norm_add_le _ _
        _ = ‖W' - W‖ * n + ‖W'‖ * ‖L' - L‖ := by rw [norm_mul, norm_mul, hconjL, hconjDiff]
        _ < n + (m + 1) := add_lt_add_of_lt_of_le hterm₁ hterm₂
        _ = n + m + 1 := by ring
    calc
      _ = |(W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L).re| := by simp
      _ ≤ ‖W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L‖ := Complex.abs_re_le_norm _
      _ < n + m + 1 := hnorm
  have hSlarge : K + 33 < 15 * (n + m) := by linarith [hT, hTr, hTw, hrn, hwm]
  have hS35 : 35 < 15 * (n + m) := by linarith [hT132, hTr, hTw, hrn, hwm]
  have hBallarge : T / 2 < rp := by linarith [hT132, hTr, hReLlo]
  have hBwallarge : T / 2 < wp := by linarith [hT132, hTw, hReWlo]
  rcases hp with hs | hg
  · left
    change T < r ∧ n < (2 + 1) * r ∧ T < w at hs
    change T / 2 < rp ∧ np < (2 + 17) * rp ∧ T / 2 < wp
    refine ⟨hBallarge, ?_, hBwallarge⟩
    have hstraightN : n < (2 + 1) * r := hs.2.1
    linarith [hstraightN, hNormLhi, hReLlo, hT132, hTr]
  · right
    simp [mixedFastPolygonClocks] at hg
    simp only [mixedFastPolygonClocks, Set.mem_ofPred_eq]
    refine ⟨hBallarge, hBwallarge, ?_, ?_, ?_⟩
    · have hlog : Real.log np + 1 ≤ ell + 2 := by dsimp [ell]; linarith [hlogNp]
      have hcoef : (K / 2) * (Real.log np + 1) ≤ (K / 2) * (ell + 2) :=
        mul_le_mul_of_nonneg_left hlog hKhalf
      have hpolyB : (K / 2) * (ell + 2) < (r + K) / 2 := by nlinarith [hg.2.2.1]
      have hrK : (r + K) / 2 ≤ r - 1 := by linarith [hRK]
      linarith [hcoef, hpolyB, hrK, hReLlo]
    · have hnewLo : -2 * (n + m) - 1 < (W' * (starRingEnd ℂ) L').re := by
        have h := abs_lt.mp hProdPert
        have hOldAction : -(n + m) < (W * (starRingEnd ℂ) L).re := by
          simpa [Complex.mul_re, n, m] using hg.2.2.2.1
        linarith [hOldAction]
      have houterAction : -17 * (np + mp) < (W' * (starRingEnd ℂ) L').re := by
        linarith [hsumLo, hnewLo, hS35]
      exact houterAction
    · have hlog : Real.log np + 1 ≤ ell + 2 := by dsimp [ell]; linarith [hlogNp]
      have hlogNonneg : 0 ≤ ell := by dsimp [ell]; exact hell_nonneg
      have hcoef₁ : (K / 2) * (Real.log np + 1) ≤ (K / 2) * (ell + 2) :=
        mul_le_mul_of_nonneg_left hlog hKhalf
      have hcoefNonneg : 0 ≤ (K / 2) * (ell + 2) := by positivity
      have hmpNonneg : 0 ≤ mp := norm_nonneg _
      have hLhsUpper : (K / 2) * (Real.log np + 1) * mp ≤
          (K / 2) * (ell + 2) * (m + 1) := by
        calc
          (K / 2) * (Real.log np + 1) * mp ≤ (K / 2) * (ell + 2) * mp :=
            mul_le_mul_of_nonneg_right hcoef₁ hmpNonneg
          _ ≤ (K / 2) * (ell + 2) * (m + 1) :=
            mul_le_mul_of_nonneg_left hNormWhi.le hcoefNonneg
      have hnminus : 0 < n - 1 := by linarith [hnLarge]
      have hwminus : 0 < w - 1 := by linarith [hwLarge]
      have hnprime : 0 < np := hnppos
      have hprod1 : (n - 1) * (w - 1) < np * (w - 1) :=
        mul_lt_mul_of_pos_right hNormLlo hwminus
      have hprod2 : np * (w - 1) < np * wp :=
        mul_lt_mul_of_pos_left hReWlo hnprime
      have hprodLower : n * w - n - w + 1 < np * wp := by nlinarith only [hprod1, hprod2]
      have hRhsLower : n * w - n - w + 1 + 17 * (n + m) - 34 <
          np * wp + 17 * (np + mp) := by
        nlinarith only [hprodLower, hsumLo]
      have hposProduct : 0 ≤ (K / 2) * ell * (m - 1) := by positivity
      have hBltRhs : (K / 2) * (ell + 2) * (m + 1) <
          n * w - n - w + 1 + 17 * (n + m) - 34 := by
        have hInnerE : K * (ell + 1) * m < n * w + (n + m) := by
          simpa [n, m, w, ell] using hg.2.2.2.2
        nlinarith only [hInnerE, hSlarge, hposProduct, hwm]
      exact lt_of_le_of_lt hLhsUpper (lt_trans hBltRhs hRhsLower)

private theorem mixedFastClocks_of_central_shift (P : MixedFastPassage S)
    {c₀ c v₁ : ℂ × ℂ} (hc₀ : c₀ ∈ mixedFastClocks P.threshold P.offset 1)
    (hc : dist c c₀ < 1 / 2) (hv₁ : ‖v₁‖ < 1 / 2) :
    c + v₁ ∈ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 := by
  refine mixedFastClocks_margin_local P.offset_large P.threshold_large c₀ hc₀ ?_
  rw [Metric.mem_ball, dist_eq_norm]
  rw [dist_eq_norm] at hc
  calc
    ‖c + v₁ - c₀‖ = ‖(c - c₀) + v₁‖ := by congr 1; abel
    _ ≤ ‖c - c₀‖ + ‖v₁‖ := norm_add_le _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add hc hv₁
    _ = 1 := by norm_num

private theorem fastBasePres_extractDomain_zero_of_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k))
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hroom : ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x) ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) :
    x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extractDomain 0 := by
  have hrpos := κ.radius_pos
  have hxb4 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hxb
  exact ⟨κ.ball_inside hxb4, hroom⟩

private theorem mixedFastClocks_of_strong_center (P : MixedFastPassage S)
    {c₀ c' : ℂ × ℂ}
    (hLre : 2 * P.threshold < c₀.1.re)
    (hWre : 2 * P.threshold < c₀.2.re)
    (hK : 4 * P.offset * (Real.log ‖c₀.1‖ + 1) < c₀.1.re)
    (hang : ‖c₀.1‖ < (5 / 2 : ℝ) * c₀.1.re ∨
      (0 < (c₀.2 * (starRingEnd ℂ) c₀.1).re ∧
        4 * P.offset * (Real.log ‖c₀.1‖ + 1) * ‖c₀.2‖ ≤ ‖c₀.1‖ * c₀.2.re))
    (hdist : dist c' c₀ < 1 / 2) :
    c' ∈ mixedFastClocks P.threshold P.offset 1 := by
  let L := c₀.1
  let W := c₀.2
  let L' := c'.1
  let W' := c'.2
  have hKpos : 0 < P.offset := lt_of_lt_of_le zero_lt_one P.offset_large
  have hT132 : 132 ≤ P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hTK : P.offset + 33 ≤ P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hnorm_dist : ‖c' - c₀‖ < 1 / 2 := by simpa [dist_eq_norm] using hdist
  have hLd : ‖L' - L‖ < 1 / 2 := lt_of_le_of_lt (norm_fst_le (c' - c₀)) hnorm_dist
  have hWd : ‖W' - W‖ < 1 / 2 := lt_of_le_of_lt (norm_snd_le (c' - c₀)) hnorm_dist
  have hReL : |L'.re - L.re| < 1 / 2 := by
    calc
      |L'.re - L.re| = |(L' - L).re| := by simp
      _ ≤ ‖L' - L‖ := Complex.abs_re_le_norm (L' - L)
      _ < 1 / 2 := hLd
  have hReW : |W'.re - W.re| < 1 / 2 := by
    calc
      |W'.re - W.re| = |(W' - W).re| := by simp
      _ ≤ ‖W' - W‖ := Complex.abs_re_le_norm (W' - W)
      _ < 1 / 2 := hWd
  have hReL_lo : L.re - 1 / 2 < L'.re := by linarith [(abs_lt.mp hReL).1]
  have hReW_lo : W.re - 1 / 2 < W'.re := by linarith [(abs_lt.mp hReW).1]
  have hNormL_lo : ‖L‖ - 1 / 2 < ‖L'‖ := by
    have h1 := norm_sub_norm_le L L'
    rw [norm_sub_rev] at h1
    linarith [h1, hLd]
  have hNormL_hi : ‖L'‖ < ‖L‖ + 1 / 2 := by
    have h1 := norm_sub_norm_le L' L
    linarith [h1, hLd]
  have hNormW_lo : ‖W‖ - 1 / 2 < ‖W'‖ := by
    have h1 := norm_sub_norm_le W W'
    rw [norm_sub_rev] at h1
    linarith [h1, hWd]
  have hNormW_hi : ‖W'‖ < ‖W‖ + 1 / 2 := by
    have h1 := norm_sub_norm_le W' W
    linarith [h1, hWd]
  have hrn : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hwm : W.re ≤ ‖W‖ := Complex.re_le_norm W
  have hTL' : P.threshold < L'.re := by linarith [hLre, hReL_lo, hT132]
  have hTW' : P.threshold < W'.re := by linarith [hWre, hReW_lo, hT132]
  rcases hang with hstraight | ⟨hprod, hdamp⟩
  · left
    change P.threshold < L'.re ∧ ‖L'‖ < (2 + 1) * L'.re ∧ P.threshold < W'.re
    refine ⟨hTL', ?_, hTW'⟩
    linarith [hstraight, hNormL_hi, hReL_lo, hLre, hT132]
  · right
    simp only [mixedFastPolygonClocks, Set.mem_ofPred_eq]
    change P.threshold < L'.re ∧ P.threshold < W'.re ∧
      P.offset * (Real.log ‖L'‖ + 1) < L'.re ∧
      -1 * (‖L'‖ + ‖W'‖) < (W' * (starRingEnd ℂ) L').re ∧
      P.offset * (Real.log ‖L'‖ + 1) * ‖W'‖ < ‖L'‖ * W'.re + 1 * (‖L'‖ + ‖W'‖)
    let n₀ := ‖L‖
    let m₀ := ‖W‖
    let np := ‖L'‖
    let mp := ‖W'‖
    let ell := Real.log n₀
    have hnpos : 0 < n₀ := by dsimp [n₀]; linarith [hLre, hT132, hrn]
    have hnppos : 0 < np := by dsimp [np]; linarith [hLre, hT132, hrn, hNormL_lo]
    have hn1 : 1 ≤ n₀ := by dsimp [n₀]; linarith [hLre, hT132, hrn]
    have hm1 : 1 ≤ m₀ := by dsimp [m₀]; linarith [hWre, hT132, hwm]
    have hell_nonneg : 0 ≤ ell := Real.log_nonneg hn1
    have hratioPos : 0 < 1 + 1 / n₀ := by positivity
    have hlogRatio : Real.log (1 + 1 / n₀) ≤ 1 / n₀ := by
      calc
        Real.log (1 + 1 / n₀) ≤ (1 + 1 / n₀) - 1 := Real.log_le_sub_one_of_pos hratioPos
        _ = 1 / n₀ := by ring
    have hinv : 1 / n₀ ≤ 1 := (div_le_iff₀ hnpos).2 (by nlinarith [hn1])
    have hlogNplus : Real.log (n₀ + 1) = ell + Real.log (1 + 1 / n₀) := by
      have harg : n₀ + 1 = n₀ * (1 + 1 / n₀) := by field_simp
      dsimp [ell]
      rw [harg, Real.log_mul hnpos.ne' (ne_of_gt hratioPos)]
    have hlogNp : Real.log np ≤ ell + 1 := by
      have hhi : np ≤ n₀ + 1 := by dsimp [np, n₀]; linarith [hNormL_hi]
      calc
        Real.log np ≤ Real.log (n₀ + 1) := Real.log_le_log hnppos hhi
        _ = ell + Real.log (1 + 1 / n₀) := hlogNplus
        _ ≤ ell + 1 := by linarith [hlogRatio, hinv]
    have hlog2 : Real.log np + 1 ≤ 2 * (ell + 1) := by linarith [hlogNp, hell_nonneg]
    refine ⟨hTL', hTW', ?_, ?_, ?_⟩
    · have h1 : P.offset * (Real.log np + 1) ≤ 2 * P.offset * (ell + 1) := by
        nlinarith [hKpos, hlog2]
      have hK' : 4 * P.offset * (ell + 1) < L.re := hK
      have hpos_ell : 0 < P.offset * (ell + 1) := by positivity
      linarith [h1, hK', hpos_ell, hReL_lo, hLre, hT132]
    · have hconj : (starRingEnd ℂ) L' = (starRingEnd ℂ) L + (starRingEnd ℂ) (L' - L) := by
        calc
          (starRingEnd ℂ) L' = (starRingEnd ℂ) (L + (L' - L)) := by congr 1; abel
          _ = (starRingEnd ℂ) L + (starRingEnd ℂ) (L' - L) := map_add _ _ _
      have hcomplex : W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L =
          (W' - W) * (starRingEnd ℂ) L + W' * (starRingEnd ℂ) (L' - L) := by
        rw [hconj]; ring
      have hconjL : ‖(starRingEnd ℂ) L‖ = n₀ := by simp [n₀]
      have hconjDiff : ‖(starRingEnd ℂ) (L' - L)‖ = ‖L' - L‖ := by
        simpa using Complex.norm_conj (L' - L)
      have hnorm : ‖W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L‖ ≤
          (1 / 2) * n₀ + mp * (1 / 2) := by
        calc
          ‖W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L‖
            = ‖(W' - W) * (starRingEnd ℂ) L + W' * (starRingEnd ℂ) (L' - L)‖ := by rw [hcomplex]
          _ ≤ ‖(W' - W) * (starRingEnd ℂ) L‖ + ‖W' * (starRingEnd ℂ) (L' - L)‖ := norm_add_le _ _
          _ = ‖W' - W‖ * n₀ + mp * ‖L' - L‖ := by
            dsimp [mp]; rw [norm_mul, norm_mul, hconjL, hconjDiff]
          _ ≤ (1 / 2) * n₀ + mp * (1 / 2) := add_le_add
            (mul_le_mul_of_nonneg_right hWd.le hnpos.le)
            (mul_le_mul_of_nonneg_left hLd.le (norm_nonneg W'))
      have hre_diff : -((1 / 2) * n₀ + mp * (1 / 2)) ≤
          (W' * (starRingEnd ℂ) L').re - (W * (starRingEnd ℂ) L).re := by
        have habs : |(W' * (starRingEnd ℂ) L' - W * (starRingEnd ℂ) L).re| ≤
            (1 / 2) * n₀ + mp * (1 / 2) :=
          (Complex.abs_re_le_norm _).trans hnorm
        have := (abs_le.mp habs).1
        simpa using this
      dsimp [np, mp, n₀] at hre_diff ⊢
      linarith [hre_diff, hprod, hNormL_lo, hNormW_lo, hLre, hWre, hT132, hrn, hwm]
    · have hmp_le : mp ≤ 2 * m₀ := by dsimp [mp, m₀]; linarith [hNormW_hi, hm1]
      have hcoef : P.offset * (Real.log np + 1) ≤ P.offset * (2 * (ell + 1)) :=
        mul_le_mul_of_nonneg_left hlog2 hKpos.le
      have hcoef_nn : 0 ≤ P.offset * (2 * (ell + 1)) := by positivity
      have hLhs : P.offset * (Real.log np + 1) * mp ≤ 4 * P.offset * (ell + 1) * m₀ := by
        calc
          P.offset * (Real.log np + 1) * mp ≤ P.offset * (2 * (ell + 1)) * mp :=
            mul_le_mul_of_nonneg_right hcoef (norm_nonneg W')
          _ ≤ P.offset * (2 * (ell + 1)) * (2 * m₀) :=
            mul_le_mul_of_nonneg_left hmp_le hcoef_nn
          _ = 4 * P.offset * (ell + 1) * m₀ := by ring
      have hdamp' : 4 * P.offset * (ell + 1) * m₀ ≤ n₀ * W.re := hdamp
      have hn_half : 0 < n₀ - 1 / 2 := by dsimp [n₀]; linarith [hn1]
      have hw_half : 0 < W.re - 1 / 2 := by linarith [hWre, hT132]
      have hprod1 : (n₀ - 1 / 2) * (W.re - 1 / 2) < np * (W.re - 1 / 2) :=
        mul_lt_mul_of_pos_right hNormL_lo hw_half
      have hprod2 : np * (W.re - 1 / 2) < np * W'.re :=
        mul_lt_mul_of_pos_left hReW_lo hnppos
      have hm_lo : W.re - 1 / 2 < mp := by dsimp [mp]; linarith [hNormW_lo, hwm]
      have hn_lo : n₀ - 1 / 2 < np := hNormL_lo
      nlinarith [hLhs, hdamp', hprod1, hprod2, hm_lo, hn_lo, hn1]

private theorem lipschitz_on_closedBall_two_radius {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) {f : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius))) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let center : ComplexSpace n := fun i => (b i : ℂ)
  let U : Set (ComplexSpace n) := Metric.ball center (4 * κ.radius)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hrpos : 0 < κ.radius := κ.radius_pos
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty := ⟨center, Metric.mem_closedBall_self (by positivity)⟩
  have hK_sub : Kset ⊆ U := fun w hw =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith))
  have hf_fderiv : ContinuousOn (fderiv ℂ f) U :=
    (hf.contDiffOn_of_completeSpace (n := 1)).continuousOn_fderiv_of_isOpen
      Metric.isOpen_ball le_rfl
  obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty (hf_fderiv.mono hK_sub).norm
  refine ⟨‖fderiv ℂ f w₀‖, norm_nonneg _, fun w hw w' hw' => ?_⟩
  exact (convex_closedBall center (2 * κ.radius)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun z hz => (hf z (hK_sub hz)).differentiableAt)
    (fun z hz => hw₀ hz) hw' hw

private theorem exists_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ L_bg : ℝ, 0 ≤ L_bg ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ∀ l : Fin m,
            ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
              L_bg * ‖w - w'‖ := by
  classical
  have h_each : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
    intro l
    apply lipschitz_on_closedBall_two_radius κ
    exact ((fastExtension D).background_analytic l).mono
      (fun w hw => (κ.ball_inside hw).1.1.1)
  choose L hL_nonneg hL_lip using h_each
  refine ⟨∑ l : Fin m, L l, Finset.sum_nonneg (fun l _ => hL_nonneg l),
    fun w hw w' hw' l => ?_⟩
  have hle : L l ≤ ∑ i : Fin m, L i :=
    Finset.single_le_sum (fun i _ => hL_nonneg i) (Finset.mem_univ l)
  exact (hL_lip l w hw w' hw').trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private theorem exists_clock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ L_clk : ℝ, 0 ≤ L_clk ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ∀ c : Fin 2,
            ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤
              L_clk * ‖w - w'‖ := by
  have h0 : AnalyticOnNhd ℂ (((fastChartData A).clock 0).value)
      (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius)) :=
    ((fastChartData A).clock 0).analytic.mono (fun w hw => (κ.ball_inside hw).1.1.2)
  have h1 : AnalyticOnNhd ℂ (((fastChartData A).clock 1).value)
      (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius)) :=
    ((fastChartData A).clock 1).analytic.mono (fun w hw => (κ.ball_inside hw).1.2)
  obtain ⟨L₀, hL₀, hlip₀⟩ := lipschitz_on_closedBall_two_radius κ h0
  obtain ⟨L₁, hL₁, hlip₁⟩ := lipschitz_on_closedBall_two_radius κ h1
  refine ⟨max L₀ L₁, le_trans hL₀ (le_max_left _ _), fun w hw w' hw' c => ?_⟩
  fin_cases c
  · exact (hlip₀ w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_left L₀ L₁) (norm_nonneg _))
  · exact (hlip₁ w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_right L₀ L₁) (norm_nonneg _))

private theorem norm_complexOrdinaryPart_sub_le (x x₀ : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).mpr (fun i => ?_)
  change ‖(x - x₀) (Fin.castAdd k i)‖ ≤ ‖x - x₀‖
  exact norm_le_pi_norm (x - x₀) (Fin.castAdd k i)

private theorem norm_complexFreePart_sub_le (x x₀ : ComplexSpace (n + k)) :
    ∀ l : Fin k, ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ ‖x - x₀‖ := by
  intro l
  change ‖(x - x₀) (Fin.natAdd n l)‖ ≤ ‖x - x₀‖
  exact norm_le_pi_norm (x - x₀) (Fin.natAdd n l)

private theorem fastCentral_ball_motion_scales {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) {ε_target : ℝ}
    (hε_pos : 0 < ε_target) (hε_le : ε_target ≤ 1) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ ε_target ∧ ε₀ ≤ κ.radius / 2 ∧
      ∀ Wb : ℝ, 1 ≤ Wb → ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, g.leadingNode 1 ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ Wb) →
        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * Wb) ^ (m + 1)),
          ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < κ.radius / 2 ∧
          complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
          dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 < 1 / 2 ∧
          (∀ l : Fin m,
            ‖(fastExtension D).background (complexOrdinaryPart x) l -
              (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ ε_target) ∧
          (∀ l : Fin m, g.leadingNode 1 ≤ l →
            ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε_target) := by
  obtain ⟨L_bg, hL_bg, hbg_lip⟩ := exists_background_lipschitz κ
  obtain ⟨L_clk, hL_clk, hclk_lip⟩ := exists_clock_lipschitz κ
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc_nonneg : 0 ≤ Sc :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  let S_clk : ℝ := (∑ l : Fin m, |g.clockRow 0 l|) + (∑ l : Fin m, |g.clockRow 1 l|) + L_clk
  have hS_clk_nonneg : 0 ≤ S_clk := by
    dsimp [S_clk]
    have h0 : 0 ≤ ∑ l : Fin m, |g.clockRow 0 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
    have h1 : 0 ≤ ∑ l : Fin m, |g.clockRow 1 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
    linarith
  let ε_clk : ℝ := 1 / (4 * (1 + S_clk))
  have hε_clk_pos : 0 < ε_clk := by dsimp [ε_clk]; positivity
  let ε₀ : ℝ := min ε_clk (min (κ.radius / 2) ε_target)
  let C₀ : ℝ := 4 * (1 + Sc) * (L_bg + 1)
  have hrpos : 0 < κ.radius := κ.radius_pos
  have hε₀_pos : 0 < ε₀ := lt_min hε_clk_pos (lt_min (by positivity) hε_pos)
  have hε₀_clk : ε₀ ≤ ε_clk := min_le_left _ _
  have hε₀_rad : ε₀ ≤ κ.radius / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_tar : ε₀ ≤ ε_target := (min_le_right _ _).trans (min_le_right _ _)
  have hC₀_1 : 1 ≤ C₀ := by dsimp [C₀]; nlinarith [hSc_nonneg, hL_bg]
  have hC₀_scale : 4 * (1 + Sc) * (L_bg + 1) ≤ C₀ := le_rfl
  refine ⟨C₀, ε₀, hC₀_1, hε₀_pos, hε₀_tar, hε₀_rad,
    fun Wb hWb x₀ hx₀ hsc x hx => ?_⟩
  have hCW_ge_1 : 1 ≤ C₀ * Wb := one_le_mul_of_one_le_of_one_le hC₀_1 hWb
  have hpow_ge_1 : 1 ≤ (C₀ * Wb) ^ (m + 1) := one_le_pow₀ hCW_ge_1
  have hpow_pos : 0 < (C₀ * Wb) ^ (m + 1) := lt_of_lt_of_le zero_lt_one hpow_ge_1
  have hx_norm : ‖x - x₀‖ < ε₀ / (C₀ * Wb) ^ (m + 1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hrad_div_le : ε₀ / (C₀ * Wb) ^ (m + 1) ≤ ε₀ :=
    div_le_self hε₀_pos.le hpow_ge_1
  have hx_lt_ε₀ : ‖x - x₀‖ < ε₀ := lt_of_lt_of_le hx_norm hrad_div_le
  have hord_diff : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < κ.radius / 2 :=
    (norm_complexOrdinaryPart_sub_le x x₀).trans_lt (hx_lt_ε₀.trans_le hε₀_rad)
  have hord2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    rw [Metric.mem_ball]
    calc
      dist (complexOrdinaryPart x) (fun i => (b i : ℂ))
        ≤ dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) +
            dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) :=
        dist_triangle _ _ _
      _ = ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
            dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) := by rw [dist_eq_norm]
      _ < κ.radius / 2 + κ.radius := add_lt_add hord_diff (Metric.mem_ball.mp hx₀)
      _ < 2 * κ.radius := by linarith
  have hx₀_cb2 : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₀)
  have hx_cb2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hord2
  let δ : ℝ := (L_bg + 1) * ‖x - x₀‖
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have hB_δ : ∀ l : Fin m,
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
        (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ δ := by
    intro l
    calc
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
          (fastExtension D).background (complexOrdinaryPart x₀) l‖
        ≤ L_bg * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
        hbg_lip _ hx_cb2 _ hx₀_cb2 l
      _ ≤ (L_bg + 1) * ‖x - x₀‖ := by
        have := norm_complexOrdinaryPart_sub_le x x₀
        nlinarith [norm_nonneg (complexOrdinaryPart x - complexOrdinaryPart x₀)]
  have hX_δ : ∀ l : Fin k, g.leadingNode 1 ≤ F.freeNode l →
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ δ := by
    intro l _
    calc
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ 1 * ‖x - x₀‖ := by
        simpa using norm_complexFreePart_sub_le x x₀ l
      _ ≤ (L_bg + 1) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let Q : ℝ := 4 * (1 + Sc) * Wb
  have hL1_le_CW : L_bg + 1 ≤ C₀ * Wb := by
    have h1 : 1 * (L_bg + 1) ≤ 4 * (1 + Sc) * (L_bg + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L_bg + 1 ≤ C₀ := by linarith [h1, hC₀_scale]
    nlinarith [hWb, hL_bg]
  have hQ_le_CW : Q ≤ C₀ * Wb := by
    dsimp [Q]
    have h1 : 4 * (1 + Sc) * 1 ≤ 4 * (1 + Sc) * (L_bg + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4 * (1 + Sc) ≤ C₀ := by linarith [h1, hC₀_scale]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hQm_le : (L_bg + 1) * Q ^ m ≤ (C₀ * Wb) ^ (m + 1) := by
    calc
      (L_bg + 1) * Q ^ m ≤ (C₀ * Wb) * (C₀ * Wb) ^ m :=
        mul_le_mul hL1_le_CW (pow_le_pow_left₀ (by dsimp [Q]; positivity) hQ_le_CW m)
          (by dsimp [Q]; positivity) (by positivity)
      _ = (C₀ * Wb) ^ (m + 1) := by rw [pow_succ']
  have hδQ_le_ε₀ : δ * Q ^ m ≤ ε₀ := by
    calc
      δ * Q ^ m = ‖x - x₀‖ * ((L_bg + 1) * Q ^ m) := by dsimp [δ]; ring
      _ ≤ (ε₀ / (C₀ * Wb) ^ (m + 1)) * (C₀ * Wb) ^ (m + 1) :=
        mul_le_mul hx_norm.le hQm_le (by dsimp [Q]; positivity) (by positivity)
      _ = ε₀ := div_mul_cancel₀ ε₀ hpow_pos.ne'
  have hδ_le_ε₀ : δ ≤ ε₀ := by
    have hQ1 : 1 ≤ Q := by dsimp [Q]; nlinarith [hSc_nonneg, hWb]
    have hQm1 : 1 ≤ Q ^ m := one_le_pow₀ hQ1
    calc
      δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left hQm1 hδ_nonneg
      _ ≤ ε₀ := hδQ_le_ε₀
  have hsmall : δ * Q ^ m ≤ 1 := hδQ_le_ε₀.trans (hε₀_tar.trans hε_le)
  have hZ_pert := flagScaleVector_perturb F (g.leadingNode 1) hWb hδ_nonneg hsc hB_δ hX_δ hsmall
  have hclk_each : ∀ c : Fin 2,
      ‖flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x -
        flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x₀‖ <
        1 / 2 := by
    intro c
    have hlead_ge : g.leadingNode 1 ≤ g.leadingNode c := by
      fin_cases c
      · have hdom : g.leadingNode 1 < g.leadingNode 0 := by
          simpa [otherMixedClock] using g.dominant_earlier
        exact hdom.le
      · exact le_rfl
    have hterm : ∀ l : Fin m,
        ‖(g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ ≤
          |g.clockRow c l| * ε₀ := by
      intro l
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hlt : l < g.leadingNode c
      · have hzero : g.clockRow c l = 0 := g.leading_before c l hlt
        rw [hzero, abs_zero, zero_mul, zero_mul]
      · have hge : g.leadingNode 1 ≤ l := hlead_ge.trans (le_of_not_gt hlt)
        exact mul_le_mul_of_nonneg_left ((hZ_pert l hge).trans hδQ_le_ε₀) (abs_nonneg _)
    have hsum_le : ‖∑ l : Fin m, (g.clockRow c l : ℂ) *
          (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ ≤
        (∑ l : Fin m, |g.clockRow c l|) * ε₀ := by
      calc
        ‖∑ l : Fin m, (g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖
          ≤ ∑ l : Fin m, ‖(g.clockRow c l : ℂ) *
              (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |g.clockRow c l| * ε₀ := Finset.sum_le_sum (fun l _ => hterm l)
        _ = (∑ l : Fin m, |g.clockRow c l|) * ε₀ := (Finset.sum_mul _ _ _).symm
    have hrem_le : ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
        ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ L_clk * ε₀ := by
      calc
        ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖
          ≤ L_clk * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
          hclk_lip _ hx_cb2 _ hx₀_cb2 c
        _ ≤ L_clk * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_left (norm_complexOrdinaryPart_sub_le x x₀) hL_clk
        _ ≤ L_clk * ε₀ := mul_le_mul_of_nonneg_left hx_lt_ε₀.le hL_clk
    have hsplit : flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x -
        flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x₀ =
        (∑ l : Fin m, (g.clockRow c l : ℂ) *
          (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)) +
        (((fastChartData A).clock c).value (complexOrdinaryPart x) -
          ((fastChartData A).clock c).value (complexOrdinaryPart x₀)) := by
      rw [fast_clock_decompose g (fastChartData A) c x,
        fast_clock_decompose g (fastChartData A) c x₀]
      have hsum_sub : (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales (fastExtension D) x l) -
          (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales (fastExtension D) x₀ l) =
          ∑ l : Fin m, (g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      linear_combination hsum_sub
    have hrow_le : ∑ l : Fin m, |g.clockRow c l| ≤
        (∑ l : Fin m, |g.clockRow 0 l|) + (∑ l : Fin m, |g.clockRow 1 l|) := by
      have h0 : 0 ≤ ∑ l : Fin m, |g.clockRow 0 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
      have h1 : 0 ≤ ∑ l : Fin m, |g.clockRow 1 l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
      fin_cases c <;> (dsimp; linarith)
    have hS_pos : 0 < 1 + S_clk := by linarith [hS_clk_nonneg]
    have hε_bound : (1 + S_clk) * ε₀ ≤ 1 / 4 := by
      calc
        (1 + S_clk) * ε₀ ≤ (1 + S_clk) * ε_clk :=
          mul_le_mul_of_nonneg_left hε₀_clk hS_pos.le
        _ = 1 / 4 := by
          dsimp [ε_clk]
          field_simp [hS_pos.ne']
    calc
      ‖flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x -
          flagComplexClock (fastExtension D) (A.clockExpression c) ((fastChartData A).clock c) x₀‖
        ≤ ‖∑ l : Fin m, (g.clockRow c l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ +
          ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ (∑ l : Fin m, |g.clockRow c l|) * ε₀ + L_clk * ε₀ := add_le_add hsum_le hrem_le
      _ ≤ S_clk * ε₀ := by
        dsimp [S_clk]
        nlinarith [hε₀_pos]
      _ < (1 + S_clk) * ε₀ := by nlinarith [hε₀_pos]
      _ ≤ 1 / 4 := hε_bound
      _ < 1 / 2 := by norm_num
  have hdist_clk : dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 < 1 / 2 := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simpa [dist_eq_norm, MixedChartData.point, otherMixedClock] using hclk_each 0
    · simpa [dist_eq_norm, MixedChartData.point] using hclk_each 1
  refine ⟨hord_diff, hord2, hdist_clk,
    fun l => (hB_δ l).trans (hδ_le_ε₀.trans hε₀_tar),
    fun l hl => (hZ_pert l hl).trans (hδQ_le_ε₀.trans hε₀_tar)⟩

private theorem exp_ge_mul_pow_eventually_local (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private theorem exp_div_one_add_pow_eventually_ge_local' (p : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B ≤ Real.exp x / (1 + x) ^ p := by
  obtain ⟨x₀, hx₀1, hx₀⟩ := exp_ge_mul_pow_eventually_local p (B * (2 : ℝ) ^ p)
  refine ⟨x₀, hx₀1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hx₀1.trans hx
  have hden_pos : 0 < (1 + x) ^ p := pow_pos (by linarith) p
  rw [le_div_iff₀ hden_pos]
  have hden_le : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  rcases le_or_gt 0 B with hB | hB
  · calc
      B * (1 + x) ^ p ≤ B * (2 * x) ^ p := mul_le_mul_of_nonneg_left hden_le hB
      _ = B * (2 : ℝ) ^ p * x ^ p := by rw [mul_pow]; ring
      _ ≤ Real.exp x := hx₀ x hx
  · have hneg : B * (1 + x) ^ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB.le hden_pos.le
    linarith [Real.exp_pos x]

private theorem exists_clock_box_bound_local {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius), ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self (by linarith [κ.radius_pos])⟩
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      match c with
      | ⟨0, _⟩ => exact hord.1.1.2
      | ⟨1, _⟩ => exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  match c with
  | ⟨0, _⟩ => exact (hB₀ w hw).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  | ⟨1, _⟩ => exact (hB₁ w hw).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private theorem charge_sideWeight_le_fastExtraWeight_local {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    4 * ∑ l : Fin m, |if l = g.leadingNode 1 then 0
      else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤ fastExtraWeight g := by
  have hpos : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hle : ∑ l : Fin m, |if l = g.leadingNode 1 then 0
      else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
        (∑ l : Fin m, |g.clockRow 1 l|) / g.leadingCoeff 1 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun l _ => ?_)
    split_ifs
    · rw [abs_zero]
      exact div_nonneg (abs_nonneg _) hpos.le
    · rw [abs_div]
      change |g.clockRow 1 l| / |g.leadingCoeff 1| ≤ |g.clockRow 1 l| / g.leadingCoeff 1
      rw [abs_of_pos hpos]
  have hmain := fastExtraWeight_ge_clockRow_sum g
  have h4 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
  have hrew : 4 * ((∑ l : Fin m, |g.clockRow 1 l|) / g.leadingCoeff 1) =
      4 * (∑ l : Fin m, |g.clockRow 1 l|) / g.leadingCoeff 1 := by ring
  linarith

private def laterGapComparisons_local (m : ℕ) (a : Fin m) (g₀ : ℝ) :
    List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun b' => decide (a < b'))).map (fun b' => (gapExpression a b', g₀))

private theorem laterGapComparisons_chart_local {a : Fin m} {g₀ : ℝ} :
    ∀ e ∈ laterGapComparisons_local m a g₀, ChartComparison e := by
  intro e he
  simp only [laterGapComparisons_local, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨b', hab, rfl⟩ := he
  exact Or.inr ⟨a, b', hab, rfl⟩

private theorem ready_laterGapComparisons_local {P : FreePath F} {a : Fin m} {g₀ u : ℝ}
    (h : (⟨laterGapComparisons_local m a g₀⟩ : RateThreshold m).Ready P u) :
    ∀ b' : Fin m, a < b' → g₀ ≤ P.referenceLog a u - P.referenceLog b' u := by
  intro b' hab
  have hmem : (gapExpression a b', g₀) ∈ laterGapComparisons_local m a g₀ := by
    simp only [laterGapComparisons_local, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨b', hab, rfl⟩
  have heval := h _ hmem
  change g₀ ≤ P.referenceLog a u + -1 * P.referenceLog b' u at heval
  linarith

private theorem sum_leading_split_local (c : Space m) (lead : Fin m)
    (hlow : ∀ l, l < lead → c l = 0) (Z : Fin m → ℂ) :
    ∑ l : Fin m, (c l : ℂ) * Z l =
      (c lead : ℂ) * Z lead + ∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lead)]
  congr 1
  symm
  apply Finset.sum_subset
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.mpr ⟨hl.ne', Finset.mem_univ l⟩
  · intro l hl hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hlt : l < lead := lt_of_le_of_ne (le_of_not_gt hnot) hl
    simp [hlow l hlt]

private theorem clock_norm_approx_local {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (herr : G.error.value z.re ≤ 1)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀)
    (hlog_lead : 1 + Real.log (max 1 (64 * R₀ / c lead)) ≤ P.referenceLog lead z.re)
    (hgap : ∀ l : Fin m, lead < l →
      2 + Real.log (max 1 (64 * (∑ q : Fin m, |c q|) / c lead)) ≤
        P.referenceLog lead z.re - P.referenceLog l z.re) :
    ‖(∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
        (c lead : ℂ) * (G.determination sign j).scale lead z‖ ≤
      (1 / 32 : ℝ) * ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖ := by
  let B := G.determination sign j
  let u := z.re
  let Z : Fin m → ℂ := fun l => B.scale l z
  have hlead_norm : ‖(c lead : ℂ) * Z lead‖ = c lead * ‖Z lead‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlead_pos.le]
  have hZlead_norm : ‖Z lead‖ = Real.exp ((B.logarithm lead z).re) := by
    simp [Z, BandDetermination.scale, Complex.norm_exp]
  have hang_lead := G.angular_real sign j lead z hj hz
  have hre_lead_lower : P.referenceLog lead u - 1 ≤ (B.logarithm lead z).re := by
    have h1 := (abs_le.mp hang_lead).1
    linarith
  have hrem_bound : ‖rem‖ ≤ (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    have hmax_pos : 0 < max 1 (64 * R₀ / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp_le : max 1 (64 * R₀ / c lead) ≤ ‖Z lead‖ := by
      rw [hZlead_norm, ← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr (by linarith [hlog_lead, hre_lead_lower])
    have hdiv_le : 64 * R₀ / c lead ≤ ‖Z lead‖ := (le_max_right _ _).trans hexp_le
    have hmul : 64 * R₀ ≤ c lead * ‖Z lead‖ := by
      have := (div_le_iff₀ hlead_pos).mp hdiv_le
      linarith
    linarith
  let Sc : ℝ := ∑ q : Fin m, |c q|
  have hSc_pos : 0 < Sc := by
    have hle : |c lead| ≤ Sc :=
      Finset.single_le_sum (fun q _ => abs_nonneg (c q)) (Finset.mem_univ lead)
    linarith [abs_of_pos hlead_pos]
  have hlater_term : ∀ l ∈ Finset.univ.filter (lead < ·),
      ‖(c l : ℂ) * Z l‖ ≤ |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hjl : j ≤ l := hj.trans hl.le
    have hang_l := G.angular_real sign j l z hjl hz
    have hre_l_upper : (B.logarithm l z).re ≤ P.referenceLog l u + 1 := by
      have h2 := (abs_le.mp hang_l).2
      linarith
    have hgap_l := hgap l hl
    have hmax_pos : 0 < max 1 (64 * Sc / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hre_ineq : (B.logarithm l z).re + Real.log (max 1 (64 * Sc / c lead)) ≤
        (B.logarithm lead z).re := by
      linarith
    have hexp_ineq : ‖Z l‖ * max 1 (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      have hZl_norm : ‖Z l‖ = Real.exp ((B.logarithm l z).re) := by
        simp [Z, BandDetermination.scale, Complex.norm_exp]
      rw [hZl_norm, hZlead_norm, ← Real.exp_log hmax_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hre_ineq
    have hZl_mul : ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      calc
        ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z l‖ * max 1 (64 * Sc / c lead) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
        _ ≤ ‖Z lead‖ := hexp_ineq
    have hZl_bound : ‖Z l‖ ≤ (c lead / (64 * Sc)) * ‖Z lead‖ := by
      have hpos : 0 < 64 * Sc / c lead := by positivity
      have h1 : ‖Z l‖ ≤ ‖Z lead‖ / (64 * Sc / c lead) := (le_div_iff₀ hpos).mpr hZl_mul
      have h2 : ‖Z lead‖ / (64 * Sc / c lead) = (c lead / (64 * Sc)) * ‖Z lead‖ := by
        field_simp
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hZl_bound (abs_nonneg _)
  have hlater_sum : ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
      (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    calc
      ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
          ∑ l ∈ Finset.univ.filter (lead < ·), ‖(c l : ℂ) * Z l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) :=
          Finset.sum_le_sum hlater_term
      _ ≤ ∑ l : Fin m, |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro l
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
      _ = Sc * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          dsimp [Sc]
          rw [Finset.sum_mul]
      _ = (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
          have : Sc ≠ 0 := hSc_pos.ne'
          field_simp
  have hsplit : (∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead =
      (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) + rem := by
    rw [sum_leading_split_local c lead hlow Z]
    ring
  change ‖(∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead‖ ≤
    (1 / 32 : ℝ) * ‖(c lead : ℂ) * Z lead‖
  rw [hsplit, hlead_norm]
  linarith [norm_add_le (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) rem,
    hlater_sum, hrem_bound]

private theorem positive_cos_phase_bound_local' {θ : ℝ} (hcos : 0 < Real.cos θ)
    (hbound : |θ| < 3 * Real.pi / 2) : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · by_contra h
    have hθ : θ ≤ -(Real.pi / 2) := le_of_not_gt h
    have hneg : Real.pi / 2 ≤ -θ := by linarith
    have hup : -θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).1
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hneg hup
    have hp : 0 < Real.cos (-θ) := by simpa only [Real.cos_neg] using hcos
    linarith
  · by_contra h
    have hθ : Real.pi / 2 ≤ θ := le_of_not_gt h
    have hup : θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).2
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hθ hup
    linarith

private theorem positive_cos_phase_propagates_local' {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
  · have hba : b ≤ a := (le_total b a).resolve_right hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx

private theorem atHeight_re_cov_local (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem signedHeight_atHeight_cov_local (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_signedHeight_cov_local (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_mem_band_iff_cov_local {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, atHeight_re_cov_local, signedHeight_atHeight_cov_local]

private theorem retained_phase_principal_on_band {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {i kb : Fin m} {z : ℂ} (hik : i ≤ kb)
    (hz : z ∈ (G.room sign i).domain) (herror : G.error.value z.re ≤ (1 / 4 : ℝ)) :
    ((G.determination sign i).logarithm kb z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let u := z.re
  have hroomstart : (G.room sign i).start < u := hz.1
  have hratekPos : 0 < P.rate kb u :=
    lt_of_lt_of_le (div_pos (by linarith [G.reference_positive sign i kb u hroomstart])
      G.constant_positive) (G.real_rate_bounds sign i kb u hroomstart).1
  have hcosRoom (w : ℂ) (hw : w ∈ (G.room sign i).domain) :
      0 < Real.cos ((G.determination sign i).logarithm kb w).im := by
    have hlog := G.reference_positive sign i kb w.re hw.1
    have hden : 0 < (1 + P.referenceLog kb w.re) ^ G.bufferPower := pow_pos (by linarith) _
    have hnum : 0 < P.scale kb w.re := Real.exp_pos _
    have hre : 0 < ((G.determination sign i).scale kb w).re :=
      (div_pos hnum hden).trans_le (G.retained_buffer sign i kb w hik hw)
    change 0 < (Complex.exp ((G.determination sign i).logarithm kb w)).re at hre
    rw [Complex.exp_re] at hre
    by_contra hcos
    have hnonpos : Real.exp ((G.determination sign i).logarithm kb w).re *
        Real.cos ((G.determination sign i).logarithm kb w).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos ((G.determination sign i).logarithm kb w).re).le (le_of_not_gt hcos)
    linarith
  let gp := (G.room sign i).good u
  have hsmall := (G.room sign i).collar_small u hroomstart
  have hcollar := (G.room sign i).collar_positive u hroomstart
  have hwidth := (G.room sign i).side_positive u hroomstart
  have horder := (G.room sign i).ordered u hroomstart
  have hgoodLower : (G.room sign i).lower u < gp :=
    horder.1.trans (sub_lt_self _ hcollar)
  have hgoodUpper : gp < (G.room sign i).upper u := by
    have h₁ : gp < gp + (G.room sign i).collarWidth u := by linarith
    have h₂ := horder.2.1
    have h₃ : (G.room sign i).side u - (G.room sign i).sideWidth u <
        (G.room sign i).side u + (G.room sign i).sideWidth u := by linarith
    exact h₁.trans (h₂.trans (h₃.trans horder.2.2))
  have hwgood : atHeight sign u gp ∈ (G.room sign i).domain :=
    (atHeight_mem_band_iff_cov_local (G.room sign i) u gp).2 ⟨hroomstart, hgoodLower, hgoodUpper⟩
  let wgood := atHeight sign u gp
  let θi := ((G.determination sign i).logarithm i wgood).im
  have hgoodphase := G.good_phase sign i u hroomstart
  have hθiabs : |θi| < Real.pi / 2 := by
    cases sign with
    | false =>
        have hneg : θi < 0 := by simpa [θi, wgood, gp, lateralSign] using hgoodphase.1
        rw [abs_of_neg hneg]
        simpa [θi, wgood, gp, lateralSign] using hgoodphase.2
    | true =>
        have hpos : 0 < θi := by simpa [θi, wgood, gp, lateralSign] using hgoodphase.1
        rw [abs_of_pos hpos]
        simpa [θi, wgood, gp, lateralSign] using hgoodphase.2
  have hrateiPos : 0 < P.rate i u := G.rates_positive sign i u hroomstart
  have hanglei := G.angular_imaginary sign i i wgood le_rfl hwgood
  have himg : wgood.im = lateralSign sign * gp := by simp [wgood, atHeight]
  have hlateralAbs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have himgAbs : |wgood.im| = gp := by
    rw [himg, abs_mul, hlateralAbs, one_mul, abs_of_pos hsmall.1]
  have hangleiBound : |θi - wgood.im * P.rate i u| ≤ (1 / 4 : ℝ) * (gp * P.rate i u) := by
    calc
      |θi - wgood.im * P.rate i u| ≤ G.error.value u * |wgood.im| * P.rate i u := by
        simpa [θi, wgood, atHeight, u] using hanglei
      _ = G.error.value u * (gp * P.rate i u) := by rw [himgAbs]; ring
      _ ≤ (1 / 4 : ℝ) * (gp * P.rate i u) :=
        mul_le_mul_of_nonneg_right herror (mul_nonneg hsmall.1.le hrateiPos.le)
  have hprodAbs : |wgood.im * P.rate i u| = gp * P.rate i u := by
    rw [abs_mul, himgAbs, abs_of_pos hrateiPos]
  have htrianglei : gp * P.rate i u ≤ |θi| + |wgood.im * P.rate i u - θi| := by
    calc
      gp * P.rate i u = |wgood.im * P.rate i u| := hprodAbs.symm
      _ = |(wgood.im * P.rate i u - θi) + θi| := by congr 1; ring
      _ ≤ |θi| + |wgood.im * P.rate i u - θi| := by
        simpa [add_comm] using abs_add_le (wgood.im * P.rate i u - θi) θi
  have hdiffi : |wgood.im * P.rate i u - θi| ≤ (1 / 4 : ℝ) * (gp * P.rate i u) := by
    simpa [abs_sub_comm] using hangleiBound
  have hgoodRate : gp * P.rate i u < 2 * Real.pi / 3 := by
    linarith [htrianglei, hdiffi, hθiabs]
  have hrateOrder : P.rate kb u ≤ P.rate i u := by
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · exact (G.real_rate_order sign i i kb u hroomstart hlt).le
  have hgpRatek : gp * P.rate kb u ≤ gp * P.rate i u :=
    mul_le_mul_of_nonneg_left hrateOrder hsmall.1.le
  let f : ℝ → ℝ := fun t => ((G.determination sign i).logarithm kb (atHeight sign u t)).im
  have hanglek := G.angular_imaginary sign i kb wgood hik hwgood
  have hanglekBound : |f gp - wgood.im * P.rate kb u| ≤ (1 / 4 : ℝ) * (gp * P.rate kb u) := by
    calc
      |f gp - wgood.im * P.rate kb u| ≤ G.error.value u * |wgood.im| * P.rate kb u := by
        simpa [f, wgood, atHeight, u] using hanglek
      _ = G.error.value u * (gp * P.rate kb u) := by rw [himgAbs]; ring
      _ ≤ (1 / 4 : ℝ) * (gp * P.rate kb u) :=
        mul_le_mul_of_nonneg_right herror (mul_nonneg hsmall.1.le hratekPos.le)
  have hprodkAbs : |wgood.im * P.rate kb u| = gp * P.rate kb u := by
    rw [abs_mul, himgAbs, abs_of_pos hratekPos]
  have htrianglek : |f gp| ≤ |f gp - wgood.im * P.rate kb u| + |wgood.im * P.rate kb u| := by
    simpa [sub_add_cancel] using abs_add_le (f gp - wgood.im * P.rate kb u) (wgood.im * P.rate kb u)
  have hboundk : |f gp| < 3 * Real.pi / 2 := by
    linarith [htrianglek, hanglekBound, hprodkAbs, hgpRatek, hgoodRate]
  have hphase₀ : f gp ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    positive_cos_phase_bound_local' (hcosRoom _ hwgood) hboundk
  have hanchorBounds := (atHeight_mem_band_iff_cov_local (G.room sign i) u gp).1 hwgood
  let v := signedHeight sign z
  have hzline : atHeight sign u v = z := atHeight_signedHeight_cov_local sign z
  have hzroomline : atHeight sign u v ∈ (G.room sign i).domain := by rw [hzline]; exact hz
  have hzBounds := (atHeight_mem_band_iff_cov_local (G.room sign i) u v).1 hzroomline
  have hpoints : ∀ s ∈ Set.Icc (min gp v) (max gp v),
      atHeight sign u s ∈ (G.room sign i).domain := by
    intro s hs
    exact (atHeight_mem_band_iff_cov_local (G.room sign i) u s).2
      ⟨hroomstart, (lt_min hanchorBounds.2.1 hzBounds.2.1).trans_le hs.1,
        hs.2.trans_lt (max_lt hanchorBounds.2.2 hzBounds.2.2)⟩
  have hlogContinuous : ContinuousOn
      (fun w : ℂ => ((G.determination sign i).logarithm kb w).im)
      ((G.determination sign i).domain) :=
    Complex.continuous_im.continuousOn.comp
      ((G.determination sign i).logarithm_smooth kb).continuousOn
      (fun _ _ => Set.mem_univ _)
  have hlineContinuous : Continuous (fun s : ℝ => atHeight sign u s) := by
    unfold atHeight
    fun_prop
  have hphaseContinuous : ContinuousOn f (Set.Icc (min gp v) (max gp v)) :=
    hlogContinuous.comp hlineContinuous.continuousOn
      (fun s hs => G.domain_inside sign i (hpoints s hs))
  have hcosSlice : ∀ s ∈ Set.Icc (min gp v) (max gp v), 0 < Real.cos (f s) :=
    fun s hs => hcosRoom _ (hpoints s hs)
  have hphaseTarget := positive_cos_phase_propagates_local' hphaseContinuous hcosSlice hphase₀
  change ((G.determination sign i).logarithm kb (atHeight sign u v)).im ∈ _ at hphaseTarget
  rwa [hzline] at hphaseTarget

private theorem not_straight_phase_and_angle_strong {f_i f_n W_clk L_clk : ℂ}
    {A₁ A₀ v Λ_n Λ_i : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀)
    (hW_approx : ‖W_clk - (A₁ : ℂ) * Complex.exp f_i‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f_i‖)
    (hL_approx : ‖L_clk - (A₀ : ℂ) * Complex.exp f_n‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp f_n‖)
    (hnot_straight : (5 / 2 : ℝ) * L_clk.re ≤ ‖L_clk‖)
    (hθi : f_i.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθn : f_n.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hΛn_pos : 0 < Λ_n) (hΛ_lt : Λ_n < Λ_i)
    (hang_n : |f_n.im - v * Λ_n| ≤ (1 / 4 : ℝ) * |v| * Λ_n)
    (hang_i : |f_i.im - v * Λ_i| ≤ (1 / 4 : ℝ) * |v| * Λ_i) :
    4 * Real.pi / 15 < |v| * Λ_n ∧
      0 < (W_clk * (starRingEnd ℂ) L_clk).re := by
  let W₀ : ℂ := (A₁ : ℂ) * Complex.exp f_i
  let L₀ : ℂ := (A₀ : ℂ) * Complex.exp f_n
  let δ₁ : ℂ := W_clk - W₀
  let δ₀ : ℂ := L_clk - L₀
  have hW₀_norm : ‖W₀‖ = A₁ * Real.exp f_i.re := by
    simp [W₀, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hL₀_norm : ‖L₀‖ = A₀ * Real.exp f_n.re := by
    simp [L₀, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hW₀_pos : 0 < ‖W₀‖ := by rw [hW₀_norm]; positivity
  have hL₀_pos : 0 < ‖L₀‖ := by rw [hL₀_norm]; positivity
  have hL₀_re : L₀.re = ‖L₀‖ * Real.cos f_n.im := by
    rw [hL₀_norm]
    simp [L₀, Complex.mul_re, Complex.exp_re]
    ring
  have hL_eq : L_clk = L₀ + δ₀ := by simp [δ₀]
  have hW_eq : W_clk = W₀ + δ₁ := by simp [δ₁]
  have hδ₀_norm : ‖δ₀‖ ≤ (1 / 32 : ℝ) * ‖L₀‖ := hL_approx
  have hδ₁_norm : ‖δ₁‖ ≤ (1 / 32 : ℝ) * ‖W₀‖ := hW_approx
  have hL_upper : ‖L_clk‖ ≤ (33 / 32 : ℝ) * ‖L₀‖ := by
    rw [hL_eq]
    linarith [norm_add_le L₀ δ₀, hδ₀_norm]
  have hL_re_lower : ‖L₀‖ * Real.cos f_n.im - (1 / 32 : ℝ) * ‖L₀‖ ≤ L_clk.re := by
    have hδ₀_re : -‖δ₀‖ ≤ δ₀.re := neg_le_of_abs_le (Complex.abs_re_le_norm δ₀)
    have hre_add : L_clk.re = L₀.re + δ₀.re := by rw [hL_eq, Complex.add_re]
    linarith [hL₀_re, hδ₀_re, hδ₀_norm]
  have hcos_n : Real.cos f_n.im ≤ 71 / 160 :=
    le_of_mul_le_mul_left (by linarith [hnot_straight, hL_upper, hL_re_lower]) hL₀_pos
  have hθn_gt : Real.pi / 3 < |f_n.im| := by
    by_contra hle
    push Not at hle
    have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |f_n.im| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_three, Real.cos_abs] at hcos_ge
    linarith
  have hvΛ_abs : |v * Λ_n| = |v| * Λ_n := by rw [abs_mul, abs_of_pos hΛn_pos]
  have hθn_upper : |f_n.im| ≤ (5 / 4 : ℝ) * (|v| * Λ_n) := by
    have htri : |f_n.im| ≤ |f_n.im - v * Λ_n| + |v * Λ_n| := by
      simpa [sub_add_cancel] using abs_add_le (f_n.im - v * Λ_n) (v * Λ_n)
    linarith [htri, hang_n, hvΛ_abs]
  have hvΛ_lower : 4 * Real.pi / 15 < |v| * Λ_n := by linarith
  have hv_abs_pos : 0 < |v| := by
    by_contra h
    push Not at h
    have hv0 : |v| = 0 := le_antisymm h (abs_nonneg v)
    rw [hv0, zero_mul] at hvΛ_lower
    linarith [Real.pi_pos]
  have hv_ne : v ≠ 0 := abs_pos.mp hv_abs_pos
  have hdiff_le : |f_i.im - f_n.im| ≤ Real.pi / 3 := by
    apply abs_le.mpr
    rcases lt_or_gt_of_ne hv_ne with hv | hv
    · have hvabs : |v| = -v := abs_of_neg hv
      have hn_neg : f_n.im ≤ (3 / 4 : ℝ) * (v * Λ_n) := by
        have h2 := (abs_le.mp hang_n).2
        rw [hvabs] at h2
        linarith
      have hn_lt0 : f_n.im < 0 := by linarith [mul_neg_of_neg_of_pos hv hΛn_pos]
      have hn_lt_third : f_n.im < -(Real.pi / 3) := by
        have habs_n : |f_n.im| = -f_n.im := abs_of_neg hn_lt0
        linarith [hθn_gt]
      have hi_neg : f_i.im ≤ (3 / 4 : ℝ) * (v * Λ_i) := by
        have h2 := (abs_le.mp hang_i).2
        rw [hvabs] at h2
        linarith
      have h_order : v * Λ_i < v * Λ_n := mul_lt_mul_of_neg_left hΛ_lt hv
      have hvΛn_neg : v * Λ_n < -(4 * Real.pi / 15) := by
        rw [hvabs] at hvΛ_lower
        linarith
      have hi_lt_fifth : f_i.im < -(Real.pi / 5) := by
        linarith
      exact ⟨by linarith [hθi.1, hn_lt_third, Real.pi_pos],
        by linarith [hθn.1, hi_lt_fifth, Real.pi_pos]⟩
    · have hvabs : |v| = v := abs_of_pos hv
      have hn_pos : (3 / 4 : ℝ) * (v * Λ_n) ≤ f_n.im := by
        have h1 := (abs_le.mp hang_n).1
        rw [hvabs] at h1
        linarith
      have hn_gt0 : 0 < f_n.im := by linarith [mul_pos hv hΛn_pos]
      have hn_gt_third : Real.pi / 3 < f_n.im := by
        have habs_n : |f_n.im| = f_n.im := abs_of_pos hn_gt0
        linarith [hθn_gt]
      have hi_pos : (3 / 4 : ℝ) * (v * Λ_i) ≤ f_i.im := by
        have h1 := (abs_le.mp hang_i).1
        rw [hvabs] at h1
        linarith
      have h_order : v * Λ_n < v * Λ_i := mul_lt_mul_of_pos_left hΛ_lt hv
      have hvΛn_pos : 4 * Real.pi / 15 < v * Λ_n := by
        rwa [hvabs] at hvΛ_lower
      have hi_gt_fifth : Real.pi / 5 < f_i.im := by
        linarith
      exact ⟨by linarith [hθn.2, hi_gt_fifth, Real.pi_pos],
        by linarith [hθi.2, hn_gt_third, Real.pi_pos]⟩
  have hcos_diff : 1 / 2 ≤ Real.cos (f_i.im - f_n.im) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hdiff_le
  have hprod₀_re : (W₀ * (starRingEnd ℂ) L₀).re =
      ‖W₀‖ * ‖L₀‖ * Real.cos (f_i.im - f_n.im) := by
    rw [hW₀_norm, hL₀_norm, Real.cos_sub]
    simp [W₀, L₀, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.exp_re, Complex.exp_im]
    ring
  let Eprod : ℂ := W_clk * (starRingEnd ℂ) L_clk - W₀ * (starRingEnd ℂ) L₀
  have hEprod_eq : Eprod =
      W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀ + δ₁ * (starRingEnd ℂ) δ₀ := by
    dsimp [Eprod]
    rw [hW_eq, hL_eq, map_add]
    ring
  have hEprod_norm : ‖Eprod‖ ≤ (65 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
    have ht1 : ‖W₀‖ * ‖δ₀‖ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖W₀‖ * ‖δ₀‖ ≤ ‖W₀‖ * ((1 / 32 : ℝ) * ‖L₀‖) :=
          mul_le_mul_of_nonneg_left hδ₀_norm hW₀_pos.le
        _ = (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    have ht2 : ‖δ₁‖ * ‖L₀‖ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖δ₁‖ * ‖L₀‖ ≤ ((1 / 32 : ℝ) * ‖W₀‖) * ‖L₀‖ :=
          mul_le_mul_of_nonneg_right hδ₁_norm hL₀_pos.le
        _ = (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    have ht3 : ‖δ₁‖ * ‖δ₀‖ ≤ (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖δ₁‖ * ‖δ₀‖ ≤ ((1 / 32 : ℝ) * ‖W₀‖) * ((1 / 32 : ℝ) * ‖L₀‖) :=
          mul_le_mul hδ₁_norm hδ₀_norm (norm_nonneg _) (mul_nonneg (by positivity) hW₀_pos.le)
        _ = (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    calc
      ‖Eprod‖ = ‖W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀ + δ₁ * (starRingEnd ℂ) δ₀‖ := by
        rw [hEprod_eq]
      _ ≤ ‖W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀‖ + ‖δ₁ * (starRingEnd ℂ) δ₀‖ :=
        norm_add_le _ _
      _ ≤ ‖W₀ * (starRingEnd ℂ) δ₀‖ + ‖δ₁ * (starRingEnd ℂ) L₀‖ + ‖δ₁ * (starRingEnd ℂ) δ₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = ‖W₀‖ * ‖δ₀‖ + ‖δ₁‖ * ‖L₀‖ + ‖δ₁‖ * ‖δ₀‖ := by
        have h1a : ‖W₀ * (starRingEnd ℂ) δ₀‖ = ‖W₀‖ * ‖δ₀‖ := by rw [norm_mul, RCLike.norm_conj]
        have h1b : ‖δ₁ * (starRingEnd ℂ) L₀‖ = ‖δ₁‖ * ‖L₀‖ := by rw [norm_mul, RCLike.norm_conj]
        have h1c : ‖δ₁ * (starRingEnd ℂ) δ₀‖ = ‖δ₁‖ * ‖δ₀‖ := by rw [norm_mul, RCLike.norm_conj]
        rw [h1a, h1b, h1c]
      _ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) + (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) +
          (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) :=
        add_le_add (add_le_add ht1 ht2) ht3
      _ = (65 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
  have hEprod_re : -‖Eprod‖ ≤ Eprod.re := neg_le_of_abs_le (Complex.abs_re_le_norm Eprod)
  have hprod_re_pos : 0 < (W_clk * (starRingEnd ℂ) L_clk).re := by
    have hsplit : (W_clk * (starRingEnd ℂ) L_clk).re = (W₀ * (starRingEnd ℂ) L₀).re + Eprod.re := by
      dsimp [Eprod]
      ring
    have hWL_pos : 0 < ‖W₀‖ * ‖L₀‖ := mul_pos hW₀_pos hL₀_pos
    have hmain_prod : (1 / 2 : ℝ) * (‖W₀‖ * ‖L₀‖) ≤ (W₀ * (starRingEnd ℂ) L₀).re := by
      rw [hprod₀_re]
      calc
        (1 / 2 : ℝ) * (‖W₀‖ * ‖L₀‖) = (‖W₀‖ * ‖L₀‖) * (1 / 2 : ℝ) := by ring
        _ ≤ (‖W₀‖ * ‖L₀‖) * Real.cos (f_i.im - f_n.im) :=
          mul_le_mul_of_nonneg_left hcos_diff hWL_pos.le
    linarith only [hsplit, hmain_prod, hEprod_re, hEprod_norm, hWL_pos]
  exact ⟨hvΛ_lower, hprod_re_pos⟩

private theorem damping_clause_of_bounds_strong {f_i f_n W_clk L_clk : ℂ}
    {A₁ A₀ K₁ M' ℓ_i ℓ_n Λ_i Λ_n v : ℝ} {p : ℕ}
    (hA₁ : 0 < A₁) (hA₀ : 0 < A₀) (hM'1 : 1 ≤ M')
    (href_i : 1 < ℓ_i) (href_n : 1 < ℓ_n)
    (hW_approx : ‖W_clk - (A₁ : ℂ) * Complex.exp f_i‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f_i‖)
    (hL_approx : ‖L_clk - (A₀ : ℂ) * Complex.exp f_n‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp f_n‖)
    (hvΛ_lower : 4 * Real.pi / 15 < |v| * Λ_n)
    (hvΛi_le : |v| * Λ_i ≤ M')
    (hℓi_le_rate : ℓ_i ≤ M' * Λ_i)
    (hΛn_le_poly : Λ_n ≤ M' * ℓ_n ^ (p + 1))
    (hre_i_upper : f_i.re ≤ ℓ_i + 1)
    (hre_n_lower : ℓ_n - 1 ≤ f_n.re)
    (hre_n_upper : f_n.re ≤ ℓ_n + 1)
    (hW_re_pos : 0 < W_clk.re)
    (hA₁_exp_le : A₁ * Real.exp ℓ_i ≤ 4 * (1 + ℓ_i) ^ p * W_clk.re)
    (hxn_two : 1 + Real.log (max 1 (2 / A₀)) ≤ ℓ_n)
    (hxn_log : Real.log (2 * A₀) + 2 ≤ ℓ_n)
    (hdamp_exp_raw : ((16 * Real.exp 1 * max K₁ 1 *
        (1 + 15 * M' ^ 3 / (4 * Real.pi)) ^ p) / (A₀ / (2 * Real.exp 1))) *
          ℓ_n ^ ((p + 1) * p + 1) ≤ Real.exp ℓ_n) :
    K₁ * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ ≤ ‖L_clk‖ * W_clk.re := by
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  let K₁' : ℝ := max K₁ 1
  have hK₁'_pos : 0 < K₁' := lt_of_lt_of_le one_pos (le_max_right K₁ 1)
  let C_poly : ℝ := 1 + 15 * M' ^ 3 / (4 * Real.pi)
  have hC_poly_pos : 0 < C_poly := by
    dsimp [C_poly]
    have := Real.pi_pos
    positivity
  have hv_pos : 0 < |v| := by
    by_contra h
    push Not at h
    have hv0 : |v| = 0 := le_antisymm h (abs_nonneg _)
    rw [hv0, zero_mul] at hvΛ_lower
    linarith [Real.pi_pos]
  have hΛi_le_n : Λ_i ≤ (15 * M' / (4 * Real.pi)) * Λ_n := by
    have hpi_pos : 0 < 4 * Real.pi / 15 := by linarith [Real.pi_pos]
    have hmul : (|v| * Λ_i) * (4 * Real.pi / 15) ≤ M' * (|v| * Λ_n) :=
      mul_le_mul hvΛi_le hvΛ_lower.le hpi_pos.le hM'_pos.le
    have hrew : M' * (|v| * Λ_n) =
        ((15 * M' / (4 * Real.pi)) * Λ_n) * (|v| * (4 * Real.pi / 15)) := by
      have := Real.pi_pos.ne'
      field_simp
    have hrewL : (|v| * Λ_i) * (4 * Real.pi / 15) = Λ_i * (|v| * (4 * Real.pi / 15)) := by
      ring
    rw [hrewL, hrew] at hmul
    exact le_of_mul_le_mul_right hmul (mul_pos hv_pos hpi_pos)
  have h1_ℓi_le : 1 + ℓ_i ≤ C_poly * ℓ_n ^ (p + 1) := by
    have h1_le_pow : 1 ≤ ℓ_n ^ (p + 1) := one_le_pow₀ href_n.le
    have hcoeff_nn : 0 ≤ 15 * M' / (4 * Real.pi) := by
      have := Real.pi_pos
      positivity
    have hℓi_bound : ℓ_i ≤ (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) := by
      calc
        ℓ_i ≤ M' * Λ_i := hℓi_le_rate
        _ ≤ M' * ((15 * M' / (4 * Real.pi)) * Λ_n) :=
          mul_le_mul_of_nonneg_left hΛi_le_n hM'_pos.le
        _ ≤ M' * ((15 * M' / (4 * Real.pi)) * (M' * ℓ_n ^ (p + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΛn_le_poly hcoeff_nn) hM'_pos.le
        _ = (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) := by ring
    have hsum : 1 + ℓ_i ≤ 1 * ℓ_n ^ (p + 1) + (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) := by
      linarith
    have hcomb : 1 * ℓ_n ^ (p + 1) + (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) =
        C_poly * ℓ_n ^ (p + 1) := by
      dsimp [C_poly]
      ring
    linarith
  have h1_ℓi_pow : (1 + ℓ_i) ^ p ≤ C_poly ^ p * ℓ_n ^ ((p + 1) * p) := by
    calc
      (1 + ℓ_i) ^ p ≤ (C_poly * ℓ_n ^ (p + 1)) ^ p :=
        pow_le_pow_left₀ (by linarith [href_i]) h1_ℓi_le p
      _ = C_poly ^ p * ℓ_n ^ ((p + 1) * p) := by rw [mul_pow, ← pow_mul]
  let W₀ : ℂ := (A₁ : ℂ) * Complex.exp f_i
  have hW₀_norm : ‖W₀‖ = A₁ * Real.exp f_i.re := by
    simp [W₀, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hW_le_W₀ : ‖W_clk‖ ≤ 2 * ‖W₀‖ := by
    have htri : ‖W_clk‖ ≤ ‖W₀‖ + ‖W_clk - W₀‖ := by
      simpa [add_sub_cancel] using norm_add_le W₀ (W_clk - W₀)
    linarith [hW_approx, norm_nonneg W₀]
  have hW₀_le_exp : ‖W₀‖ ≤ Real.exp 1 * (A₁ * Real.exp ℓ_i) := by
    have hexp : Real.exp f_i.re ≤ Real.exp 1 * Real.exp ℓ_i := by
      rw [← Real.exp_add, add_comm]
      exact Real.exp_le_exp.mpr hre_i_upper
    calc
      ‖W₀‖ = A₁ * Real.exp f_i.re := hW₀_norm
      _ ≤ A₁ * (Real.exp 1 * Real.exp ℓ_i) := mul_le_mul_of_nonneg_left hexp hA₁.le
      _ = Real.exp 1 * (A₁ * Real.exp ℓ_i) := by ring
  have hW_norm_upper : ‖W_clk‖ ≤ 8 * Real.exp 1 * C_poly ^ p * ℓ_n ^ ((p + 1) * p) * W_clk.re := by
    calc
      ‖W_clk‖ ≤ 2 * (Real.exp 1 * (A₁ * Real.exp ℓ_i)) := by linarith
      _ = 2 * Real.exp 1 * (A₁ * Real.exp ℓ_i) := by ring
      _ ≤ 2 * Real.exp 1 * (4 * (1 + ℓ_i) ^ p * W_clk.re) :=
        mul_le_mul_of_nonneg_left hA₁_exp_le (by positivity)
      _ = 8 * Real.exp 1 * W_clk.re * (1 + ℓ_i) ^ p := by ring
      _ ≤ 8 * Real.exp 1 * W_clk.re * (C_poly ^ p * ℓ_n ^ ((p + 1) * p)) :=
        mul_le_mul_of_nonneg_left h1_ℓi_pow (by positivity)
      _ = 8 * Real.exp 1 * C_poly ^ p * ℓ_n ^ ((p + 1) * p) * W_clk.re := by ring
  let L₀ : ℂ := (A₀ : ℂ) * Complex.exp f_n
  have hL₀_norm : ‖L₀‖ = A₀ * Real.exp f_n.re := by
    simp [L₀, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hL_lower_L₀ : (31 / 32 : ℝ) * ‖L₀‖ ≤ ‖L_clk‖ := by
    have htri : ‖L₀‖ ≤ ‖L_clk‖ + ‖L_clk - L₀‖ := by
      simpa [sub_sub_cancel] using norm_sub_le L_clk (L_clk - L₀)
    linarith [hL_approx]
  have hL_upper_L₀ : ‖L_clk‖ ≤ 2 * ‖L₀‖ := by
    have htri : ‖L_clk‖ ≤ ‖L₀‖ + ‖L_clk - L₀‖ := by
      simpa [add_sub_cancel] using norm_add_le L₀ (L_clk - L₀)
    linarith [hL_approx, norm_nonneg L₀]
  have hL_norm_lower : (A₀ / (2 * Real.exp 1)) * Real.exp ℓ_n ≤ ‖L_clk‖ := by
    have hexp : Real.exp ℓ_n / Real.exp 1 ≤ Real.exp f_n.re := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr hre_n_lower
    have h1 : A₀ / (2 * Real.exp 1) * Real.exp ℓ_n ≤ (1 / 2 : ℝ) * ‖L₀‖ := by
      rw [hL₀_norm]
      calc
        A₀ / (2 * Real.exp 1) * Real.exp ℓ_n =
            ((1 / 2 : ℝ) * A₀) * (Real.exp ℓ_n / Real.exp 1) := by ring
        _ ≤ ((1 / 2 : ℝ) * A₀) * Real.exp f_n.re :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (1 / 2 : ℝ) * (A₀ * Real.exp f_n.re) := by ring
    linarith [hL_lower_L₀, norm_nonneg L₀]
  have hL_ge_one : 1 ≤ ‖L_clk‖ := by
    have hmax_pos : 0 < max 1 (2 / A₀) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp : 2 / A₀ ≤ Real.exp f_n.re := by
      calc
        2 / A₀ ≤ max 1 (2 / A₀) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (2 / A₀))) := (Real.exp_log hmax_pos).symm
        _ ≤ Real.exp f_n.re := Real.exp_le_exp.mpr (by linarith [hxn_two, hre_n_lower])
    have hL₀_two : 2 ≤ ‖L₀‖ := by
      rw [hL₀_norm, mul_comm]
      exact (div_le_iff₀ hA₀).mp hexp
    linarith [hL_lower_L₀]
  have hlog_L_nonneg : 0 ≤ Real.log ‖L_clk‖ := Real.log_nonneg hL_ge_one
  have hlog_L_upper : Real.log ‖L_clk‖ + 1 ≤ 2 * ℓ_n := by
    have hL_exp : ‖L_clk‖ ≤ Real.exp (Real.log (2 * A₀) + (ℓ_n + 1)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      have hexp : Real.exp f_n.re ≤ Real.exp (ℓ_n + 1) := Real.exp_le_exp.mpr hre_n_upper
      have h2L₀ : 2 * ‖L₀‖ ≤ 2 * A₀ * Real.exp (ℓ_n + 1) := by
        rw [hL₀_norm]
        calc
          2 * (A₀ * Real.exp f_n.re) = (2 * A₀) * Real.exp f_n.re := by ring
          _ ≤ (2 * A₀) * Real.exp (ℓ_n + 1) := mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith [hL_upper_L₀]
    have hlog_le : Real.log ‖L_clk‖ ≤ Real.log (2 * A₀) + (ℓ_n + 1) := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith [hL_ge_one]) hL_exp
    linarith
  have hdamp_exp :
      16 * Real.exp 1 * K₁' * C_poly ^ p * ℓ_n ^ ((p + 1) * p + 1) ≤ ‖L_clk‖ := by
    have hc_pos : 0 < A₀ / (2 * Real.exp 1) := by positivity
    have hmul : (A₀ / (2 * Real.exp 1)) *
        (((16 * Real.exp 1 * K₁' * C_poly ^ p) / (A₀ / (2 * Real.exp 1))) *
          ℓ_n ^ ((p + 1) * p + 1)) ≤
        (A₀ / (2 * Real.exp 1)) * Real.exp ℓ_n :=
      mul_le_mul_of_nonneg_left hdamp_exp_raw hc_pos.le
    have hrew : (A₀ / (2 * Real.exp 1)) *
        (((16 * Real.exp 1 * K₁' * C_poly ^ p) / (A₀ / (2 * Real.exp 1))) *
          ℓ_n ^ ((p + 1) * p + 1)) =
        16 * Real.exp 1 * K₁' * C_poly ^ p * ℓ_n ^ ((p + 1) * p + 1) := by
      have := hc_pos.ne'
      field_simp
    rw [hrew] at hmul
    exact hmul.trans hL_norm_lower
  calc
    K₁ * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ ≤
        K₁' * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_max_left K₁ 1) (by linarith [hlog_L_nonneg])
    _ ≤ K₁' * (2 * ℓ_n) *
        (8 * Real.exp 1 * C_poly ^ p * ℓ_n ^ ((p + 1) * p) * W_clk.re) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hlog_L_upper hK₁'_pos.le)
        hW_norm_upper (norm_nonneg _)
        (mul_nonneg hK₁'_pos.le (by linarith [href_n]))
    _ = (16 * Real.exp 1 * K₁' * C_poly ^ p * (ℓ_n * ℓ_n ^ ((p + 1) * p))) * W_clk.re := by
      ring
    _ = (16 * Real.exp 1 * K₁' * C_poly ^ p * ℓ_n ^ ((p + 1) * p + 1)) * W_clk.re := by
      rw [pow_succ']
    _ ≤ ‖L_clk‖ * W_clk.re :=
      mul_le_mul_of_nonneg_right hdamp_exp hW_re_pos.le

private theorem fastCentral_cover_angles_strong {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (K₁ : ℝ) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (z : ℂ),
                              z ∈ (T.geometry.room sign (g.leadingNode 1)).domain → H.Ready T.path z.re →
                                ‖((fastChartData A).point (T.input z)).1.1‖ <
                                    (5 / 2 : ℝ) * ((fastChartData A).point (T.input z)).1.1.re ∨
                                  (0 < (((fastChartData A).point (T.input z)).1.2 *
                                        (starRingEnd ℂ) ((fastChartData A).point (T.input z)).1.1).re ∧
                                    K₁ * (Real.log ‖((fastChartData A).point (T.input z)).1.1‖ + 1) *
                                        ‖((fastChartData A).point (T.input z)).1.2‖ ≤
                                      ‖((fastChartData A).point (T.input z)).1.1‖ *
                                        ((fastChartData A).point (T.input z)).1.2.re) := by
  intro W hw_extra M p ε
  let i : Fin m := g.leadingNode 1
  let n₀ : Fin m := g.leadingNode 0
  have hm : 0 < m := i.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  have hi_lt_n : i < n₀ := by
    simpa [i, n₀, otherMixedClock] using g.dominant_earlier
  let c₀ : Space m := g.clockRow 0
  let c₁ : Space m := g.clockRow 1
  let A₀ : ℝ := c₀ n₀
  let A₁ : ℝ := c₁ i
  have hA₀_pos : 0 < A₀ := g.leading_pos 0
  have hA₁_pos : 0 < A₁ := g.leading_pos 1
  have hlow₀ : ∀ l, l < n₀ → c₀ l = 0 := g.leading_before 0
  have hlow₁ : ∀ l, l < i → c₁ l = 0 := g.leading_before 1
  obtain ⟨R₀, _, hR₀⟩ := exists_clock_box_bound_local κ
  let M' : ℝ := max M 1
  have hM'1 : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  have hvanishing : ∀ᶠ u : ℝ in atTop, ε.value u < (1 / 4 : ℝ) :=
    ε.tends_zero.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanishing
  obtain ⟨H_dom, hH_dom_chart, hH_dom⟩ :=
    chart_primary_dominance (n := n) (k := k) (b := b) (C := D) c₁ i hA₁_pos hlow₁ M' p ε
  let g₀ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₀ q|) / A₀))
  let g₁ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁))
  let H_gap₀ : RateThreshold m := ⟨laterGapComparisons_local m n₀ g₀⟩
  let H_gap₁ : RateThreshold m := ⟨laterGapComparisons_local m i g₁⟩
  obtain ⟨x_buf, _, hx_buf⟩ := exp_div_one_add_pow_eventually_ge_local' p (4 * R₀ / A₁)
  let x_i : ℝ := max (1 + Real.log (max 1 (64 * R₀ / A₁))) x_buf
  let C_poly : ℝ := 1 + 15 * M' ^ 3 / (4 * Real.pi)
  let q_exp : ℕ := (p + 1) * p + 1
  let C_damp : ℝ := (16 * Real.exp 1 * max K₁ 1 * C_poly ^ p) / (A₀ / (2 * Real.exp 1))
  obtain ⟨x_damp, _, hx_damp⟩ := exp_ge_mul_pow_eventually_local q_exp C_damp
  let x_n : ℝ := max
    (max (1 + Real.log (max 1 (64 * R₀ / A₀))) (1 + Real.log (max 1 (2 / A₀))))
    (max (Real.log (2 * A₀) + 2) x_damp)
  let H_logs : RateThreshold m :=
    ⟨[(RateExpression.logarithm last, Real.exp u₀),
      (RateExpression.logarithm i, x_i),
      (RateExpression.logarithm n₀, x_n)]⟩
  have hH_logs_chart : ∀ e ∈ H_logs.comparisons, ChartComparison e := by
    intro e he
    simp only [H_logs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨n₀, rfl⟩
  refine ⟨thresholdJoin H_dom (thresholdJoin H_gap₀ (thresholdJoin H_gap₁ H_logs)),
    thresholdJoin_comparisons hH_dom_chart
      (thresholdJoin_comparisons laterGapComparisons_chart_local
        (thresholdJoin_comparisons laterGapComparisons_chart_local hH_logs_chart)), ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign z hz hready
  simp only [ready_thresholdJoin] at hready
  rcases hready with ⟨hr_dom, hr_gap₀, hr_gap₁, hr_logs⟩
  let G := T.geometry
  let B := G.determination sign i
  let u := z.re
  have hji : i ≤ i := le_rfl
  have hjn : i ≤ n₀ := hi_lt_n.le
  have hroomstart : (G.room sign i).start < u := hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign i]
    exact hroomstart
  have hpathstart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last u :=
    hr_logs (RateExpression.logarithm last, Real.exp u₀) (by simp [H_logs])
  have hlast_eq : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  rw [← hlast_eq, T.path.smallest_log u hpathstart] at hready_last
  have hu₀_le : u₀ ≤ u := Real.exp_le_exp.mp hready_last
  have herror_quarter : G.error.value u ≤ (1 / 4 : ℝ) :=
    (herr u).trans (hu₀ u hu₀_le).le
  have herror_one : G.error.value u ≤ 1 := herror_quarter.trans (by norm_num)
  have hready_i : x_i ≤ T.path.referenceLog i u :=
    hr_logs (RateExpression.logarithm i, x_i) (by simp [H_logs])
  have hready_n : x_n ≤ T.path.referenceLog n₀ u :=
    hr_logs (RateExpression.logarithm n₀, x_n) (by simp [H_logs])
  have hgap₀ := ready_laterGapComparisons_local hr_gap₀
  have hgap₁ := ready_laterGapComparisons_local hr_gap₁
  let L_clk : ℂ := ((fastChartData A).point (T.input z)).1.1
  let W_clk : ℂ := ((fastChartData A).point (T.input z)).1.2
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign i z hz
  have hscale_eq : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  let rem₀ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  have hL_clk_eq : L_clk = ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z + rem₀ := by
    dsimp [L_clk, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscale_eq l]
    rfl
  have hW_clk_eq : W_clk = ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z + rem₁ := by
    dsimp [W_clk, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscale_eq l]
    rfl
  have hw_box : T.ordinary.value z ∈ κ.box := hbox sign i z hz
  have hw_cb2 : T.ordinary.value z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hw_box).2)
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hR₀ _ hw_cb2 0
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hR₀ _ hw_cb2 1
  have hxi_norm : 1 + Real.log (max 1 (64 * R₀ / A₁)) ≤ T.path.referenceLog i u :=
    (le_max_left _ _).trans hready_i
  have hxn_norm : 1 + Real.log (max 1 (64 * R₀ / A₀)) ≤ T.path.referenceLog n₀ u :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hready_n
  have hL_approx : ‖L_clk - (A₀ : ℂ) * B.scale n₀ z‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * B.scale n₀ z‖ := by
    rw [hL_clk_eq]
    exact clock_norm_approx_local G hjn hz herror_one hA₀_pos hlow₀ hrem₀_norm hxn_norm hgap₀
  have hW_approx : ‖W_clk - (A₁ : ℂ) * B.scale i z‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * B.scale i z‖ := by
    rw [hW_clk_eq]
    exact clock_norm_approx_local G hji hz herror_one hA₁_pos hlow₁ hrem₁_norm hxi_norm hgap₁
  by_cases hstraight : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re
  · exact Or.inl hstraight
  · right
    have hnot_straight : (5 / 2 : ℝ) * L_clk.re ≤ ‖L_clk‖ := le_of_not_gt hstraight
    have hθi : (B.logarithm i z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      retained_phase_principal_on_band G hji hz herror_quarter
    have hθn : (B.logarithm n₀ z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      retained_phase_principal_on_band G hjn hz herror_quarter
    have href_i : 1 < T.path.referenceLog i u := G.reference_positive sign i i u hroomstart
    have href_n : 1 < T.path.referenceLog n₀ u := G.reference_positive sign i n₀ u hroomstart
    have hΛn_pos : 0 < T.path.rate n₀ u :=
      lt_of_lt_of_le (div_pos (by linarith) G.constant_positive)
        (G.real_rate_bounds sign i n₀ u hroomstart).1
    have hΛ_lt : T.path.rate n₀ u < T.path.rate i u :=
      G.real_rate_order sign i i n₀ u hroomstart hi_lt_n
    have hΛi_pos : 0 < T.path.rate i u := lt_trans hΛn_pos hΛ_lt
    have hang_n : |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
        (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by
      have h := G.angular_imaginary sign i n₀ z hjn hz
      calc
        |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
            G.error.value u * |z.im| * T.path.rate n₀ u := h
        _ = G.error.value u * (|z.im| * T.path.rate n₀ u) := by ring
        _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate n₀ u) :=
          mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛn_pos.le)
        _ = (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by ring
    have hang_i : |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
        (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by
      have h := G.angular_imaginary sign i i z hji hz
      calc
        |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
            G.error.value u * |z.im| * T.path.rate i u := h
        _ = G.error.value u * (|z.im| * T.path.rate i u) := by ring
        _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate i u) :=
          mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛi_pos.le)
        _ = (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by ring
    obtain ⟨hvΛ_lower, hangle_clause⟩ :=
      not_straight_phase_and_angle_strong hA₁_pos hA₀_pos hW_approx hL_approx
        hnot_straight hθi hθn hΛn_pos hΛ_lt hang_n hang_i
    refine ⟨hangle_clause, ?_⟩
    let ℓ_i : ℝ := T.path.referenceLog i u
    let ℓ_n : ℝ := T.path.referenceLog n₀ u
    have hM_le : G.constant ≤ M' := hM.trans (le_max_left M 1)
    have hvΛi_le : |z.im| * T.path.rate i u ≤ M' :=
      ((le_div_iff₀ hΛi_pos).mp (G.angular_width sign i z hz)).trans hM_le
    have hℓi_le_rate : ℓ_i ≤ M' * T.path.rate i u := by
      have hrb := (G.real_rate_bounds sign i i u hroomstart).1
      have hdiv : ℓ_i / M' ≤ T.path.rate i u :=
        (div_le_div_of_nonneg_left (by linarith [href_i]) G.constant_positive hM_le).trans hrb
      linarith [(div_le_iff₀ hM'_pos).mp hdiv]
    have hΛn_le_poly : T.path.rate n₀ u ≤ M' * ℓ_n ^ (p + 1) := by
      have hrb := (G.real_rate_bounds sign i n₀ u hroomstart).2
      have hlog_pos : 0 < Real.log ℓ_n := Real.log_pos href_n
      have hpow1 : (1 + Real.log ℓ_n) ^ G.polylogPower ≤ (1 + Real.log ℓ_n) ^ p :=
        pow_le_pow_right₀ (by linarith) hpoly
      have hlog_le : 1 + Real.log ℓ_n ≤ ℓ_n := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < ℓ_n by linarith)]
      have hpow2 : (1 + Real.log ℓ_n) ^ p ≤ ℓ_n ^ p :=
        pow_le_pow_left₀ (by linarith) hlog_le p
      calc
        T.path.rate n₀ u ≤ G.constant * ℓ_n * (1 + Real.log ℓ_n) ^ G.polylogPower := hrb
        _ ≤ M' * ℓ_n * (1 + Real.log ℓ_n) ^ G.polylogPower := by gcongr
        _ ≤ M' * ℓ_n * ℓ_n ^ p :=
          mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (by positivity)
        _ = M' * ℓ_n ^ (p + 1) := by rw [pow_succ']; ring
    have hre_i_upper : (B.logarithm i z).re ≤ ℓ_i + 1 := by
      have := (abs_le.mp (G.angular_real sign i i z hji hz)).2
      linarith [herror_one]
    have hre_n_lower : ℓ_n - 1 ≤ (B.logarithm n₀ z).re := by
      have := (abs_le.mp (G.angular_real sign i n₀ z hjn hz)).1
      linarith [herror_one]
    have hre_n_upper : (B.logarithm n₀ z).re ≤ ℓ_n + 1 := by
      have := (abs_le.mp (G.angular_real sign i n₀ z hjn hz)).2
      linarith [herror_one]
    have hside_w : 2 + 4 * ∑ l : Fin m, |if l = i then 0 else c₁ l / c₁ i| ≤ G.sideWeight := by
      have hextra := charge_sideWeight_le_fastExtraWeight_local g
      linarith [hw_extra, T.side_weight_guard]
    have hdom_i : c₁ i / 2 * (B.scale i z).re ≤
        (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re :=
      hH_dom ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside_w hM_le
        hbuf hpoly herr sign i z hji hz hr_dom
    have hxbuf_le : x_buf ≤ ℓ_i := (le_max_right _ _).trans hready_i
    have hbuf_pow_le : (1 + ℓ_i) ^ G.bufferPower ≤ (1 + ℓ_i) ^ p :=
      pow_le_pow_right₀ (by linarith [href_i]) hbuf
    have hscale_i_buf : Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ (B.scale i z).re := by
      have hden_pos : 0 < (1 + ℓ_i) ^ G.bufferPower := pow_pos (by linarith [href_i]) _
      calc
        Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ Real.exp ℓ_i / (1 + ℓ_i) ^ G.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hbuf_pow_le
        _ = T.path.scale i u / (1 + ℓ_i) ^ G.bufferPower := rfl
        _ ≤ (B.scale i z).re := G.retained_buffer sign i i z hji hz
    have hR₀_le_scale : 4 * R₀ / A₁ ≤ (B.scale i z).re :=
      (hx_buf ℓ_i hxbuf_le).trans hscale_i_buf
    have hR₀_quarter : R₀ ≤ A₁ / 4 * (B.scale i z).re := by
      have := (div_le_iff₀ hA₁_pos).mp hR₀_le_scale
      linarith
    have hW_re_lower : A₁ / 4 * (B.scale i z).re ≤ W_clk.re := by
      have hrem₁_re : -R₀ ≤ rem₁.re :=
        (neg_le_neg hrem₁_norm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm rem₁))
      have hW_re_eq : W_clk.re = (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re + rem₁.re := by
        rw [hW_clk_eq, Complex.add_re]
      have hc₁_eq : c₁ i = A₁ := rfl
      linarith [hdom_i, hrem₁_re, hR₀_quarter, hc₁_eq]
    have hW_re_pos : 0 < W_clk.re := by
      have hpos_frac : 0 < Real.exp ℓ_i / (1 + ℓ_i) ^ p :=
        div_pos (Real.exp_pos _) (pow_pos (by linarith [href_i]) _)
      have : 0 < A₁ / 4 * (B.scale i z).re :=
        mul_pos (by positivity) (lt_of_lt_of_le hpos_frac hscale_i_buf)
      linarith
    have hA₁_exp_le : A₁ * Real.exp ℓ_i ≤ 4 * (1 + ℓ_i) ^ p * W_clk.re := by
      have hden_pos : 0 < (1 + ℓ_i) ^ p := pow_pos (by linarith [href_i]) _
      have h1 : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) ≤ W_clk.re :=
        (mul_le_mul_of_nonneg_left hscale_i_buf (by positivity)).trans hW_re_lower
      have h2 : A₁ / 4 * Real.exp ℓ_i ≤ W_clk.re * (1 + ℓ_i) ^ p := by
        have hrew : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) =
            (A₁ / 4 * Real.exp ℓ_i) / (1 + ℓ_i) ^ p := by ring
        rw [hrew] at h1
        exact (div_le_iff₀ hden_pos).mp h1
      linarith
    have hxn_two : 1 + Real.log (max 1 (2 / A₀)) ≤ ℓ_n :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hready_n
    have hxn_log : Real.log (2 * A₀) + 2 ≤ ℓ_n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hready_n
    have hxdamp_le : x_damp ≤ ℓ_n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hready_n
    exact damping_clause_of_bounds_strong hA₁_pos hA₀_pos hM'1 href_i href_n
      hW_approx hL_approx hvΛ_lower hvΛi_le hℓi_le_rate hΛn_le_poly
      hre_i_upper hre_n_lower hre_n_upper hW_re_pos hA₁_exp_le
      hxn_two hxn_log (hx_damp ℓ_n hxdamp_le)

private theorem fastShiftedTransitionBalls_of_nonpos (P : MixedFastPassage S)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S)
    {N ε : ℝ} (hN : N ≤ 0) (hε : 0 < ε) :
    ∃ K₁ ρ : ℝ, 0 < ρ ∧ FastShiftedTransitionBalls P g Φ κ N ε K₁ ρ := by
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc_nonneg : 0 ≤ Sc :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  let ε_target : ℝ := min 1 (Real.log 2 / (1 + Sc))
  have hε_tar_pos : 0 < ε_target :=
    lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by positivity))
  have hε_tar_le_1 : ε_target ≤ 1 := min_le_left _ _
  have hε_tar_log : (1 + Sc) * ε_target ≤ Real.log 2 := by
    have h1 : ε_target ≤ Real.log 2 / (1 + Sc) := min_le_right _ _
    have hpos : 0 < 1 + Sc := by positivity
    calc
      (1 + Sc) * ε_target ≤ (1 + Sc) * (Real.log 2 / (1 + Sc)) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
      _ = Real.log 2 := mul_div_cancel₀ _ hpos.ne'
  obtain ⟨C₀, ε₀, hC₀, hε₀, hε₀_tar, _, hmove⟩ :=
    fastCentral_ball_motion_scales g κ hε_tar_pos hε_tar_le_1
  let ρ_box : ℝ := min (mixedFastPassageAmplitude (mixedRoomData S))
    (min (S.stateRadius / 8) (S.parameterRadius / 4))
  have hρ_box_pos : 0 < ρ_box := lt_min (mixedFastPassageAmplitude_pos S)
    (lt_min (div_pos S.stateRadius_positive (by norm_num))
      (div_pos S.parameterRadius_positive (by norm_num)))
  let ρ : ℝ := min (1 / 4) ρ_box
  have hρ_pos : 0 < ρ := lt_min (by norm_num) hρ_box_pos
  let K₁ : ℝ := max P.outputBound 0 * Real.exp ((ε - N) * g.leadingCoeff 1)
  refine ⟨K₁, ρ, hρ_pos, C₀, ε₀, hC₀, hε₀, ?_⟩
  intro W hW_side M pw εm
  have hW_base : 2 + fastExtraWeight g ≤ W.minimumSideWeight := by
    have hEW : 0 ≤ 2 + fastExtraWeight g := by linarith [fastExtraWeight_nonneg g]
    calc
      2 + fastExtraWeight g = 1 * (2 + fastExtraWeight g) := (one_mul _).symm
      _ ≤ max 1 (N / ε) * (2 + fastExtraWeight g) :=
        mul_le_mul_of_nonneg_right (le_max_left 1 (N / ε)) hEW
      _ ≤ W.minimumSideWeight := hW_side
  obtain ⟨H₁, hH₁, h₁⟩ :=
    fastCentral_cover_clocks g κ (2 * P.threshold) (4 * P.offset) W hW_base M pw εm
  obtain ⟨H₂, hH₂, h₂⟩ :=
    fastCentral_cover_angles_strong g κ (4 * P.offset) W hW_base M pw εm
  refine ⟨thresholdJoin H₁ H₂, thresholdJoin_comparisons hH₁ hH₂, ?_⟩
  intro T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz hready p Wb hWb hbin₀ hsc x hx
  simp only [ready_thresholdJoin] at hready
  rcases hready with ⟨hr₁, hr₂⟩
  have hz_dom : z ∈ (T.geometry.room sign (g.leadingNode 1)).domain := hz.1
  obtain ⟨hord_z, hLre_z, hWre_z, hK_z⟩ :=
    h₁ T hT_box hT_rooms hT_M hT_buf hT_poly (fun u _ => hT_err u) sign (g.leadingNode 1) z le_rfl hz_dom hr₁
  have hang_z :=
    h₂ T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz_dom hr₂
  obtain ⟨hord_diff, hord2, hdist_clk, hB_diff, hZ_diff⟩ :=
    hmove Wb hWb (T.input z) hord_z hsc x hx
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hw₀_box : complexOrdinaryPart (T.input z) ∈ κ.box := by
    rw [hord_input]
    exact hT_box sign (g.leadingNode 1) z hz_dom
  obtain ⟨hx_ball1, hx_ball2, _, _, _, _, _⟩ :=
    fastTransition_ordinary_ball g Φ κ hw₀_box hord_diff
  have hclocks_x : ((fastChartData A).point x).1 ∈ mixedFastClocks P.threshold P.offset 1 :=
    mixedFastClocks_of_strong_center P hLre_z hWre_z hK_z hang_z hdist_clk
  have hx_central : x ∈ fastCentralDomain P κ := ⟨hx_ball1, hclocks_x⟩
  have hbin_x : binModulus (fastExtension D) g.ratioNode x ∈ binRange p :=
    (fastTransition_binModulus_mem_binRange g hε_tar_pos.le hε_tar_log
      (hB_diff g.ratioNode) hZ_diff hbin₀).1
  have hx_base : x ∈ fastExpansionBase P g Φ κ [] N p := by
    refine ⟨hx_central, hbin_x, fun ν hν _ hνN => ?_⟩
    exfalso
    linarith
  refine ⟨hx_base, fun v hv => ?_⟩
  have hv_le : ‖v‖ ≤ ρ := hv.le
  have hv1_lt : ‖v.1‖ < 1 / 2 := by
    have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have h2 : ρ ≤ 1 / 4 := min_le_left _ _
    linarith
  have hshift_clocks : ((fastChartData A).point x + v).1 ∈
      mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 :=
    mixedFastClocks_of_central_shift P hclocks_x (by simp) hv1_lt
  have hpt_inner : ((fastChartData A).point x).2 ∈ mixedFastInnerBox S :=
    hbox (complexOrdinaryPart x) hx_ball2
  have hv2_le : ‖v.2‖ ≤ ρ_box :=
    (norm_snd_le v).trans (hv_le.trans (min_le_right _ _))
  have hshift_box : ((fastChartData A).point x + v).2 ∈ mixedFastOuterBox S :=
    mixedFastOuterBox_of_inner_shift hpt_inner hv2_le
  have hshift_mem : (fastChartData A).point x + v ∈
      mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S :=
    ⟨hshift_clocks, hshift_box⟩
  refine ⟨hshift_mem, ⟨fun ν hν _ hνN => by exfalso; linarith, ?_⟩⟩
  have hempty : {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N} = ∅ := by
    ext ν
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fastChargeSet_below_empty_of_nonpos hN
  rw [hempty, finsum_mem_empty, sub_zero]
  have hout_le : ‖Function.uncurry P.output ((fastChartData A).point x + v)‖ ≤ P.outputBound :=
    P.output_bounded ((fastChartData A).point x + v).1 hshift_clocks
      ((fastChartData A).point x + v).2 hshift_box
  have hbg_z : ∀ l, (T.geometry.determination sign (g.leadingNode 1)).background z l =
      (fastExtension D).background (T.ordinary.value z) l :=
    hT_rooms.1 sign (g.leadingNode 1) z hz_dom
  have hscale_i_eq : flagScales (fastExtension D) (T.input z) (g.leadingNode 1) =
      (T.geometry.determination sign (g.leadingNode 1)).scale (g.leadingNode 1) z :=
    flagScales_input_eq_scale (fastExtension D) T hz_dom hbg_z (g.leadingNode 1)
  have hZ0_re_pos : 0 < (flagScales (fastExtension D) (T.input z) (g.leadingNode 1)).re := by
    rw [hscale_i_eq]
    have href_pos := T.geometry.reference_positive sign (g.leadingNode 1) (g.leadingNode 1) z.re hz_dom.1
    have hden_pos : 0 < (1 + T.path.referenceLog (g.leadingNode 1) z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    exact (div_pos (Real.exp_pos _) hden_pos).trans_le
      (T.geometry.retained_buffer sign (g.leadingNode 1) (g.leadingNode 1) z le_rfl hz_dom)
  have hZx_diff : ‖flagScales (fastExtension D) x (g.leadingNode 1) -
      flagScales (fastExtension D) (T.input z) (g.leadingNode 1)‖ ≤ 1 :=
    (hZ_diff (g.leadingNode 1) le_rfl).trans hε_tar_le_1
  have hZx_re_ge : -1 ≤ (flagScales (fastExtension D) x (g.leadingNode 1)).re := by
    have habs : |(flagScales (fastExtension D) x (g.leadingNode 1) -
        flagScales (fastExtension D) (T.input z) (g.leadingNode 1)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans hZx_diff
    have h1 := (abs_le.mp habs).1
    simp only [Complex.sub_re] at h1
    linarith
  have hA1_pos : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hNε_pos : 0 < ε - N := by linarith
  have hexp_ge : 1 ≤ Real.exp ((ε - N) * g.leadingCoeff 1) *
      Real.exp (-((N - ε) * g.leadingCoeff 1 *
        (flagScales (fastExtension D) x (g.leadingNode 1)).re)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (ε - N) * g.leadingCoeff 1 +
        -((N - ε) * g.leadingCoeff 1 * (flagScales (fastExtension D) x (g.leadingNode 1)).re) =
        (ε - N) * g.leadingCoeff 1 *
          (1 + (flagScales (fastExtension D) x (g.leadingNode 1)).re) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg hNε_pos.le hA1_pos.le) (by linarith)
  calc
    ‖Function.uncurry P.output ((fastChartData A).point x + v)‖ ≤ P.outputBound := hout_le
    _ ≤ max P.outputBound 0 := le_max_left _ _
    _ = max P.outputBound 0 * 1 := (mul_one _).symm
    _ ≤ max P.outputBound 0 * (Real.exp ((ε - N) * g.leadingCoeff 1) *
          Real.exp (-((N - ε) * g.leadingCoeff 1 *
            (flagScales (fastExtension D) x (g.leadingNode 1)).re))) :=
      mul_le_mul_of_nonneg_left hexp_ge (le_max_right _ _)
    _ = K₁ * Real.exp (-((N - ε) * g.leadingCoeff 1 *
          (flagScales (fastExtension D) x (g.leadingNode 1)).re)) := by
      dsimp [K₁]; ring

private theorem fastSlotExponent_zero_of_lt_leading {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (s : FastSlotIndex g)
    {l : Fin m} (hl : l < g.leadingNode 1) :
    fastSlotExponent g ω ν s.1 l = 0 := by
  have ho : otherMixedClock 1 = 0 := rfl
  have h10 : g.leadingNode 1 < g.leadingNode 0 := by simpa [ho] using g.dominant_earlier
  have hl0 : l < g.leadingNode 0 := lt_trans hl h10
  have hlead_c : ∀ c : Fin 2, l < g.leadingNode c := by
    intro c
    fin_cases c
    · exact hl0
    · exact hl
  rcases s with ⟨slot, hslot⟩
  cases slot with
  | charge =>
    change fastChargeWeight ν * (A.primary (g.primaryIndex 1)).coefficient l = 0
    rw [g.leading_before 1 l hl, mul_zero]
  | shift =>
    change ω * (A.primary (g.primaryIndex (otherMixedClock 1))).coefficient l = 0
    rw [ho, g.leading_before 0 l hl0, mul_zero]
  | shiftNode r =>
    have hr : g.leadingNode 0 ≤ r := by
      by_contra hlt
      exact hslot (by simpa [ho, MixedUnbalancedGeometry.clockRow] using
        g.leading_before 0 r (lt_of_not_ge hlt))
    have hlr : l ≤ r := le_of_lt (lt_of_lt_of_le hl0 hr)
    change ω * (A.primary (g.primaryIndex (otherMixedClock 1))).coefficient l -
      F.coefficient r l = 0
    rw [ho, g.leading_before 0 l hl0, F.triangular r l hlr]
    ring
  | shiftOrdinary =>
    change ω * (A.primary (g.primaryIndex (otherMixedClock 1))).coefficient l = 0
    rw [ho, g.leading_before 0 l hl0, mul_zero]
  | inverse =>
    exact F.triangular g.ratioNode l (le_of_lt (lt_trans hl g.leading_lt_ratio))
  | thetaNode c r =>
    have hr : g.leadingNode c ≤ r := by
      by_contra hlt
      exact hslot.1 (by simpa [MixedUnbalancedGeometry.clockRow] using
        g.leading_before c r (lt_of_not_ge hlt))
    have hlc : l ≤ g.leadingNode c := le_of_lt (hlead_c c)
    have hlr : l ≤ r := le_trans hlc hr
    change F.coefficient (g.leadingNode c) l - F.coefficient r l = 0
    rw [F.triangular (g.leadingNode c) l hlc, F.triangular r l hlr, sub_self]
  | thetaOrdinary c =>
    exact F.triangular (g.leadingNode c) l (le_of_lt (hlead_c c))
  | leadInverse c =>
    exact F.triangular (g.leadingNode c) l (le_of_lt (hlead_c c))

private theorem fastFlagShiftFrom_scale_perturb
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (s : FastSlotIndex g)
    {x₀ x : ComplexSpace (n + k)}
    (hZ : ∀ l : Fin m, g.leadingNode 1 ≤ l →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ 1) :
    ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g ω ν s.1) x‖ ≤
      Real.exp (∑ l : Fin m, |fastSlotExponent g ω ν s.1 l|) *
        ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g ω ν s.1) x₀‖ := by
  let E := fastExtension D
  let e := fastSlotExponent g ω ν s.1
  have hshift : ∀ y : ComplexSpace (n + k),
      flagShiftFrom E 0 e y = Complex.exp (-∑ l : Fin m, (e l : ℂ) * flagScales E y l) := by
    intro y
    unfold flagShiftFrom
    congr 1
  have hsplit : (-∑ l : Fin m, (e l : ℂ) * flagScales E x l) =
      (-∑ l : Fin m, (e l : ℂ) * (flagScales E x l - flagScales E x₀ l)) +
        (-∑ l : Fin m, (e l : ℂ) * flagScales E x₀ l) := by
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hshift x, hshift x₀, hsplit, Complex.exp_add, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc
    (-∑ l : Fin m, (e l : ℂ) * (flagScales E x l - flagScales E x₀ l)).re
      ≤ ‖-∑ l : Fin m, (e l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ :=
        Complex.re_le_norm _
    _ = ‖∑ l : Fin m, (e l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ := norm_neg _
    _ ≤ ∑ l : Fin m, ‖(e l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin m, |e l| := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hl : l < g.leadingNode 1
      · have h0 : e l = 0 := fastSlotExponent_zero_of_lt_leading g ω ν s hl
        rw [h0, abs_zero, zero_mul]
      · have hle : g.leadingNode 1 ≤ l := not_lt.mp hl
        calc
          |e l| * ‖flagScales E x l - flagScales E x₀ l‖ ≤ |e l| * 1 :=
            mul_le_mul_of_nonneg_left (hZ l hle) (abs_nonneg _)
          _ = |e l| := mul_one _

private theorem fastPointAt_zero_mem_fastPresRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {ν : ℝ} (hν : 0 ≤ ν) {p : ℤ} {x : ComplexSpace (n + k)}
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (hslot : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 t‖ ≤ κ.slot / 2)
    (hsec : -‖(fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x)‖ / 2 <
      ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x)).re)
    (hc256 : 256 ≤ ‖(fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x)‖)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1
        .shift trivial‖ →
      mixedChartPoleFree S (fastFiberOrder ν)
        ((fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x)) z) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x) ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y := B.pointAt 0 x with hy
  have hr := κ.slot_pos
  have hrpos := κ.radius_pos
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hxb
  have hxb4 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith) hxb
  have hxc2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hxb2
  have hxo : complexOrdinaryPart x ∈ Y.ordinaryDomain := κ.ball_inside hxb4
  obtain ⟨hamp, hst, hpar⟩ := κ.ball_cover (complexOrdinaryPart x) hxb2
  obtain ⟨hN_small, hDn_small⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1
    (fun t => by linarith [hslot t]) y.2
  have hunit_ne := fastPreChart_pole_unit_ne_zero' g (complexOrdinaryPart x)
  have hne : g.ratioUnit (fastExtension D) y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) ≠ 0 := by
    refine mul_ne_zero hunit_ne ?_
    intro h0
    have h1 : ∑ t, Q.numerator t y.2 * y.1 t = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hN_small
    norm_num at hN_small
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ := hbin.1
  have hpos2 : 0 < (2 : ℝ) ^ (p - 2) := zpow_pos (by norm_num) _
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le hpos2 hbin1
  have hyinv : y.1 Q.inverseSlot = Z⁻¹ :=
    fastSlotAt_inverse_pointAt_zero g (fastChartData A) (fastOmega_pos S) ν hν x
  have hyinvpos : 0 < ‖y.1 Q.inverseSlot‖ := by
    rw [hyinv, norm_inv, inv_pos]
    exact hZpos
  have hN' : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD' : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD_low : 3 / 4 ≤ ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.denominator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by linarith
  have hreg : Q.Regular y := ⟨norm_pos_iff.mp hyinvpos, norm_pos_iff.mp hDpos⟩
  have hu := fastRatioUnit_lower_ball' g Φ κ (complexOrdinaryPart x) hxc2
  have hunorm : 4096 * κ.cutoff ≤ ‖Q.unit y.2‖ := le_trans κ.cutoff_small hu
  set c := Q.value y with hc
  have hcval : c = Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := rfl
  have hclow : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    rw [hcval, norm_div, norm_mul, norm_mul]
    rw [le_div_iff₀ (mul_pos hyinvpos hDpos)]
    rw [hyinv, norm_inv]
    have hcut := κ.cutoff_pos
    have h1 : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * (5 / 4)) ≤
        ‖Q.unit y.2‖ * (3 / 4) := by
      have h2 : (2 : ℝ) ^ (p - 2) * ‖Z‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hZpos]; exact hbin1
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) (by positivity : (0 : ℝ) ≤ 4096 * κ.cutoff))
        (sub_nonneg.mpr h2)]
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖)
        ≤ 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * (5 / 4)) := by gcongr
      _ ≤ ‖Q.unit y.2‖ * (3 / 4) := h1
      _ ≤ ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by gcongr
  have hcut : 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) < ‖c‖ := by
    have hcm := fastCutoff_margin' κ.cutoff_pos hclow hc256
    linarith
  have hpf0 : mixedChartPoleFree S (fastFiberOrder ν) c 0 := by
    refine hdisc 0 ?_
    rw [norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  refine ⟨hxo, hamp, hst, hpar, fun t => lt_of_le_of_lt (hslot t) (by linarith), hne,
    fun _ => ⟨hreg, ⟨hcut, hsec, by simp, hpar, hpf0, hpf0⟩, hdisc⟩,
    fastRatioUnit_room_floor' κ hu⟩

private theorem mixedChartPoleFree_of_norm_lt_abs_im
    (S : MixedSpec) (M : ℕ) {c β : ℂ} (h : ‖β‖ < |c.im|) :
    mixedChartPoleFree S M c β := by
  intro μ l hl _ heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Complex.sub_im,
    Complex.zero_im] at him
  have hsub : c.im - β.im ≠ 0 := by
    intro h0
    have heq_im : c.im = β.im := sub_eq_zero.mp h0
    have hle : |c.im| ≤ ‖β‖ := heq_im ▸ Complex.abs_im_le_norm β
    linarith
  exact mul_ne_zero (Int.cast_ne_zero.mpr hl) hsub him

private theorem fastPoleRatio_shifted_sector_and_poleFree
    (S : MixedSpec) {L₀ W₀ ΔL ΔW : ℂ}
    (hc512 : 512 ≤ ‖W₀ / L₀‖)
    (hc_re : -(‖W₀ / L₀‖ / 4) ≤ (W₀ / L₀).re)
    (hc_im : 10 * ‖W₀ / L₀‖ / ‖L₀‖ ≤ |(W₀ / L₀).im|)
    (hL32 : 32 ≤ ‖L₀‖)
    (hΔL : ‖ΔL‖ < 1) (hΔW : ‖ΔW‖ < 1) :
    256 ≤ ‖(W₀ + ΔW) / (L₀ + ΔL)‖ ∧
      -‖(W₀ + ΔW) / (L₀ + ΔL)‖ / 2 < ((W₀ + ΔW) / (L₀ + ΔL)).re ∧
      ∀ (M : ℕ) (z : ℂ), ‖z‖ ≤ 2 / ‖L₀‖ →
        mixedChartPoleFree S M ((W₀ + ΔW) / (L₀ + ΔL)) z := by
  let c₀ : ℂ := W₀ / L₀
  let c : ℂ := (W₀ + ΔW) / (L₀ + ΔL)
  have hL0_pos : 0 < ‖L₀‖ := by linarith
  have hL0_ne : L₀ ≠ 0 := norm_pos_iff.mp hL0_pos
  have hL_sum_lower : (1 / 2 : ℝ) * ‖L₀‖ ≤ ‖L₀ + ΔL‖ := by
    have h1 := norm_sub_norm_le L₀ (-ΔL)
    rw [norm_neg, sub_neg_eq_add] at h1
    linarith
  have hL_sum_pos : 0 < ‖L₀ + ΔL‖ := by linarith
  have hL_sum_ne : L₀ + ΔL ≠ 0 := norm_pos_iff.mp hL_sum_pos
  have hc_diff_eq : c - c₀ = (ΔW - c₀ * ΔL) / (L₀ + ΔL) := by
    dsimp [c, c₀]
    field_simp [hL0_ne, hL_sum_ne]
    ring
  have hnum_le : ‖ΔW - c₀ * ΔL‖ ≤ 2 * ‖c₀‖ := by
    calc
      ‖ΔW - c₀ * ΔL‖ ≤ ‖ΔW‖ + ‖c₀ * ΔL‖ := norm_sub_le _ _
      _ = ‖ΔW‖ + ‖c₀‖ * ‖ΔL‖ := by rw [norm_mul]
      _ ≤ 1 + ‖c₀‖ * 1 := add_le_add hΔW.le (mul_le_mul_of_nonneg_left hΔL.le (norm_nonneg _))
      _ ≤ 2 * ‖c₀‖ := by dsimp [c₀] at *; linarith
  have hc_diff_le : ‖c - c₀‖ ≤ 4 * ‖c₀‖ / ‖L₀‖ := by
    rw [hc_diff_eq, norm_div]
    calc
      ‖ΔW - c₀ * ΔL‖ / ‖L₀ + ΔL‖ ≤ (2 * ‖c₀‖) / ((1 / 2 : ℝ) * ‖L₀‖) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hL_sum_lower
      _ = 4 * ‖c₀‖ / ‖L₀‖ := by ring
  have hc_diff_eighth : ‖c - c₀‖ ≤ (1 / 8 : ℝ) * ‖c₀‖ := by
    have h4 : 4 * ‖c₀‖ / ‖L₀‖ ≤ (1 / 8 : ℝ) * ‖c₀‖ := by
      rw [div_le_iff₀ hL0_pos]
      nlinarith [norm_nonneg c₀]
    exact hc_diff_le.trans h4
  have hc_norm_lower : (7 / 8 : ℝ) * ‖c₀‖ ≤ ‖c‖ := by
    have h1 := norm_sub_norm_le c₀ (c₀ - c)
    rw [sub_sub_cancel, norm_sub_rev] at h1
    linarith
  have hc256 : 256 ≤ ‖c‖ := by
    dsimp [c₀] at hc_norm_lower
    linarith
  have hsec : -‖c‖ / 2 < c.re := by
    have hre_diff : |c.re - c₀.re| ≤ ‖c - c₀‖ := by
      simpa using Complex.abs_re_le_norm (c - c₀)
    have hre_lower : c₀.re - ‖c - c₀‖ ≤ c.re := by
      linarith [(abs_le.mp hre_diff).1]
    have hc0_pos : 0 < ‖c₀‖ := by dsimp [c₀]; linarith
    dsimp [c₀] at *
    linarith
  have him_lower : 6 * ‖c₀‖ / ‖L₀‖ ≤ |c.im| := by
    have him_diff : |c₀.im| - |c.im| ≤ ‖c - c₀‖ :=
      (abs_sub_abs_le_abs_sub c₀.im c.im).trans
        (by rw [abs_sub_comm]; exact Complex.abs_im_le_norm (c - c₀))
    have h1 : |c₀.im| - ‖c - c₀‖ ≤ |c.im| := by
      linarith
    have h10 : 6 * ‖c₀‖ / ‖L₀‖ + 4 * ‖c₀‖ / ‖L₀‖ = 10 * ‖c₀‖ / ‖L₀‖ := by ring
    dsimp [c₀] at *
    linarith
  refine ⟨hc256, hsec, fun M z hz => mixedChartPoleFree_of_norm_lt_abs_im S M ?_⟩
  have h6 : 6 / ‖L₀‖ ≤ 6 * ‖c₀‖ / ‖L₀‖ := by
    apply div_le_div_of_nonneg_right _ hL0_pos.le
    dsimp [c₀]
    linarith
  have hlt : 2 / ‖L₀‖ < 6 / ‖L₀‖ := div_lt_div_of_pos_right (by norm_num) hL0_pos
  linarith

private theorem one_le_fastChargeWeight_of_mem_fastChargeSet {ν : ℝ} (hν : ν ∈ fastChargeSet) :
    1 ≤ fastChargeWeight ν := by
  rcases hν with ⟨j, rfl⟩
  unfold fastChargeWeight
  split_ifs with h0
  · exact le_rfl
  · have hj0 : j ≠ 0 := fun h => h0 (by simp [h])
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0

private theorem fastPointAt_zero_slot_norm_le_one_of_mem_fastChargeSet
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {ν : ℝ} (hν : 0 ≤ ν) (hmem : ν ∈ fastChargeSet)
    {x : ComplexSpace (n + k)}
    (hWre : 0 ≤ (((fastChartData A).point x).1.2).re)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) :
    ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 t‖ ≤
      ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) 1 zero_le_one).pointAt 0 x).1 t‖ := by
  let s : FastSlotIndex g := (fastSlotEquiv g).symm t
  have ht : t = fastSlotEquiv g s := ((fastSlotEquiv g).apply_symm_apply t).symm
  rw [ht]
  by_cases hch : s.1 = .charge
  · have hs_eq : s = (⟨.charge, trivial⟩ : FastSlotIndex g) := Subtype.ext hch
    rw [hs_eq]
    change ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1
        .charge trivial‖ ≤
      ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) 1 zero_le_one).pointAt 0 x).1
        .charge trivial‖
    rw [fastSlotAt_charge_pointAt_zero g (fastChartData A) (fastOmega_pos S) ν hν x,
      fastSlotAt_charge_pointAt_zero g (fastChartData A) (fastOmega_pos S) 1 zero_le_one x,
      Complex.norm_exp, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hw : fastChargeWeight 1 = 1 := by simp [fastChargeWeight]
    have h1 := one_le_fastChargeWeight_of_mem_fastChargeSet hmem
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero, hw]
    change -fastChargeWeight ν * (((fastChartData A).point x).1.2).re ≤
      -1 * (((fastChartData A).point x).1.2).re
    nlinarith
  · rw [fast_pointAt_zero_slot g (fastChartData A) (fastOmega_pos S) ν hν x s,
      fast_pointAt_zero_slot g (fastChartData A) (fastOmega_pos S) 1 zero_le_one x s]
    have hexp : fastSlotExponent g (fastOmega S : ℝ) ν s.1 =
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 := by
      rcases s with ⟨sv, hsv⟩
      cases sv with
      | charge => exact False.elim (hch rfl)
      | _ => rfl
    have hfac : fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 =
        fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) 1 s.1 := by
      rcases s with ⟨sv, hsv⟩
      cases sv with
      | charge => exact False.elim (hch rfl)
      | _ => rfl
    rw [hexp, hfac]

private theorem fastSlotAt_shift_slotShift_norm_le
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {ν : ℝ} (hν : 0 ≤ ν)
    {L₀ : ℂ} (hL1 : 1 ≤ ‖L₀‖)
    (hL_re : ((1 / (fastOmega S : ℝ)) + 1) * (Real.log ‖L₀‖ + 1) ≤ L₀.re)
    {x : ComplexSpace (n + k)} {v : ℂ × ℂ}
    (hΔL : ‖(((fastChartData A).point x).1.1 + v.1) - L₀‖ < 1) :
    ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1)
      .shift trivial‖ ≤ 1 / ‖L₀‖ := by
  have hω : 0 < (fastOmega S : ℝ) := fastOmega_pos S
  have hL0_pos : 0 < ‖L₀‖ := lt_of_lt_of_le zero_lt_one hL1
  have hlog_nn : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg hL1
  rw [fastSlotAt_shift_slotShift g (fastOmega S : ℝ) ν v
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
    fastSlotAt_shift_pointAt_zero g (fastChartData A) (fastOmega_pos S) ν hν x,
    ← Complex.exp_add]
  have hsum : -((fastOmega S : ℝ) : ℂ) *
      flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 1))
        ((fastChartData A).clock (otherMixedClock 1)) x +
      -((fastOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock 1) =
    -((fastOmega S : ℝ) : ℂ) * (((fastChartData A).point x).1.1 + v.1) := by
    change -((fastOmega S : ℝ) : ℂ) * ((fastChartData A).point x).1.1 +
      -((fastOmega S : ℝ) : ℂ) * v.1 = _
    ring
  rw [hsum, Complex.norm_exp]
  have hre_diff : |(((fastChartData A).point x).1.1 + v.1).re - L₀.re| < 1 := by
    exact (Complex.abs_re_le_norm ((((fastChartData A).point x).1.1 + v.1) - L₀)).trans_lt hΔL
  have hre_low : L₀.re - 1 ≤ (((fastChartData A).point x).1.1 + v.1).re := by
    linarith [(abs_lt.mp hre_diff).1]
  have h1 : (1 / (fastOmega S : ℝ)) * Real.log ‖L₀‖ + 1 ≤ L₀.re := by
    have : (1 / (fastOmega S : ℝ)) * Real.log ‖L₀‖ + 1 ≤
        ((1 / (fastOmega S : ℝ)) + 1) * (Real.log ‖L₀‖ + 1) := by
      have : 0 ≤ 1 / (fastOmega S : ℝ) := by positivity
      nlinarith
    linarith
  have h2 : Real.log ‖L₀‖ ≤ (fastOmega S : ℝ) * (((fastChartData A).point x).1.1 + v.1).re := by
    have hle : (1 / (fastOmega S : ℝ)) * Real.log ‖L₀‖ ≤ (((fastChartData A).point x).1.1 + v.1).re := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hω.le
    have hcancel : (fastOmega S : ℝ) * ((1 / (fastOmega S : ℝ)) * Real.log ‖L₀‖) = Real.log ‖L₀‖ := by
      field_simp [hω.ne']
    linarith
  have hexp_re : (-((fastOmega S : ℝ) : ℂ) * (((fastChartData A).point x).1.1 + v.1)).re =
      -(fastOmega S : ℝ) * (((fastChartData A).point x).1.1 + v.1).re := by
    simp [Complex.mul_re]
  rw [hexp_re, one_div, ← Real.exp_log hL0_pos, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem exists_fastSlotFactor_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ K_fac : ℝ, 1 ≤ K_fac ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ s : FastSlotIndex g,
          ‖fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 w‖ ≤ K_fac := by
  classical
  let center : ComplexSpace n := fun i => (b i : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self (by linarith [κ.radius_pos])⟩
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := fun w hw =>
    κ.ball_inside (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos])))
  have h_each : ∀ s : FastSlotIndex g, ∃ B_s : ℝ, 0 ≤ B_s ∧
      ∀ w ∈ Kset, ‖fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 w‖ ≤ B_s := by
    intro s
    have hcont : ContinuousOn
        (fun w => ‖fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 w‖) Kset :=
      ((fastSlotFactor_analytic g (fastChartData A) (fastOmega S : ℝ) ν s.1).continuousOn.mono
        hK_ord).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
    exact ⟨‖fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 w₀‖,
      norm_nonneg _, fun w hw => hw₀ hw⟩
  choose B_s hB_nn hB_le using h_each
  refine ⟨1 + ∑ s : FastSlotIndex g, B_s s,
    le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => hB_nn s), fun w hw s => ?_⟩
  have hsingle : B_s s ≤ ∑ s' : FastSlotIndex g, B_s s' :=
    Finset.single_le_sum (fun s' _ => hB_nn s') (Finset.mem_univ s)
  linarith [hB_le s w hw]

private def fastUnitFactorPres {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation E where
  count := Fintype.card (FastSlotIndex g)
  exponent t := fastSlotExponent g ω ν ((fastSlotEquiv g).symm t).1
  exponent_positive _ := fastSlot_exponent_pos g hω hν _
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_mixedChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1.1
  factor _ := fun _ => 1
  factor_analytic _ := analyticOnNhd_const
  room := ∅
  room_open := isOpen_empty
  value := fun _ => 0
  analytic := analyticOnNhd_const

private theorem fastSlotArgument_ball_bound
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν)
    {K_fac : ℝ} (hK_fac1 : 1 ≤ K_fac)
    (hK_fac : ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ s : FastSlotIndex g,
        ‖fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 w‖ ≤ K_fac)
    {x₀ x : ComplexSpace (n + k)}
    (hx_ord : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius))
    (hZ : ∀ l : Fin m, g.leadingNode 1 ≤ l →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ 1)
    (harg₀ : ∀ t,
      ‖(fastUnitFactorPres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀‖ ≤
        (κ.slot / 2) / (K_fac * Real.exp (∑ s : FastSlotIndex g, ∑ l : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) ν s.1 l|))) :
    ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 t‖ ≤
      κ.slot / 2 := by
  intro t
  let s : FastSlotIndex g := (fastSlotEquiv g).symm t
  have ht : t = fastSlotEquiv g s := ((fastSlotEquiv g).apply_symm_apply t).symm
  rw [ht, fast_pointAt_zero_slot g (fastChartData A) (fastOmega_pos S) ν hν x s]
  change ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g (fastOmega S : ℝ) ν s.1) x *
      fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 (complexOrdinaryPart x)‖ ≤
    κ.slot / 2
  rw [norm_mul]
  have hshift := fastFlagShiftFrom_scale_perturb g (fastOmega S : ℝ) ν s hZ
  have hunit_arg : ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g (fastOmega S : ℝ) ν s.1) x₀‖ =
      ‖(fastUnitFactorPres g (fastChartData A) (fastOmega_pos S) ν hν).argument (fastSlotEquiv g s) x₀‖ := by
    change _ = ‖flagShiftFrom (fastExtension D) 0
      (fastSlotExponent g (fastOmega S : ℝ) ν ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) x₀ * 1‖
    rw [(fastSlotEquiv g).symm_apply_apply, mul_one]
  have hexp_le : Real.exp (∑ l : Fin m, |fastSlotExponent g (fastOmega S : ℝ) ν s.1 l|) ≤
      Real.exp (∑ s' : FastSlotIndex g, ∑ l : Fin m, |fastSlotExponent g (fastOmega S : ℝ) ν s'.1 l|) := by
    apply Real.exp_le_exp.mpr
    exact Finset.single_le_sum
      (f := fun s' : FastSlotIndex g => ∑ l : Fin m, |fastSlotExponent g (fastOmega S : ℝ) ν s'.1 l|)
      (fun s' _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
      (Finset.mem_univ s)
  let E_all : ℝ := Real.exp (∑ s' : FastSlotIndex g, ∑ l : Fin m,
    |fastSlotExponent g (fastOmega S : ℝ) ν s'.1 l|)
  have hE_pos : 0 < E_all := Real.exp_pos _
  have hKE_pos : 0 < K_fac * E_all := mul_pos (lt_of_lt_of_le zero_lt_one hK_fac1) hE_pos
  have hfac_le := hK_fac (complexOrdinaryPart x) hx_ord s
  have harg_s := harg₀ (fastSlotEquiv g s)
  rw [← hunit_arg] at harg_s
  calc
    ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g (fastOmega S : ℝ) ν s.1) x‖ *
        ‖fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν s.1 (complexOrdinaryPart x)‖
      ≤ (E_all * ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g (fastOmega S : ℝ) ν s.1) x₀‖) *
          K_fac := by
        refine mul_le_mul ?_ hfac_le (norm_nonneg _) (by positivity)
        exact hshift.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
    _ = (K_fac * E_all) *
          ‖flagShiftFrom (fastExtension D) 0 (fastSlotExponent g (fastOmega S : ℝ) ν s.1) x₀‖ := by ring
    _ ≤ (K_fac * E_all) * ((κ.slot / 2) / (K_fac * E_all)) :=
        mul_le_mul_of_nonneg_left harg_s hKE_pos.le
    _ = κ.slot / 2 := mul_div_cancel₀ _ hKE_pos.ne'

private theorem fastPoleRatio_slotShift_bounds_of_center
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {ν : ℝ} (hν : 0 ≤ ν)
    {L₀ W₀ : ℂ}
    (hL32 : 32 ≤ ‖L₀‖)
    (hL_re : ((1 / (fastOmega S : ℝ)) + 1) * (Real.log ‖L₀‖ + 1) ≤ L₀.re)
    (hc512 : 512 ≤ ‖W₀ / L₀‖)
    (hc_re : -(‖W₀ / L₀‖ / 4) ≤ (W₀ / L₀).re)
    (hc_im : 10 * ‖W₀ / L₀‖ / ‖L₀‖ ≤ |(W₀ / L₀).im|)
    {x : ComplexSpace (n + k)}
    (hdist : dist ((fastChartData A).point x).1 (L₀, W₀) < 1 / 2)
    {u : ℂ × ℂ} (hu : ‖u‖ < 1 / 2) :
    256 ≤ ‖(fastPoleRatio g (fastExtension D)).value
        (fastSlotShift g (fastOmega S : ℝ) ν u
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
          complexOrdinaryPart x)‖ ∧
      -‖(fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν u
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
            complexOrdinaryPart x)‖ / 2 <
        ((fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν u
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
            complexOrdinaryPart x)).re ∧
      ∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g
          (fastSlotShift g (fastOmega S : ℝ) ν u
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1)
          .shift trivial‖ →
        mixedChartPoleFree S (fastFiberOrder ν)
          ((fastPoleRatio g (fastExtension D)).value
            (fastSlotShift g (fastOmega S : ℝ) ν u
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
              complexOrdinaryPart x)) z := by
  have hnorm_dist : ‖((fastChartData A).point x).1 - (L₀, W₀)‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hdist
  have hL_diff : ‖((fastChartData A).point x).1.1 - L₀‖ < 1 / 2 :=
    (norm_fst_le (((fastChartData A).point x).1 - (L₀, W₀))).trans_lt hnorm_dist
  have hW_diff : ‖((fastChartData A).point x).1.2 - W₀‖ < 1 / 2 :=
    (norm_snd_le (((fastChartData A).point x).1 - (L₀, W₀))).trans_lt hnorm_dist
  have hu1 : ‖u.1‖ < 1 / 2 := (norm_fst_le u).trans_lt hu
  have hu2 : ‖u.2‖ < 1 / 2 := (norm_snd_le u).trans_lt hu
  let ΔL : ℂ := (((fastChartData A).point x).1.1 + u.1) - L₀
  let ΔW : ℂ := (((fastChartData A).point x).1.2 + u.2) - W₀
  have hΔL : ‖ΔL‖ < 1 := by
    calc
      ‖ΔL‖ = ‖(((fastChartData A).point x).1.1 - L₀) + u.1‖ := by dsimp [ΔL]; congr 1; ring
      _ ≤ ‖((fastChartData A).point x).1.1 - L₀‖ + ‖u.1‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hL_diff hu1
      _ = 1 := by norm_num
  have hΔW : ‖ΔW‖ < 1 := by
    calc
      ‖ΔW‖ = ‖(((fastChartData A).point x).1.2 - W₀) + u.2‖ := by dsimp [ΔW]; congr 1; ring
      _ ≤ ‖((fastChartData A).point x).1.2 - W₀‖ + ‖u.2‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hW_diff hu2
      _ = 1 := by norm_num
  have hval : (fastPoleRatio g (fastExtension D)).value
      (fastSlotShift g (fastOmega S : ℝ) ν u
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
        complexOrdinaryPart x) = (W₀ + ΔW) / (L₀ + ΔL) := by
    rw [fastPoleRatio_value_slotShift_pointAt_zero g (fastChartData A) (fastOmega_pos S) ν hν u x]
    change (((fastChartData A).point x).1.2 + u.2) / (((fastChartData A).point x).1.1 + u.1) =
      (W₀ + ΔW) / (L₀ + ΔL)
    dsimp [ΔL, ΔW]
    rw [add_sub_cancel, add_sub_cancel]
  obtain ⟨hc256, hsec, hpf⟩ :=
    fastPoleRatio_shifted_sector_and_poleFree S hc512 hc_re hc_im hL32 hΔL hΔW
  have hshift_norm : ‖fastSlotAt g
      (fastSlotShift g (fastOmega S : ℝ) ν u
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1)
      .shift trivial‖ ≤ 1 / ‖L₀‖ :=
    fastSlotAt_shift_slotShift_norm_le g hν (by linarith) hL_re hΔL
  rw [hval]
  refine ⟨hc256, hsec, fun z hz => hpf (fastFiberOrder ν) z ?_⟩
  calc
    ‖z‖ ≤ 2 * (1 / ‖L₀‖) := hz.trans (mul_le_mul_of_nonneg_left hshift_norm (by norm_num))
    _ = 2 / ‖L₀‖ := by ring

private theorem fastExpansionBase_and_shiftedRoom_of_ball
    (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (hbox : ∀ w ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius,
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S)
    {N ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2)
    (hρ_outer : ρ ≤ min (mixedFastPassageAmplitude (mixedRoomData S))
      (min (S.stateRadius / 8) (S.parameterRadius / 4)))
    (hρ_coeff : ρ ≤ min κ.amplitude (min κ.state κ.parameter))
    (hρ_slot : (1 + ρ) * Real.exp (max (max N 1) (fastOmega S : ℝ) * ρ) ≤ 3)
    {L₀ W₀ : ℂ}
    (hLre : 2 * P.threshold < L₀.re)
    (hWre : 2 * P.threshold < W₀.re)
    (hK : 4 * P.offset * (Real.log ‖L₀‖ + 1) < L₀.re)
    (hL_re_omega : ((1 / (fastOmega S : ℝ)) + 1) * (Real.log ‖L₀‖ + 1) ≤ L₀.re)
    (hang : ‖L₀‖ < (5 / 2 : ℝ) * L₀.re ∨
      (0 < (W₀ * (starRingEnd ℂ) L₀).re ∧
        4 * P.offset * (Real.log ‖L₀‖ + 1) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re))
    (hc512 : 512 ≤ ‖W₀ / L₀‖)
    (hc_re : -(‖W₀ / L₀‖ / 4) ≤ (W₀ / L₀).re)
    (hc_im : 10 * ‖W₀ / L₀‖ / ‖L₀‖ ≤ |(W₀ / L₀).im|)
    {p : ℤ} {x : ComplexSpace (n + k)}
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (hdist : dist ((fastChartData A).point x).1 (L₀, W₀) < 1 / 2)
    (hslot1 : ∀ t,
      ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) 1 zero_le_one).pointAt 0 x).1 t‖ ≤
        κ.slot / 2) :
    x ∈ fastExpansionBase P g Φ κ [] N p ∧
      ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < ρ →
        (fastChartData A).point x + v ∈
            mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S ∧
          ∀ (ν : ℝ) (hν : 0 ≤ ν), ν ∈ fastChargeSet → ν < N →
            ((fastSlotShift g (fastOmega S : ℝ) ν v.1
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).2),
              fastCoefficientPoint (fastChartData A)
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).2 + v.2) ∈
              fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                ν false p := by
  have hT132 : 132 ≤ P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hL32 : 32 ≤ ‖L₀‖ := by
    have := Complex.re_le_norm L₀
    linarith
  have hW_re_x : 0 ≤ (((fastChartData A).point x).1.2).re := by
    have hnorm_dist : ‖((fastChartData A).point x).1 - (L₀, W₀)‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hdist
    have hW_diff : ‖((fastChartData A).point x).1.2 - W₀‖ < 1 / 2 :=
      (norm_snd_le (((fastChartData A).point x).1 - (L₀, W₀))).trans_lt hnorm_dist
    have hre_diff : |(((fastChartData A).point x).1.2).re - W₀.re| < 1 / 2 :=
      (Complex.abs_re_le_norm (((fastChartData A).point x).1.2 - W₀)).trans_lt hW_diff
    linarith [(abs_lt.mp hre_diff).1]
  have hslot_ν : ∀ (ν : ℝ) (hν : 0 ≤ ν), ν ∈ fastChargeSet →
      ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 t‖ ≤
        κ.slot / 2 := fun ν hν hmem t =>
    (fastPointAt_zero_slot_norm_le_one_of_mem_fastChargeSet g hν hmem hW_re_x t).trans (hslot1 t)
  have hclocks_x : ((fastChartData A).point x).1 ∈ mixedFastClocks P.threshold P.offset 1 :=
    mixedFastClocks_of_strong_center P hLre hWre hK hang hdist
  have hinner_x : ((fastChartData A).point x).2 ∈ mixedFastInnerBox S :=
    hbox (complexOrdinaryPart x) hxb
  refine ⟨⟨⟨hxb, hclocks_x⟩, ⟨hbin, fun ν hν hmem _ => ?_⟩⟩, fun v hv => ?_⟩
  · have hu0 : ‖(0 : ℂ × ℂ)‖ < 1 / 2 := by simp
    obtain ⟨hc256, hsec, hdisc⟩ := fastPoleRatio_slotShift_bounds_of_center g hν
      hL32 hL_re_omega hc512 hc_re hc_im hdist hu0
    have hz0 : fastSlotShift g (fastOmega S : ℝ) ν 0
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 =
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1 :=
      fastSlotShift_zero g (fastOmega S : ℝ) ν _
    have hzero_pt : (fastSlotShift g (fastOmega S : ℝ) ν 0
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1,
        complexOrdinaryPart x) =
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x := by
      ext1
      · exact hz0
      · rfl
    rw [hzero_pt] at hc256 hsec hdisc
    rw [hz0] at hdisc
    exact fastBasePres_extractDomain_zero_of_ball g Φ κ [] ν hν p x hxb
      (fastPointAt_zero_mem_fastPresRoom g Φ κ hν hxb hbin (hslot_ν ν hν hmem) hsec hc256 hdisc)
  · have hv1_lt : ‖v.1‖ < 1 / 2 := ((norm_fst_le v).trans_lt hv).trans_le hρ_half
    have hv2_le : ‖v.2‖ ≤ min (mixedFastPassageAmplitude (mixedRoomData S))
        (min (S.stateRadius / 8) (S.parameterRadius / 4)) :=
      ((norm_snd_le v).trans hv.le).trans hρ_outer
    refine ⟨⟨mixedFastClocks_of_central_shift P (c₀ := ((fastChartData A).point x).1) hclocks_x
      (by simp) hv1_lt, mixedFastOuterBox_of_inner_shift hinner_x hv2_le⟩,
      fun ν hν hmem hνN => ?_⟩
    obtain ⟨hc256, hsec, hdisc⟩ := fastPoleRatio_slotShift_bounds_of_center g hν
      hL32 hL_re_omega hc512 hc_re hc_im hdist hv1_lt
    exact fastSlotShift_mem_fastJointWideRoom g Φ κ hν hνN.le hρ0 hρ_coeff hρ_slot hv hxb hbin
      (hslot_ν ν hν hmem) hsec hc256
      (fun z hz => hdisc z (hz.trans (by linarith [norm_nonneg (fastSlotAt g
        (fastSlotShift g (fastOmega S : ℝ) ν v.1
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x).1)
        .shift trivial)])))

private theorem fastExtraWeight_ge_clockRow {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    4 * (∑ l : Fin m, |g.clockRow 1 l|) / g.leadingCoeff 1 ≤ fastExtraWeight g := by
  let s_ch : FastSlotIndex g := ⟨.charge, trivial⟩
  have hA_pos : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hexp_eq : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l = g.clockRow 1 l := by
    intro l
    change fastChargeWeight 1 * g.clockRow 1 l = g.clockRow 1 l
    have hw : fastChargeWeight 1 = 1 := by simp [fastChargeWeight]
    rw [hw, one_mul]
  have hexp_lead : |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 (g.leadingNode 1)| =
      g.leadingCoeff 1 := by
    rw [hexp_eq (g.leadingNode 1)]
    exact abs_of_pos hA_pos
  have hsum_s : ∑ l : Fin m, |g.clockRow 1 l| / g.leadingCoeff 1 ≤
      ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    calc
      ∑ l : Fin m, |g.clockRow 1 l| / g.leadingCoeff 1
        = ∑ l : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 (g.leadingNode 1)| := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hexp_eq l, hexp_lead]
      _ ≤ ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l'| := by
          refine Finset.sum_le_sum fun l _ => ?_
          exact Finset.single_le_sum
            (f := fun l' : Fin m =>
              |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l| /
                |fastSlotExponent g (fastOmega S : ℝ) 1 s_ch.1 l'|)
            (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ (g.leadingNode 1))
      _ ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
          exact Finset.single_le_sum
            (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
                |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
            (fun s _ => Finset.sum_nonneg fun l _ =>
              Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ s_ch)
  unfold fastExtraWeight
  rw [← Finset.sum_div] at hsum_s
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsum_s (by norm_num)

private theorem fastSideWeight_later_scales_bound
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    {N ε : ℝ} (hε : 0 < ε) (hN : 0 < N)
    {W : PacketRequest m n k b}
    (hW : max 1 (N / ε) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight)
    (T : PacketTest F n b W) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (g.leadingNode 1)).fringe)
    (hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 1)).background z l =
      (fastExtension D).background (T.ordinary.value z) l) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 1 < l),
        |g.clockRow 1 l| * (flagScales (fastExtension D) (T.input z) l).re ≤
      (ε / (4 * N)) * g.leadingCoeff 1 *
        (flagScales (fastExtension D) (T.input z) (g.leadingNode 1)).re := by
  let i := g.leadingNode 1
  have hz_dom : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hz
  have hscale_eq : ∀ l : Fin m,
      flagScales (fastExtension D) (T.input z) l =
        (T.geometry.determination sign i).scale l z :=
    flagScales_input_eq_scale (fastExtension D) T hz_dom hbg
  have hscale_re_nn : ∀ l : Fin m, i ≤ l →
      0 ≤ (flagScales (fastExtension D) (T.input z) l).re := by
    intro l hl
    rw [hscale_eq l]
    have href_pos := T.geometry.reference_positive sign i l z.re hz_dom.1
    have hden_pos : 0 < (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    have hpos : 0 < T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      div_pos (Real.exp_pos _) hden_pos
    exact hpos.le.trans (T.geometry.retained_buffer sign i l z hl hz_dom)
  have hside_buf : T.geometry.sideWeight *
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re) ≤
      (flagScales (fastExtension D) (T.input z) i).re := by
    have hsb := T.geometry.side_buffer sign i z hz
    have hrem_nn : 0 ≤ T.path.scale i z.re /
        (T.geometry.constant * Real.rpow (T.path.referenceLog i z.re) (T.geometry.sidePower + 1)) := by
      have href := T.geometry.reference_positive sign i i z.re hz_dom.1
      exact div_nonneg (Real.exp_pos _).le
        (mul_nonneg T.geometry.constant_positive.le (Real.rpow_nonneg (by linarith) _))
    have hsum_eq : (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re) =
      ∑ l ∈ Finset.univ.filter (i < ·), ((T.geometry.determination sign i).scale l z).re :=
      Finset.sum_congr rfl fun l _ => by rw [hscale_eq l]
    rw [hsum_eq, hscale_eq i]
    linarith
  let C_sum : ℝ := ∑ l : Fin m, |g.clockRow 1 l|
  have hrow_le_sum : ∀ l : Fin m, |g.clockRow 1 l| ≤ C_sum := fun l =>
    Finset.single_le_sum (f := fun l' : Fin m => |g.clockRow 1 l'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hsum_later_le :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        |g.clockRow 1 l| * (flagScales (fastExtension D) (T.input z) l).re ≤
      C_sum * ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hil : i ≤ l := (Finset.mem_filter.mp hl).2.le
    exact mul_le_mul_of_nonneg_right (hrow_le_sum l) (hscale_re_nn l hil)
  have hA_pos : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hextra := fastExtraWeight_ge_clockRow g
  have hNε_le : (N / ε) * (4 * C_sum / g.leadingCoeff 1) ≤ T.geometry.sideWeight := by
    have h1 : N / ε ≤ max 1 (N / ε) := le_max_right _ _
    have h2 : 4 * C_sum / g.leadingCoeff 1 ≤ 2 + fastExtraWeight g := by dsimp [C_sum]; linarith
    have h3 : (N / ε) * (4 * C_sum / g.leadingCoeff 1) ≤
        max 1 (N / ε) * (2 + fastExtraWeight g) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    exact h3.trans (hW.trans T.side_weight_guard)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
      (flagScales (fastExtension D) (T.input z) l).re :=
    Finset.sum_nonneg fun l hl => hscale_re_nn l (Finset.mem_filter.mp hl).2.le
  have hmul_sw : (N / ε) * (4 * C_sum / g.leadingCoeff 1) *
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re) ≤
      (flagScales (fastExtension D) (T.input z) i).re :=
    (mul_le_mul_of_nonneg_right hNε_le hsum_nn).trans hside_buf
  have hpos_fac : 0 < (ε / (4 * N)) * g.leadingCoeff 1 := by positivity
  have hmul_fac := mul_le_mul_of_nonneg_left hmul_sw hpos_fac.le
  have hcancel : (ε / (4 * N)) * g.leadingCoeff 1 *
      ((N / ε) * (4 * C_sum / g.leadingCoeff 1) *
        (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
          (flagScales (fastExtension D) (T.input z) l).re)) =
      C_sum * ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        (flagScales (fastExtension D) (T.input z) l).re := by
    field_simp [hε.ne', hN.ne', hA_pos.ne']
  rw [hcancel] at hmul_fac
  exact hsum_later_le.trans hmul_fac

private theorem fastSideWeight_clock_re_lower
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    {N ε : ℝ} (hε : 0 < ε) (hN : 0 < N)
    {W : PacketRequest m n k b}
    (hW : max 1 (N / ε) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight)
    (T : PacketTest F n b W) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (g.leadingNode 1)).fringe)
    (hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 1)).background z l =
      (fastExtension D).background (T.ordinary.value z) l) :
    g.leadingCoeff 1 * (flagScales (fastExtension D) (T.input z) (g.leadingNode 1)).re *
        (1 - ε / (4 * N)) -
      ‖((fastChartData A).clock 1).value (complexOrdinaryPart (T.input z))‖ ≤
        (((fastChartData A).point (T.input z)).1.2).re := by
  let x₀ := T.input z
  let i := g.leadingNode 1
  let Z := flagScales (fastExtension D) x₀
  have hz_dom : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hz
  have hscale_eq : ∀ l : Fin m, Z l = (T.geometry.determination sign i).scale l z :=
    flagScales_input_eq_scale (fastExtension D) T hz_dom hbg
  have hscale_re_nn : ∀ l : Fin m, i ≤ l → 0 ≤ (Z l).re := by
    intro l hl
    rw [hscale_eq l]
    have href_pos := T.geometry.reference_positive sign i l z.re hz_dom.1
    have hden_pos : 0 < (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    have hpos : 0 < T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower :=
      div_pos (Real.exp_pos _) hden_pos
    exact hpos.le.trans (T.geometry.retained_buffer sign i l z hl hz_dom)
  have hterm_re : ∀ l : Fin m, ((g.clockRow 1 l : ℂ) * Z l).re = g.clockRow 1 l * (Z l).re := by
    intro l
    simp [Complex.mul_re]
  have hsum_re : (∑ l : Fin m, (g.clockRow 1 l : ℂ) * Z l).re =
      g.leadingCoeff 1 * (Z i).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), g.clockRow 1 l * (Z l).re := by
    rw [Complex.re_sum]
    simp_rw [hterm_re]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l : Fin m => i < l)]
    have hnot : ∑ l ∈ (Finset.univ.erase i).filter (fun l : Fin m => ¬ i < l),
        g.clockRow 1 l * (Z l).re = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      obtain ⟨hl_ne, hl_nlt⟩ := Finset.mem_filter.mp hl
      have hne : l ≠ i := (Finset.mem_erase.mp hl_ne).1
      have hlt : l < i := lt_of_le_of_ne (not_lt.mp hl_nlt) hne
      have h0 : g.clockRow 1 l = 0 := g.leading_before 1 l hlt
      rw [h0, zero_mul]
    rw [hnot, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext l
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      and_iff_right_iff_imp]
    exact fun hlt => ne_of_gt hlt
  have hlater_abs : -(∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
        |g.clockRow 1 l| * (Z l).re) ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), g.clockRow 1 l * (Z l).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have hil : i ≤ l := (Finset.mem_filter.mp hl).2.le
    have h1 : -|g.clockRow 1 l| ≤ g.clockRow 1 l := neg_abs_le _
    have h2 := mul_le_mul_of_nonneg_right h1 (hscale_re_nn l hil)
    linarith
  have hlater_bound := fastSideWeight_later_scales_bound g hε hN hW T hz hbg
  have hclk_eq : ((fastChartData A).point x₀).1.2 =
      (∑ l : Fin m, (g.clockRow 1 l : ℂ) * Z l) +
        ((fastChartData A).clock 1).value (complexOrdinaryPart x₀) :=
    fast_clock_decompose g (fastChartData A) 1 x₀
  have hrem_re : -‖((fastChartData A).clock 1).value (complexOrdinaryPart x₀)‖ ≤
      (((fastChartData A).clock 1).value (complexOrdinaryPart x₀)).re := by
    have := Complex.abs_re_le_norm (((fastChartData A).clock 1).value (complexOrdinaryPart x₀))
    linarith [(abs_le.mp this).1]
  have hre_eq : (((fastChartData A).point x₀).1.2).re =
      (∑ l : Fin m, (g.clockRow 1 l : ℂ) * Z l).re +
        (((fastChartData A).clock 1).value (complexOrdinaryPart x₀)).re := by
    rw [hclk_eq, Complex.add_re]
  rw [hre_eq, hsum_re]
  have hring : g.leadingCoeff 1 * (Z i).re * (1 - ε / (4 * N)) =
      g.leadingCoeff 1 * (Z i).re - (ε / (4 * N)) * g.leadingCoeff 1 * (Z i).re := by ring
  dsimp [Z, x₀, i] at *
  linarith

private theorem finsum_fastChargeSet_lt (N : ℝ) (f : (ν : ℝ) → 0 ≤ ν → ℂ) :
    (∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}),
      if hν : 0 ≤ ν then f ν hν else 0) =
      ∑ j ∈ Finset.range (Nat.ceil N), f (j : ℝ) (Nat.cast_nonneg j) := by
  classical
  let s : Finset ℝ := (Finset.range (Nat.ceil N)).image (fun j : ℕ => (j : ℝ))
  have hsupport : Function.support (fun ν : ℝ =>
      (∑ᶠ (_ : ν ∈ {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}),
        if hν : 0 ≤ ν then f ν hν else 0)) ⊆ s := by
    intro ν hν
    simp only [Function.mem_support] at hν
    have hmem : ν ∈ {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N} := by
      by_contra hn
      simp [hn] at hν
    rcases hmem.1 with ⟨j, rfl⟩
    have hj : j < Nat.ceil N := Nat.lt_ceil.mpr hmem.2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  dsimp [s]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjN : (j : ℝ) < N := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
    simp [fastChargeSet, hjN]
  · intro i hi j hj hij
    exact Nat.cast_injective hij

section FtCoreLibrary

open _root_.Hilbert16.AdditivePrimitives.PolydiscCauchy
open scoped BigOperators Topology

/-! ### Library part A -/

private theorem ftT_deriv_affine_comp {n : ℕ} {G : ComplexSpace n → ℂ}
    {x v : ComplexSpace n} {z : ℂ} (hG : DifferentiableAt ℂ G (x + z • v)) :
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = fderiv ℂ G (x + z • v) v := by
  let L : ℂ → ComplexSpace n := fun ζ => x + ζ • v
  have hL : HasDerivAt L v z := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id z).smul_const v).add_const x
  have hG' : HasFDerivAt G (fderiv ℂ G (x + z • v)) (L z) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := z) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = deriv (G ∘ L) z := rfl
    _ = fderiv ℂ G (x + z • v) v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem ftT_replicate_line_deriv {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {r : ℝ}
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r, x + z • Pi.single i (1 : ℂ) ∈ U) :
    ∀ k z, z ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i (1 : ℂ))) z =
        complexProfileJet (List.replicate k i) f (x + z • Pi.single i (1 : ℂ)) := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp [complexProfileJet]
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i 1))) =ᶠ[𝓝 z]
          (fun ζ : ℂ => complexProfileJet (List.replicate k i) f (x + ζ • Pi.single i 1)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        exact ih ζ hζ
      rw [heq.deriv_eq]
      have hy : x + z • Pi.single i (1 : ℂ) ∈ U := hline z hz
      have hG : DifferentiableAt ℂ (complexProfileJet (List.replicate k i) f)
          (x + z • Pi.single i 1) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf (List.replicate k i) _ hy).differentiableAt
      simpa only [List.replicate_succ, Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv] using
        (ftT_deriv_affine_comp (G := complexProfileJet (List.replicate k i) f)
          (x := x) (v := Pi.single i 1) (z := z) hG)

private theorem ftT_snoc_add_last {n : ℕ} (X : ComplexSpace n) (z : ℂ) :
    (Fin.snoc X z : ComplexSpace (n + 1)) = Fin.snoc X (0 : ℂ) + z • Pi.single (Fin.last n) (1 : ℂ) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private theorem ftT_norm_snoc_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {X : ComplexSpace n} {z : ℂ}
    (hX : ‖X‖ ≤ r) (hz : ‖z‖ ≤ r) : ‖(Fin.snoc X z : ComplexSpace (n + 1))‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [Fin.snoc_last] using hz
  · rw [Fin.snoc_castSucc]
    exact (norm_le_pi_norm X i).trans hX

private theorem ftT_norm_snoc_lt {n : ℕ} {r : ℝ} (hr : 0 < r) {X : ComplexSpace n} {z : ℂ}
    (hX : ‖X‖ < r) (hz : ‖z‖ < r) : ‖(Fin.snoc X z : ComplexSpace (n + 1))‖ < r := by
  rw [pi_norm_lt_iff hr]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [Fin.snoc_last] using hz
  · rw [Fin.snoc_castSucc]
    exact lt_of_le_of_lt (norm_le_pi_norm X i) hX

private def ftT_snocCLM (n : ℕ) : ComplexSpace n →L[ℂ] ComplexSpace (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (fun i => ContinuousLinearMap.proj i))

private theorem ftT_snocCLM_apply (n : ℕ) (X : ComplexSpace n) :
    ftT_snocCLM n X = Fin.snoc X 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [ftT_snocCLM]
  · simp [ftT_snocCLM, Fin.castSucc_inj]

private theorem ftT_snocCLM_single (n : ℕ) (i : Fin n) :
    ftT_snocCLM n (Pi.single i (1 : ℂ)) = Pi.single (Fin.castSucc i) 1 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [ftT_snocCLM]
  · by_cases h : k = i
    · subst k
      simp [ftT_snocCLM]
    · have h' : k.castSucc ≠ i.castSucc := fun hki => h (Fin.castSucc_inj.mp hki)
      simp [ftT_snocCLM, h, h']

private theorem ftT_fderiv_snoc {n : ℕ} {G : ComplexSpace (n + 1) → ℂ}
    {X : ComplexSpace n} (hG : DifferentiableAt ℂ G (Fin.snoc X 0)) (i : Fin n) :
    fderiv ℂ (fun Y : ComplexSpace n => G (Fin.snoc Y 0)) X (Pi.single i 1) =
      fderiv ℂ G (Fin.snoc X 0) (Pi.single (Fin.castSucc i) 1) := by
  let S := ftT_snocCLM n
  have hmap : HasFDerivAt S S X := S.hasFDerivAt
  have hG' : DifferentiableAt ℂ G (S X) := by
    change DifferentiableAt ℂ G (ftT_snocCLM n X)
    rw [ftT_snocCLM_apply]
    exact hG
  have hcomp := hG'.hasFDerivAt.comp X hmap
  rw [show (fun Y : ComplexSpace n => G (Fin.snoc Y 0)) = G ∘ S by
      funext Y
      change G (Fin.snoc Y 0) = G (ftT_snocCLM n Y)
      rw [← ftT_snocCLM_apply],
    hcomp.fderiv, ContinuousLinearMap.comp_apply, ftT_snocCLM_single, ftT_snocCLM_apply]

private theorem ftT_slice_jet {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (m : ℕ) (w : List (Fin n)) :
    ∀ X : ComplexSpace n, Fin.snoc X (0 : ℂ) ∈ U →
      complexProfileJet w
        (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X =
      complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f
        (Fin.snoc X (0 : ℂ)) := by
  induction w with
  | nil =>
      intro X hX
      rfl
  | cons i w ih =>
      intro X hX
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      have hnear : {Y : ComplexSpace n | Fin.snoc Y (0 : ℂ) ∈ U} ∈ 𝓝 X := by
        let S := ftT_snocCLM n
        have hX' : S X ∈ U := by
          simpa [S, ftT_snocCLM_apply] using hX
        have hpre := S.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hX')
        have hpre' : {Y : ComplexSpace n | S Y ∈ U} ∈ 𝓝 X := hpre
        simpa [S, ftT_snocCLM_apply] using hpre'
      have hfun : complexProfileJet w
          (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) =ᶠ[𝓝 X]
          (fun Y => complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [Hilbert16.AdditivePrimitives.coordDeriv, hfun.fderiv_eq]
      have hG : DifferentiableAt ℂ
          (complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f) (Fin.snoc X (0 : ℂ)) := by
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
          (List.map Fin.castSucc w ++ List.replicate m (Fin.last n))
          (Fin.snoc X (0 : ℂ)) hX).differentiableAt
      rw [ftT_fderiv_snoc hG i]
      rfl

private theorem ftT_sliceJet_analytic {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (m : ℕ) {X : ComplexSpace n}
    (hX : Fin.snoc X (0 : ℂ) ∈ U) :
    AnalyticAt ℂ (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X := by
  have hJet := Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
    (List.replicate m (Fin.last n)) (Fin.snoc X (0 : ℂ)) hX
  let S := ftT_snocCLM n
  have hJet' : AnalyticAt ℂ (complexProfileJet (List.replicate m (Fin.last n)) f) (S X) := by
    simpa only [S, ftT_snocCLM_apply] using hJet
  have hMap : AnalyticAt ℂ (fun Y : ComplexSpace n => S Y) X := S.analyticAt X
  have hcomp := AnalyticAt.comp
    (g := complexProfileJet (List.replicate m (Fin.last n)) f)
    (f := fun Y : ComplexSpace n => S Y) (x := X) hJet' hMap
  have hEq : (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (S Y)) =ᶠ[𝓝 X]
      (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
    filter_upwards with Y
    rw [ftT_snocCLM_apply]
  exact hcomp.congr hEq

/-- Cauchy bound for a Taylor coefficient on a polydisc of radius `r` about the origin. -/
private theorem ftT_coeff_norm_le {n : ℕ} {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) {r M : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : ComplexSpace n) r ⊆ U)
    (hM : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) r, ‖f X‖ ≤ M) (α : Fin n → ℕ) :
    ‖multiTaylorCoefficient f α‖ ≤ M * (r⁻¹) ^ additiveFastDegree α := by
  have hmem : ∀ y : ComplexSpace n, (∀ i, ‖y i - (0 : ComplexSpace n) i‖ ≤ r) →
      y ∈ Metric.closedBall (0 : ComplexSpace n) r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    simpa using hy i
  have h := norm_complexProfileJet_div_factorial_le hf (c := 0) (r := fun _ => r) (fun _ => hr)
    (fun y hy => hball (hmem y hy)) (M := M) (fun y hy => hM y (hmem y hy)) α
  unfold multiTaylorCoefficient
  calc _ ≤ M * ∏ i : Fin n, r⁻¹ ^ α i := h
    _ = M * (r⁻¹) ^ additiveFastDegree α := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl

/-- The word of a `Fin.snoc` index. -/
private theorem ftT_word_snoc {n : ℕ} (β : Fin n → ℕ) (m : ℕ) :
    (List.finRange (n + 1)).flatMap (fun i => List.replicate ((Fin.snoc β m : Fin (n + 1) → ℕ) i) i) =
      List.map Fin.castSucc ((List.finRange n).flatMap (fun i => List.replicate (β i) i)) ++
        List.replicate m (Fin.last n) := by
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  congr 1
  · congr 1
    funext i
    rw [Fin.snoc_castSucc, List.map_replicate]
  · simp [Fin.snoc_last]

private theorem ftT_fastMonomial_snoc {n : ℕ} (X : ComplexSpace n) (z : ℂ) (β : Fin n → ℕ) (m : ℕ) :
    fastMonomial (Fin.snoc X z : ComplexSpace (n + 1)) (Fin.snoc β m) = fastMonomial X β * z ^ m := by
  unfold fastMonomial
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Summability of the geometric weights `∏ q_i ^ α_i`. -/
private theorem ftT_summable_geom_prod : ∀ {n : ℕ} (q : Fin n → ℝ), (∀ i, 0 ≤ q i) → (∀ i, q i < 1) →
    Summable (fun α : Fin n → ℕ => ∏ i, q i ^ α i)
  | 0, q, _, _ => Summable.of_finite
  | n + 1, q, h0, h1 => by
      have ih := ftT_summable_geom_prod (fun i : Fin n => q (Fin.castSucc i)) (fun i => h0 _) (fun i => h1 _)
      have hlast : Summable (fun m : ℕ => q (Fin.last n) ^ m) :=
        summable_geometric_of_lt_one (h0 _) (h1 _)
      have hprod : Summable (fun p : (Fin n → ℕ) × ℕ =>
          (∏ i : Fin n, q (Fin.castSucc i) ^ p.1 i) * q (Fin.last n) ^ p.2) := by
        exact Summable.mul_of_nonneg (f := fun β : Fin n → ℕ => ∏ i : Fin n, q (Fin.castSucc i) ^ β i)
          (g := fun m : ℕ => q (Fin.last n) ^ m) ih hlast
          (fun β => Finset.prod_nonneg fun i _ => pow_nonneg (h0 _) _) (fun m => pow_nonneg (h0 _) _)
      let e : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) :=
        (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ))
      have he : ∀ p, e p = Fin.snoc p.1 p.2 := fun p => by
        funext i
        rfl
      rw [← e.summable_iff]
      refine hprod.congr fun p => ?_
      simp only [Function.comp_apply, he, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem ftT_cauchyCoefficient_norm_le {g : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ M) (m : ℕ) :
    ‖cauchyPowerSeries g 0 R m (fun _ => 1)‖ ≤ M * (R⁻¹) ^ m := by
  have hR0 : 0 ≤ R := le_of_lt hR
  have hcont : Continuous (fun θ : ℝ => ‖g (circleMap 0 R θ)‖) := by
    apply hg.continuousOn.norm.comp_continuous (continuous_circleMap 0 R)
    intro θ
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR0 θ)
  have hleint : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 R θ)‖) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), M := by
    apply intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
      Real.two_pi_pos.le (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
    intro θ _
    apply hM
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR0 θ)
  have hconst : (∫ θ in (0 : ℝ)..(2 * Real.pi), M) = (2 * Real.pi) * M := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst] at hleint
  have hnorm := norm_cauchyPowerSeries_le g 0 R m
  have hcoeff : ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤ ‖cauchyPowerSeries g 0 R m‖ := by
    calc
      ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
          ‖cauchyPowerSeries g 0 R m‖ * ∏ _ : Fin m, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries g 0 R m‖ := by simp
  calc
    ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤ ‖cauchyPowerSeries g 0 R m‖ := hcoeff
    _ ≤ ((2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 R θ)‖)) * |R|⁻¹ ^ m := hnorm
    _ ≤ ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * M)) * |R|⁻¹ ^ m := by gcongr
    _ = M * (R⁻¹) ^ m := by
      rw [abs_of_pos hR]
      field_simp

private theorem ftT_line_coefficient {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {R : ℝ}
    (hR : 0 < R) (hline : ∀ z ∈ Metric.closedBall (0 : ℂ) R, x + z • Pi.single i (1 : ℂ) ∈ U) (m : ℕ) :
    cauchyPowerSeries (fun z : ℂ => f (x + z • Pi.single i 1)) 0 R m (fun _ => 1) =
      complexProfileJet (List.replicate m i) f x / (m.factorial : ℂ) := by
  let g : ℂ → ℂ := fun z => f (x + z • Pi.single i (1 : ℂ))
  have hL : Differentiable ℂ (fun z : ℂ => x + z • Pi.single i (1 : ℂ)) := by
    simpa [add_comm] using (differentiable_id.smul_const (Pi.single i (1 : ℂ))).add_const x
  have hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) R) :=
    hf.differentiableOn.comp hL.differentiableOn (fun z hz => hline z hz)
  let ρ : NNReal := ⟨R, le_of_lt hR⟩
  have hρ : 0 < ρ := by exact_mod_cast hR
  have hp := hg.hasFPowerSeriesOnBall hρ
  have hlineBall : ∀ z ∈ Metric.ball (0 : ℂ) R, x + z • Pi.single i (1 : ℂ) ∈ U :=
    fun z hz => hline z (Metric.ball_subset_closedBall hz)
  have hjet := ftT_replicate_line_deriv hf i x hlineBall m 0 (Metric.mem_ball_self hR)
  have hfac := hp.factorial_smul (1 : ℂ) m
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv, hjet] at hfac
  have hρ_coe : (ρ : ℝ) = R := rfl
  rw [hρ_coe] at hfac
  rw [eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  simpa [mul_comm, g, ρ] using hfac

/-- Cauchy's estimate in the last coordinate at points of the closed polydisc. -/
private theorem ftT_line_coeff_bound {n : ℕ} {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) {r M : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : ComplexSpace (n + 1)) r ⊆ U)
    (hM : ∀ X ∈ Metric.closedBall (0 : ComplexSpace (n + 1)) r, ‖f X‖ ≤ M) (m : ℕ)
    {V : ComplexSpace n} (hV : ‖V‖ ≤ r) :
    ‖complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V (0 : ℂ)) / (m.factorial : ℂ)‖ ≤
      M * (r⁻¹) ^ m := by
  let x0 : ComplexSpace (n + 1) := Fin.snoc V (0 : ℂ)
  let e : ComplexSpace (n + 1) := Pi.single (Fin.last n) 1
  have hlineClosed : ∀ w ∈ Metric.closedBall (0 : ℂ) r, x0 + w • e ∈ Metric.closedBall 0 r := by
    intro w hw
    have heq : x0 + w • e = Fin.snoc V w := by
      dsimp [x0, e]
      rw [← ftT_snoc_add_last]
    rw [heq, Metric.mem_closedBall, dist_zero_right]
    exact ftT_norm_snoc_le hr.le hV (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  have hline : ∀ w ∈ Metric.closedBall (0 : ℂ) r, x0 + w • e ∈ U := fun w hw => hball (hlineClosed w hw)
  have hL : Differentiable ℂ (fun w : ℂ => x0 + w • e) := by
    simpa [add_comm] using (differentiable_id.smul_const e).add_const x0
  have hg : DifferentiableOn ℂ (fun w : ℂ => f (x0 + w • e)) (Metric.closedBall 0 r) :=
    hf.differentiableOn.comp hL.differentiableOn hline
  have hM' : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖f (x0 + w • e)‖ ≤ M :=
    fun w hw => hM _ (hlineClosed w hw)
  have hnorm := ftT_cauchyCoefficient_norm_le hr hg hM' m
  have hcoef := ftT_line_coefficient hf (Fin.last n) x0 hr hline m
  rw [hcoef] at hnorm
  exact hnorm

/-- Taylor expansion of an analytic function on the full open polydisc of radius `r` (sup norm) about the
origin, given analyticity near the closed polydisc. -/
private theorem ftT_polydisc_taylor : ∀ {n : ℕ} {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (_hU : IsOpen U) (_hf : AnalyticOnNhd ℂ f U) {r M : ℝ} (_hr : 0 < r)
    (_hball : Metric.closedBall (0 : ComplexSpace n) r ⊆ U)
    (_hM : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) r, ‖f X‖ ≤ M)
    (X : ComplexSpace n), ‖X‖ < r →
      HasSum (fun α => multiTaylorCoefficient f α * fastMonomial X α) (f X)
  | 0, f, U, _, _, r, M, _, _, _, X, _ => by
      have hX : X = 0 := Subsingleton.elim _ _
      subst hX
      have hterm : ∀ α : Fin 0 → ℕ, multiTaylorCoefficient f α * fastMonomial 0 α =
          if α = (fun _ => 0) then f 0 else 0 := by
        intro α
        have hα : α = (fun _ => 0) := Subsingleton.elim _ _
        subst hα
        simp [multiTaylorCoefficient, fastMonomial, complexProfileJet]
      rw [show (fun α => multiTaylorCoefficient f α * fastMonomial (0 : ComplexSpace 0) α) =
        fun α => if α = (fun _ => 0) then f 0 else 0 from funext hterm]
      exact hasSum_ite_eq _ _
  | n + 1, f, U, hU, hf, r, M, hr, hball, hM, X, hX => by
      classical
      set X' : ComplexSpace n := Fin.init X with hX'def
      set w : ℂ := X (Fin.last n) with hwdef
      have hXsnoc : X = Fin.snoc X' w := (Fin.snoc_init_self X).symm
      have hX'lt : ‖X'‖ < r := lt_of_le_of_lt (by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2
        intro i
        exact norm_le_pi_norm X (Fin.castSucc i)) hX
      have hwlt : ‖w‖ < r := lt_of_le_of_lt (norm_le_pi_norm X (Fin.last n)) hX
      -- slices
      let h : ℕ → ComplexSpace n → ℂ := fun m Y =>
        complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ)) / (m.factorial : ℂ)
      let U' : Set (ComplexSpace n) := {Y | Fin.snoc Y (0 : ℂ) ∈ U}
      have hU' : IsOpen U' := by
        have : U' = (ftT_snocCLM n) ⁻¹' U := by
          ext Y
          simp [U', ftT_snocCLM_apply]
        rw [this]
        exact hU.preimage (ftT_snocCLM n).continuous
      have hball' : Metric.closedBall (0 : ComplexSpace n) r ⊆ U' := by
        intro Y hY
        apply hball
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ftT_norm_snoc_le hr.le (by simpa [Metric.mem_closedBall, dist_zero_right] using hY)
          (by simpa using hr.le)
      have hh : ∀ m, AnalyticOnNhd ℂ (h m) U' := by
        intro m Y hY
        exact (ftT_sliceJet_analytic hf m hY).div_const
      have hhM : ∀ m, ∀ Y ∈ Metric.closedBall (0 : ComplexSpace n) r, ‖h m Y‖ ≤ M * (r⁻¹) ^ m := by
        intro m Y hY
        exact ftT_line_coeff_bound hf hr hball hM m
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hY)
      -- coefficients of the slices
      have hcoef : ∀ m (β : Fin n → ℕ),
          multiTaylorCoefficient (h m) β = multiTaylorCoefficient f (Fin.snoc β m) := by
        intro m β
        have h0 : (0 : ComplexSpace n) ∈ U' := hball' (Metric.mem_closedBall_self hr.le)
        have hjet := ftT_slice_jet hf hU m ((List.finRange n).flatMap (fun i => List.replicate (β i) i)) 0 h0
        unfold multiTaylorCoefficient
        have hconst : complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (β i) i) (h m) 0 =
            (m.factorial : ℂ)⁻¹ * complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (β i) i)
              (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) 0 := by
          have := Hilbert16.AdditivePrimitives.complexProfileJet_const_mul hU'
            (fun Y hY => ftT_sliceJet_analytic hf m hY) ((m.factorial : ℂ)⁻¹)
            ((List.finRange n).flatMap fun i => List.replicate (β i) i) 0 h0
          rw [← this]
          congr 1
          funext Y
          simp [h, div_eq_inv_mul]
        rw [hconst, hjet, ftT_word_snoc]
        have hsnoc0 : (Fin.snoc (0 : ComplexSpace n) (0 : ℂ) : ComplexSpace (n + 1)) = 0 := by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        rw [hsnoc0, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        field_simp
      -- one-variable expansion in the last coordinate
      have hline : HasSum (fun m : ℕ => h m X' * w ^ m) (f X) := by
        let x0 : ComplexSpace (n + 1) := Fin.snoc X' (0 : ℂ)
        let e : ComplexSpace (n + 1) := Pi.single (Fin.last n) 1
        let g : ℂ → ℂ := fun ζ => f (x0 + ζ • e)
        have hlinemem : ∀ ζ ∈ Metric.ball (0 : ℂ) r, x0 + ζ • e ∈ U := by
          intro ζ hζ
          have heq : x0 + ζ • e = Fin.snoc X' ζ := by
            dsimp [x0, e]
            rw [← ftT_snoc_add_last]
          rw [heq]
          apply hball
          rw [Metric.mem_closedBall, dist_zero_right]
          have hζ' : ‖ζ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hζ
          exact ftT_norm_snoc_le hr.le hX'lt.le hζ'.le
        have hL : Differentiable ℂ (fun ζ : ℂ => x0 + ζ • e) := by
          simpa [add_comm] using (differentiable_id.smul_const e).add_const x0
        set r' : ℝ := (‖w‖ + r) / 2 with hr'def
        have hr'pos : 0 < r' := by positivity
        have hwr' : ‖w‖ < r' := by rw [hr'def]; linarith
        have hr'r : r' < r := by rw [hr'def]; linarith
        have hlinemem' : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r', x0 + ζ • e ∈ U := fun ζ hζ =>
          hlinemem ζ (Metric.closedBall_subset_ball hr'r hζ)
        have hg : DifferentiableOn ℂ g (Metric.closedBall 0 r') :=
          hf.differentiableOn.comp hL.differentiableOn hlinemem'
        let ρ : NNReal := ⟨r', hr'pos.le⟩
        have hρ : 0 < ρ := by exact_mod_cast hr'pos
        have hp := hg.hasFPowerSeriesOnBall hρ
        have hw : w ∈ Metric.eball (0 : ℂ) (ρ : ENNReal) := by
          rw [Metric.mem_eball, edist_zero_right]
          have : (‖w‖₊ : ENNReal) < (ρ : ENNReal) := by
            exact_mod_cast (show ‖w‖₊ < ρ from hwr')
          simpa using this
        have hT := hp.hasSum hw
        have hgw : g (0 + w) = f X := by
          dsimp [g, x0, e]
          rw [zero_add, ← ftT_snoc_add_last, ← hXsnoc]
        rw [hgw] at hT
        convert hT using 1
        funext m
        symm
        have hcf := ftT_line_coefficient hf (Fin.last n) x0 hr'pos hlinemem' m
        have hev := (cauchyPowerSeries g 0 (ρ : ℝ) m).map_smul_univ (fun _ => w) (fun _ => (1 : ℂ))
        simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hev
        show cauchyPowerSeries g 0 (ρ : ℝ) m (fun _ => w) = h m X' * w ^ m
        rw [hev]
        change w ^ m * cauchyPowerSeries (fun z : ℂ => f (x0 + z • Pi.single (Fin.last n) 1)) 0 r' m
          (fun _ => 1) = _
        rw [hcf]
        simp only [h, x0]
        ring
      -- the inner expansions
      have hinner : ∀ m : ℕ, HasSum (fun β : Fin n → ℕ =>
          multiTaylorCoefficient f (Fin.snoc β m) * fastMonomial X (Fin.snoc β m)) (h m X' * w ^ m) := by
        intro m
        have hIH := ftT_polydisc_taylor hU' (hh m) hr hball' (hhM m) X' hX'lt
        have := hIH.mul_right (w ^ m)
        convert this using 1
        funext β
        rw [hcoef, hXsnoc, ftT_fastMonomial_snoc]
        ring
      -- absolute summability of the whole family
      have hsum : Summable (fun α : Fin (n + 1) → ℕ => multiTaylorCoefficient f α * fastMonomial X α) := by
        have hgeom := ftT_summable_geom_prod (fun i => ‖X i‖ / r) (fun i => by positivity)
          (fun i => (div_lt_one hr).2 (lt_of_le_of_lt (norm_le_pi_norm X i) hX))
        refine Summable.of_norm_bounded (g := fun α => M * ∏ i, (‖X i‖ / r) ^ α i)
          (hgeom.mul_left M) ?_
        intro α
        rw [norm_mul]
        have hc := ftT_coeff_norm_le hf hr hball hM α
        have hmono : ‖fastMonomial X α‖ = ∏ i, ‖X i‖ ^ α i := by
          unfold fastMonomial
          rw [norm_prod]
          simp [norm_pow]
        rw [hmono]
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hr.le))
        calc ‖multiTaylorCoefficient f α‖ * ∏ i, ‖X i‖ ^ α i
            ≤ (M * (r⁻¹) ^ additiveFastDegree α) * ∏ i, ‖X i‖ ^ α i :=
              mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun i _ => by positivity)
          _ = M * ∏ i, (‖X i‖ / r) ^ α i := by
              unfold additiveFastDegree
              rw [← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [div_eq_mul_inv, mul_pow, mul_comm]
      -- regroup by the last exponent
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)
      have he : ∀ p, e p = Fin.snoc p.2 p.1 := fun p => rfl
      have hall : HasSum (fun α : Fin (n + 1) → ℕ => multiTaylorCoefficient f α * fastMonomial X α)
          (∑' α, multiTaylorCoefficient f α * fastMonomial X α) := hsum.hasSum
      have hall' := (e.hasSum_iff).2 hall
      have hfib := hall'.prod_fiberwise (fun m => by
        simpa only [Function.comp_apply, he] using hinner m)
      have heqsum := hfib.unique hline
      rw [heqsum] at hall
      exact hall

/-! ### Library part B -/

/-- Weierstrass test for holomorphic functions of several variables: a sum of analytic functions with a summable
uniform bound is analytic. -/
private theorem ftT_analytic_tsum {m : ℕ} {ι : Type*} {U : Set (ComplexSpace m)} (hU : IsOpen U)
    {f : ι → ComplexSpace m → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {B : ι → ℝ}
    (hB : Summable B) (hfB : ∀ i, ∀ y ∈ U, ‖f i y‖ ≤ B i) :
    AnalyticOnNhd ℂ (fun y => ∑' i, f i y) U := by
  classical
  let g : ComplexSpace m → ℂ := fun y => ∑' i, f i y
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hclosed : Metric.closedBall x R ⊆ U := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    have hRr : R < r := by dsimp [R]; linarith
    have hy' : ‖y - x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    exact lt_of_le_of_lt hy' hRr
  have hmemc : ∀ y ∈ Metric.closedBall (0 : ComplexSpace m) R, x + y ∈ U := by
    intro y hy
    apply hclosed
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  let fterm : ι → ComplexSpace m → ℂ := fun i y => f i (x + y)
  have hfterm : ∀ i, DifferentiableOn ℂ (fterm i) (Metric.closedBall 0 R) := by
    intro i y hy
    have htrans : Differentiable ℂ (fun y : ComplexSpace m => x + y) := by fun_prop
    exact ((hf i (x + y) (hmemc y hy)).differentiableAt.comp y
      htrans.differentiableAt).differentiableWithinAt
  have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hfB i x hx)
  let Bt : ι → C((Fin m → RadiusCircle R), ℂ) := fun i =>
    torusBoundary hR.le (fterm i) (hfterm i).continuousOn
  have hBbound : ∀ i, ‖Bt i‖ ≤ B i := by
    intro i
    apply (ContinuousMap.norm_le _ (hB0 i)).2
    intro ζ
    change ‖fterm i (torusVal m R ζ)‖ ≤ _
    exact hfB i _ (hmemc _ (torusVal_mem_closedBall hR.le ζ))
  have hBsum : Summable Bt := hB.of_norm_bounded hBbound
  let Bsum : C((Fin m → RadiusCircle R), ℂ) := ∑' i, Bt i
  have hpoint : ∀ y, y ∈ Metric.ball 0 R → cauchyTransform hR.le Bsum y = g (x + y) := by
    intro y hy
    let K : C((Fin m → RadiusCircle R), ℂ) := ∏ i, torusResolvent i y
    let L : C((Fin m → RadiusCircle R), ℂ) →L[ℂ] ℂ :=
      (iteratedCauchyFunctional R hR.le m).comp
        (ContinuousLinearMap.mulLeftRight ℂ _ (1 : C((Fin m → RadiusCircle R), ℂ)) K)
    have hL (F : C((Fin m → RadiusCircle R), ℂ)) : L F = cauchyTransform hR.le F y := by
      simp [L, K, cauchyTransform, ContinuousLinearMap.mulLeftRight_apply, mul_comm]
    have hmap := L.map_tsum hBsum
    have htermEq (i : ι) : L (Bt i) = fterm i y := by
      rw [hL]
      exact cauchyTransform_eq hR (hfterm i) hy
    calc
      cauchyTransform hR.le Bsum y = L Bsum := (hL Bsum).symm
      _ = ∑' i, L (Bt i) := hmap
      _ = ∑' i, fterm i y := tsum_congr htermEq
      _ = g (x + y) := rfl
  have hlocal : (fun y : ComplexSpace m => g (x + y)) =ᶠ[𝓝 0]
      (fun y => cauchyTransform hR.le Bsum y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hpoint y hy).symm
  have hlocalAnalytic : AnalyticAt ℂ (fun y : ComplexSpace m => g (x + y)) 0 :=
    (analyticAt_cauchyTransform hR Bsum (Metric.mem_ball_self hR)).congr hlocal.symm
  have hlocalAnalytic' : AnalyticAt ℂ (fun y : ComplexSpace m => g (x + y)) (x - x) := by
    simpa only [sub_self] using hlocalAnalytic
  have hcomp := hlocalAnalytic'.comp (f := fun y => y - x) (analyticAt_id.sub analyticAt_const)
  simpa [Function.comp_def, add_sub_cancel] using hcomp

private theorem ftT_norm_fastMonomial_le {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Z : ComplexSpace m) (hZ : ‖Z‖ ≤ ρ) (α : Fin m → ℕ) :
    ‖fastMonomial Z α‖ ≤ ρ ^ additiveFastDegree α := by
  unfold fastMonomial additiveFastDegree
  rw [norm_prod]
  simp_rw [norm_pow]
  calc
    (∏ i : Fin m, ‖Z i‖ ^ α i) ≤ ∏ i : Fin m, ρ ^ α i := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm Z i |>.trans hZ) _
    _ = ρ ^ ∑ i : Fin m, α i := by rw [Finset.prod_pow_eq_pow_sum]

private theorem ftT_monomial_analytic {m : ℕ} (α : Fin m → ℕ) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace m => fastMonomial Z α) Set.univ := by
  intro Z _
  unfold fastMonomial
  have : ∀ i : Fin m, AnalyticAt ℂ (fun Z : ComplexSpace m => Z i ^ α i) Z := fun i =>
    ((ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ).analyticAt Z).pow _
  simpa [Finset.prod_fn] using Finset.univ.analyticAt_prod (fun i _ => this i)

/-- A power series with a summable majorant on the polyradius `ρ` is analytic on the open polydisc. -/
private theorem ftT_series_analytic {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : (Fin m → ℕ) → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace m => ∑' α, a α * fastMonomial Z α) (Metric.ball 0 ρ) := by
  refine ftT_analytic_tsum Metric.isOpen_ball (fun α Z _ => ?_) ha ?_
  · exact analyticAt_const.mul (ftT_monomial_analytic α Z (Set.mem_univ _))
  · intro α Z hZ
    rw [norm_mul]
    have hZ' : ‖Z‖ ≤ ρ := by
      have := Metric.mem_ball.mp hZ
      rw [dist_zero_right] at this
      exact this.le
    exact mul_le_mul_of_nonneg_left (ftT_norm_fastMonomial_le hρ.le Z hZ' α) (norm_nonneg _)

private theorem ftT_series_summable {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a : (Fin m → ℕ) → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) {Z : ComplexSpace m} (hZ : ‖Z‖ ≤ ρ) :
    Summable (fun α => a α * fastMonomial Z α) := by
  refine Summable.of_norm_bounded ha fun α => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ftT_norm_fastMonomial_le hρ Z hZ α) (norm_nonneg _)

/-- The Taylor coefficients of a power series with a summable majorant are its coefficients. -/
private theorem ftT_series_coeff {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : (Fin m → ℕ) → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) :
    multiTaylorCoefficient (fun Z : ComplexSpace m => ∑' α, a α * fastMonomial Z α) = a := by
  refine multiTaylorCoefficient_eq_of_hasSum hρ (ftT_series_analytic hρ a ha) fun X hX => ?_
  exact (ftT_series_summable hρ.le a ha hX.le).hasSum

/-- One-variable Taylor expansion on an open disc about the origin. -/
private theorem ftT_taylor1 {b : ℂ → ℂ} {R : ℝ} (hb : DifferentiableOn ℂ b (Metric.ball 0 R)) {v : ℂ}
    (hv : ‖v‖ < R) :
    HasSum (fun j : ℕ => iteratedDeriv j b 0 / (j.factorial : ℂ) * v ^ j) (b v) := by
  set r' : ℝ := (‖v‖ + R) / 2 with hr'def
  have hr'pos : 0 < r' := by
    have : 0 ≤ ‖v‖ := norm_nonneg v
    rw [hr'def]; linarith
  have hvr' : ‖v‖ < r' := by rw [hr'def]; linarith
  have hr'R : r' < R := by rw [hr'def]; linarith
  have hb' : DifferentiableOn ℂ b (Metric.closedBall 0 r') :=
    hb.mono (Metric.closedBall_subset_ball hr'R)
  let ρ : NNReal := ⟨r', hr'pos.le⟩
  have hρ : 0 < ρ := by exact_mod_cast hr'pos
  have hp := hb'.hasFPowerSeriesOnBall hρ
  have hv' : v ∈ Metric.eball (0 : ℂ) (ρ : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right]
    have : (‖v‖₊ : ENNReal) < (ρ : ENNReal) := by exact_mod_cast (show ‖v‖₊ < ρ from hvr')
    simpa using this
  have hT := hp.hasSum_iteratedFDeriv hv'
  rw [zero_add] at hT
  convert hT using 1
  funext j
  have hev := (iteratedFDeriv ℂ j b 0).map_smul_univ (fun _ => v) (fun _ => (1 : ℂ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hev
  rw [hev, ← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]
  ring

/-- Cauchy's estimate for one-variable Taylor coefficients. -/
private theorem ftT_cauchy1 {b : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hb : DifferentiableOn ℂ b (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖b z‖ ≤ M) (j : ℕ) :
    ‖iteratedDeriv j b 0 / (j.factorial : ℂ)‖ ≤ M * (R⁻¹) ^ j := by
  let ρ : NNReal := ⟨R, hR.le⟩
  have hρ : 0 < ρ := by exact_mod_cast hR
  have hp := hb.hasFPowerSeriesOnBall hρ
  have hfac := hp.factorial_smul (1 : ℂ) j
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hρ_coe : (ρ : ℝ) = R := rfl
  rw [hρ_coe] at hfac
  have heq : iteratedDeriv j b 0 / (j.factorial : ℂ) = cauchyPowerSeries b 0 R j (fun _ => 1) := by
    rw [← hfac]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [heq]
  exact ftT_cauchyCoefficient_norm_le hR hb hM j

/-- The index equivalence `(μ, j) ↦ Fin.append μ (j)`. -/
private def ftT_appendEquiv (n : ℕ) : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.append p.1 (fun _ : Fin 1 => p.2)
  invFun α := (fun i => α (Fin.castAdd 1 i), α (Fin.last n))
  left_inv p := by
    rcases p with ⟨μ, j⟩
    simp only [Prod.mk.injEq]
    refine ⟨funext fun i => Fin.append_left _ _ i, ?_⟩
    have : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
    rw [this, Fin.append_right]
  right_inv α := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp [Fin.append_left]
    · have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp only [Fin.append_right]
      rfl

private theorem ftT_fastMonomial_append {n : ℕ} (Z : ComplexSpace (n + 1)) (μ : Fin n → ℕ) (j : ℕ) :
    fastMonomial Z (Fin.append μ (fun _ : Fin 1 => j)) =
      fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ * Z (Fin.last n) ^ j := by
  unfold fastMonomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.prod_singleton]
  rfl

private theorem ftT_norm_init_le {n : ℕ} (Z : ComplexSpace (n + 1)) :
    ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace n)‖ ≤ ‖Z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 fun i => norm_le_pi_norm Z _

/-- A fast series with coefficients analytic in a scalar variable: analytic jointly, with Taylor coefficients the
scalar Taylor coefficients of its coefficients. -/
private theorem ftT_joint_series {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (b : (Fin n → ℕ) → ℂ → ℂ)
    (hb : ∀ μ, DifferentiableOn ℂ (b μ) (Metric.ball 0 R)) (B : (Fin n → ℕ) → ℝ)
    (hbB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖b μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) =>
        ∑' μ, b μ (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
        (Metric.ball 0 (min ρ R)) ∧
      ∀ μ j, multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
          ∑' μ, b μ (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
          (Fin.append μ (fun _ : Fin 1 => j)) = iteratedDeriv j (b μ) 0 / (j.factorial : ℂ) := by
  have hmin : 0 < min ρ R := lt_min hρ hR
  have hB0 : ∀ μ, 0 ≤ B μ := fun μ => (norm_nonneg _).trans (hbB μ 0 (Metric.mem_ball_self hR))
  have hlastR : ∀ Z ∈ Metric.ball (0 : ComplexSpace (n + 1)) (min ρ R), Z (Fin.last n) ∈ Metric.ball (0 : ℂ) R := by
    intro Z hZ
    rw [Metric.mem_ball, dist_zero_right] at hZ ⊢
    exact lt_of_le_of_lt (norm_le_pi_norm Z _) (lt_of_lt_of_le hZ (min_le_right _ _))
  have hinitρ : ∀ Z ∈ Metric.ball (0 : ComplexSpace (n + 1)) (min ρ R),
      ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace n)‖ ≤ ρ := by
    intro Z hZ
    rw [Metric.mem_ball, dist_zero_right] at hZ
    exact ((ftT_norm_init_le Z).trans hZ.le).trans (min_le_left _ _)
  have hanalytic : AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) =>
      ∑' μ, b μ (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
      (Metric.ball 0 (min ρ R)) := by
    refine ftT_analytic_tsum Metric.isOpen_ball (fun μ Z hZ => ?_) hB ?_
    · have h1 : AnalyticAt ℂ (b μ) (Z (Fin.last n)) :=
        (hb μ).analyticAt (Metric.isOpen_ball.mem_nhds (hlastR Z hZ))
      have hproj : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => Z (Fin.last n)) Z :=
        (ContinuousLinearMap.proj (Fin.last n) : ComplexSpace (n + 1) →L[ℂ] ℂ).analyticAt Z
      have h2 : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => b μ (Z (Fin.last n))) Z :=
        AnalyticAt.comp (f := fun Z : ComplexSpace (n + 1) => Z (Fin.last n)) h1 hproj
      have hinit : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => (fun i => Z (Fin.castAdd 1 i) : ComplexSpace n)) Z :=
        (ContinuousLinearMap.pi fun i : Fin n =>
          (ContinuousLinearMap.proj (Fin.castAdd 1 i) : ComplexSpace (n + 1) →L[ℂ] ℂ)).analyticAt Z
      have h3 : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) Z :=
        (ftT_monomial_analytic μ _ (Set.mem_univ _)).comp hinit
      exact h2.mul h3
    · intro μ Z hZ
      rw [norm_mul]
      exact mul_le_mul (hbB μ _ (hlastR Z hZ)) (ftT_norm_fastMonomial_le hρ.le _ (hinitρ Z hZ) μ)
        (norm_nonneg _) (hB0 μ)
  refine ⟨hanalytic, ?_⟩
  -- coefficients from an explicit expansion
  let c : (Fin (n + 1) → ℕ) → ℂ := fun α =>
    iteratedDeriv (α (Fin.last n)) (b (fun i => α (Fin.castAdd 1 i))) 0 / ((α (Fin.last n)).factorial : ℂ)
  have hc : ∀ μ j, c (Fin.append μ (fun _ : Fin 1 => j)) = iteratedDeriv j (b μ) 0 / (j.factorial : ℂ) := by
    intro μ j
    have h1 : (fun i => (Fin.append μ (fun _ : Fin 1 => j) : Fin (n + 1) → ℕ) (Fin.castAdd 1 i)) = μ :=
      funext fun i => Fin.append_left _ _ i
    have h2 : (Fin.append μ (fun _ : Fin 1 => j) : Fin (n + 1) → ℕ) (Fin.last n) = j := by
      have : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
      rw [this, Fin.append_right]
    simp only [c, h1, h2]
  have hcoef := multiTaylorCoefficient_eq_of_hasSum hmin hanalytic (b := c) (fun Z hZ => by
    have hZb : Z ∈ Metric.ball (0 : ComplexSpace (n + 1)) (min ρ R) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hZ
    set E : ComplexSpace n := fun i => Z (Fin.castAdd 1 i)
    set v : ℂ := Z (Fin.last n)
    have hvR : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hlastR Z hZb
    have hEρ : ‖E‖ ≤ ρ := hinitρ Z hZb
    set R' : ℝ := (‖v‖ + R) / 2 with hR'def
    have hR'pos : 0 < R' := by
      have : 0 ≤ ‖v‖ := norm_nonneg v
      rw [hR'def]; linarith
    have hvR' : ‖v‖ < R' := by rw [hR'def]; linarith
    have hR'R : R' < R := by rw [hR'def]; linarith
    -- the reindexed family
    let T : (Fin n → ℕ) × ℕ → ℂ := fun p =>
      iteratedDeriv p.2 (b p.1) 0 / (p.2.factorial : ℂ) * (fastMonomial E p.1 * v ^ p.2)
    have hTeq : ∀ p, c (ftT_appendEquiv n p) * fastMonomial Z (ftT_appendEquiv n p) = T p := by
      intro p
      change c (Fin.append p.1 (fun _ : Fin 1 => p.2)) * fastMonomial Z (Fin.append p.1 (fun _ : Fin 1 => p.2)) = _
      rw [hc, ftT_fastMonomial_append]
    have hTsum : Summable (fun p => ‖T p‖) := by
      have hgeom : Summable (fun j : ℕ => (‖v‖ / R') ^ j) :=
        summable_geometric_of_lt_one (by positivity) ((div_lt_one hR'pos).2 hvR')
      have hprod := Summable.mul_of_nonneg (f := fun μ => B μ * ρ ^ additiveFastDegree μ)
        (g := fun j : ℕ => (‖v‖ / R') ^ j) hB hgeom
        (fun μ => mul_nonneg (hB0 μ) (pow_nonneg hρ.le _)) (fun j => by positivity)
      refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hprod
      have hcb := ftT_cauchy1 (b := b p.1) hR'pos ((hb p.1).mono (Metric.closedBall_subset_ball hR'R))
        (fun z hz => hbB p.1 z (Metric.closedBall_subset_ball hR'R hz)) p.2
      have hmon := ftT_norm_fastMonomial_le hρ.le E hEρ p.1
      simp only [T, norm_mul, norm_pow]
      calc ‖iteratedDeriv p.2 (b p.1) 0 / (p.2.factorial : ℂ)‖ * (‖fastMonomial E p.1‖ * ‖v‖ ^ p.2)
          ≤ (B p.1 * (R'⁻¹) ^ p.2) * (ρ ^ additiveFastDegree p.1 * ‖v‖ ^ p.2) := by
            have h0 : 0 ≤ B p.1 * (R'⁻¹) ^ p.2 := mul_nonneg (hB0 _) (by positivity)
            exact mul_le_mul hcb (mul_le_mul_of_nonneg_right hmon (by positivity))
              (by positivity) h0
        _ = B p.1 * ρ ^ additiveFastDegree p.1 * (‖v‖ / R') ^ p.2 := by
            rw [div_pow, inv_pow]; ring
    have hTall : HasSum T (∑' p, T p) := (hTsum.of_norm).hasSum
    have hfib : ∀ μ, HasSum (fun j => T (μ, j)) (fastMonomial E μ * b μ v) := by
      intro μ
      have := (ftT_taylor1 (hb μ) hvR).mul_left (fastMonomial E μ)
      convert this using 1
      funext j
      simp only [T]
      ring
    have hg := hTall.prod_fiberwise hfib
    have hFsum : HasSum (fun μ => fastMonomial E μ * b μ v)
        (∑' μ, b μ (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) := by
      have hs : Summable (fun μ => b μ v * fastMonomial E μ) := by
        refine Summable.of_norm_bounded hB fun μ => ?_
        rw [norm_mul]
        exact mul_le_mul (hbB μ _ (by simpa [Metric.mem_ball, dist_zero_right] using hvR))
          (ftT_norm_fastMonomial_le hρ.le _ hEρ μ) (norm_nonneg _) (hB0 μ)
      have := hs.hasSum
      convert this using 1
      funext μ; ring
    have huniq := hg.unique hFsum
    rw [← huniq]
    have : HasSum ((fun α => c α * fastMonomial Z α) ∘ ftT_appendEquiv n) (∑' p, T p) := by
      convert hTall using 1
      funext p
      exact hTeq p
    exact (ftT_appendEquiv n).hasSum_iff.mp this)
  intro μ j
  rw [hcoef, hc]

/-! ### Library part C -/

/-- The projection to the first `n` coordinates. -/
private def ftT_initCLM (n : ℕ) : ComplexSpace (n + 1) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 1 i)

private theorem ftT_initCLM_apply (n : ℕ) (Z : ComplexSpace (n + 1)) :
    ftT_initCLM n Z = fun i => Z (Fin.castAdd 1 i) := rfl

private theorem ftT_initCLM_single (n : ℕ) (i : Fin n) :
    ftT_initCLM n (Pi.single (Fin.castAdd 1 i) (1 : ℂ)) = Pi.single i 1 := by
  ext j
  rw [ftT_initCLM_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : Fin.castAdd 1 j ≠ Fin.castAdd 1 i := fun e => h (Fin.castAdd_inj.mp e)
    simp [h, h']

/-- Jets of a function of the first `n` coordinates. -/
private theorem ftT_jet_init {n : ℕ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hG : AnalyticOnNhd ℂ G U) (hU : IsOpen U) (w : List (Fin n)) :
    ∀ Z : ComplexSpace (n + 1), ftT_initCLM n Z ∈ U →
      complexProfileJet (w.map (Fin.castAdd 1)) (fun Z => G (ftT_initCLM n Z)) Z =
        complexProfileJet w G (ftT_initCLM n Z) := by
  induction w with
  | nil => intro Z _; rfl
  | cons i w ih =>
      intro Z hZ
      rw [List.map_cons, Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.complexProfileJet_cons, Hilbert16.AdditivePrimitives.coordDeriv,
        Hilbert16.AdditivePrimitives.coordDeriv]
      have hnear : {Y : ComplexSpace (n + 1) | ftT_initCLM n Y ∈ U} ∈ 𝓝 Z :=
        (ftT_initCLM n).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hZ)
      have hfun : complexProfileJet (w.map (Fin.castAdd 1)) (fun Z => G (ftT_initCLM n Z)) =ᶠ[𝓝 Z]
          (fun Y => complexProfileJet w G (ftT_initCLM n Y)) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [hfun.fderiv_eq]
      have hJ : DifferentiableAt ℂ (complexProfileJet w G) (ftT_initCLM n Z) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hG w _ hZ).differentiableAt
      have hcomp := hJ.hasFDerivAt.comp Z (ftT_initCLM n).hasFDerivAt
      rw [show (fun Y => complexProfileJet w G (ftT_initCLM n Y)) =
          (complexProfileJet w G) ∘ (ftT_initCLM n) from rfl, hcomp.fderiv,
        ContinuousLinearMap.comp_apply, ftT_initCLM_single]

private theorem ftT_append_zero_castAdd {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) :
    (Fin.append μ (fun _ : Fin 1 => 0) : Fin (n + 1) → ℕ) (Fin.castAdd 1 i) = μ i :=
  Fin.append_left _ _ i

private theorem ftT_append_last {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    (Fin.append μ (fun _ : Fin 1 => j) : Fin (n + 1) → ℕ) (Fin.last n) = j := by
  have : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
  rw [this, Fin.append_right]

private theorem ftT_word_append_zero {n : ℕ} (μ : Fin n → ℕ) :
    (List.finRange (n + 1)).flatMap
        (fun i => List.replicate ((Fin.append μ (fun _ : Fin 1 => 0) : Fin (n + 1) → ℕ) i) i) =
      ((List.finRange n).flatMap (fun i => List.replicate (μ i) i)).map (Fin.castAdd 1) := by
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hl : (Fin.append μ (fun _ : Fin 1 => 0) : Fin (n + 1) → ℕ) (Fin.last n) = 0 := ftT_append_last μ 0
  rw [hl, List.replicate_zero, List.append_nil]
  congr 1
  funext i
  rw [List.map_replicate]
  change List.replicate ((Fin.append μ (fun _ : Fin 1 => 0) : Fin (n + 1) → ℕ) (Fin.castAdd 1 i))
    (Fin.castAdd 1 i) = _
  rw [ftT_append_zero_castAdd]

/-- Taylor coefficients of a function of the first `n` coordinates. -/
private theorem ftT_coeff_init {n : ℕ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hG : AnalyticOnNhd ℂ G U) (hU : IsOpen U) (h0 : (0 : ComplexSpace n) ∈ U) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) => G (fun i => Z (Fin.castAdd 1 i)))
        (Fin.append μ (fun _ : Fin 1 => 0)) = multiTaylorCoefficient G μ := by
  unfold multiTaylorCoefficient
  rw [ftT_word_append_zero]
  have hj := ftT_jet_init hG hU ((List.finRange n).flatMap (fun i => List.replicate (μ i) i)) 0
    (by rw [map_zero]; exact h0)
  have h0' : ftT_initCLM n (0 : ComplexSpace (n + 1)) = 0 := by simp
  rw [h0'] at hj
  change complexProfileJet _ (fun Z => G (ftT_initCLM n Z)) 0 / _ = _
  rw [hj, Fin.prod_univ_add]
  simp only [ftT_append_zero_castAdd, Finset.univ_unique, Finset.prod_singleton]
  have : (Fin.append μ (fun _ : Fin 1 => 0) : Fin (n + 1) → ℕ) (Fin.natAdd n default) = 0 :=
    Fin.append_right _ _ _
  rw [this]
  simp

private theorem ftT_analyticAt_eval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z : ComplexSpace m) :
    AnalyticAt ℂ (fun x : ComplexSpace m => MvPolynomial.eval x P) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
  | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact hp.mul ((ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ).analyticAt z)

/-- Taylor coefficients of the restriction to the slice `last = 0`. -/
private theorem ftT_coeff_slice0 {n : ℕ} {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (h0 : (0 : ComplexSpace (n + 1)) ∈ U) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun Y : ComplexSpace n => f (Fin.snoc Y 0)) μ =
      multiTaylorCoefficient f (Fin.snoc μ 0) := by
  have hs0 : (Fin.snoc (0 : ComplexSpace n) (0 : ℂ) : ComplexSpace (n + 1)) = 0 := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  have hj := ftT_slice_jet hf hU 0 ((List.finRange n).flatMap (fun i => List.replicate (μ i) i)) 0
    (by rw [hs0]; exact h0)
  unfold multiTaylorCoefficient
  rw [ftT_word_snoc]
  change complexProfileJet _ (fun Y => complexProfileJet (List.replicate 0 (Fin.last n)) f (Fin.snoc Y 0)) 0 / _ = _
  rw [hj, hs0, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Killing the last variable of a polynomial reads its coefficients with last exponent zero. -/
private theorem ftT_coeff_killLast {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℂ) (μ : Fin n → ℕ) :
    (MvPolynomial.aeval (fun i : Fin (n + 1) =>
        if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ) else 0) Q).coeff
        (Finsupp.equivFunOnFinite.symm μ) =
      Q.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc μ 0)) := by
  classical
  rw [← multiTaylorCoefficient_eval, ← multiTaylorCoefficient_eval]
  have heval : (fun X : ComplexSpace n => MvPolynomial.eval X (MvPolynomial.aeval (fun i : Fin (n + 1) =>
        if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ) else 0) Q)) =
      fun X => MvPolynomial.eval (Fin.snoc X 0) Q := by
    funext X
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
        congr 1
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.val_castSucc, j.isLt, dite_true, MvPolynomial.eval_X]
          exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) X j).symm
  rw [heval]
  exact ftT_coeff_slice0 (f := fun Z => MvPolynomial.eval Z Q) (U := Set.univ)
    (fun Z _ => ftT_analyticAt_eval Q Z) isOpen_univ (Set.mem_univ _) μ

private theorem ftT_snoc_eq_append {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    (Fin.snoc μ j : Fin (n + 1) → ℕ) = Fin.append μ (fun _ : Fin 1 => j) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.snoc_last, ftT_append_last]
  · rw [Fin.snoc_castSucc]
    exact (Fin.append_left _ _ k).symm

private theorem ftT_append_init_last {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    Fin.append (fun i => ν (Fin.castAdd 1 i)) (fun _ : Fin 1 => ν (Fin.last n)) = ν :=
  (ftT_appendEquiv n).right_inv ν

private theorem ftT_degree_append {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    additiveFastDegree (Fin.append μ (fun _ : Fin 1 => j)) = additiveFastDegree μ + j := by
  unfold additiveFastDegree
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private theorem ftT_series_at_zero {m : ℕ} (a : (Fin m → ℕ) → ℂ) :
    ∑' κ, a κ * fastMonomial (0 : ComplexSpace m) κ = a 0 := by
  classical
  have : ∀ κ : Fin m → ℕ, a κ * fastMonomial (0 : ComplexSpace m) κ = if κ = 0 then a 0 else 0 := by
    intro κ
    by_cases hκ : κ = 0
    · subst hκ; simp [fastMonomial]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hκ)]
      obtain ⟨i, hi⟩ : ∃ i, κ i ≠ 0 := by
        by_contra h
        exact hκ (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
      have : fastMonomial (0 : ComplexSpace m) κ = 0 := by
        unfold fastMonomial
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
      rw [this, mul_zero]
  simp only [this, tsum_ite_eq]

/-- The polynomial side of a state composition: killing the last variable after substituting a lifted inner
polynomial. -/
private theorem ftT_stateComposition_poly {n : ℕ} (N : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (φ : (Fin n → ℕ) → ℂ) (φt : (Fin (n + 1) → ℕ) → ℂ)
    (hφt : ∀ κ : Fin n → ℕ, φt (Fin.append κ (fun _ : Fin 1 => 0)) = φ κ) (μ : Fin n → ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (lastSubst (finiteFastPolynomial N φt)) P).coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => 0))) =
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ)
          else finiteFastPolynomial N φ) P).coeff (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  rw [← ftT_snoc_eq_append, ← ftT_coeff_killLast]
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ) else 0
  suffices hsuff : (MvPolynomial.aeval g) (MvPolynomial.eval₂Hom MvPolynomial.C
      (lastSubst (finiteFastPolynomial N φt)) P) =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ)
          else finiteFastPolynomial N φ) P by
    rw [hsuff]
  have hm := MvPolynomial.map_eval₂Hom MvPolynomial.C (lastSubst (finiteFastPolynomial N φt))
    (MvPolynomial.aeval g).toRingHom P
  change (MvPolynomial.aeval g).toRingHom _ = _
  rw [hm]
  have hf : (MvPolynomial.aeval g).toRingHom.comp MvPolynomial.C = (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ) := by
    ext c
    simp
  have hg : (fun i => (MvPolynomial.aeval g).toRingHom (lastSubst (finiteFastPolynomial N φt) i)) =
      (fun i : Fin (n + 1) => if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ)
          else finiteFastPolynomial N φ) := by
    funext i
    by_cases hi : i.val < n
    · simp only [lastSubst, hi, dite_true, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, g]
    · simp only [lastSubst, hi, dite_false, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      apply MvPolynomial.ext
      intro m
      have hm : m = Finsupp.equivFunOnFinite.symm (fun i => m i) := by ext; simp
      rw [hm, ftT_coeff_killLast, finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
      have hsum : ∑ i, (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => m i) 0 : Fin (n + 1) → ℕ)) i =
          ∑ i, (Finsupp.equivFunOnFinite.symm (fun i => m i)) i := by
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum]
      split_ifs with h
      · simp only [Finsupp.coe_equivFunOnFinite_symm]
        rw [ftT_snoc_eq_append]
        exact hφt _
      · rfl
  rw [hf, hg]

private theorem ftT_stateComposition_lift {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : (Fin n → ℕ) → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : (Fin n → ℕ) → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : (Fin n → ℕ) → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ))
    (hφ0 : φ 0 = 0) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun w : ComplexSpace n =>
        ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) μ =
      multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
        (fun Z : ComplexSpace (n + 1) => ∑' ν, F ν (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν)
          (Fin.snoc (α := fun _ => ℂ) (fun i => Z (Fin.castSucc i))
            ((fun Z : ComplexSpace (n + 1) => ∑' κ, φ κ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) κ) Z)))
        (Fin.append μ (fun _ : Fin 1 => 0)) := by
  have hmin : 0 < min ρ R := lt_min hρ hR
  obtain ⟨hFj, _⟩ := ftT_joint_series hρ hR F hF B hFB hB
  have hφe_an : AnalyticOnNhd ℂ (fun w : ComplexSpace n => ∑' κ, φ κ * fastMonomial w κ) (Metric.ball 0 ρ) :=
    ftT_series_analytic hρ φ hφ
  let ι : ComplexSpace n → ComplexSpace (n + 1) := fun w =>
    Fin.snoc w (∑' κ, φ κ * fastMonomial w κ)
  have hι_an : AnalyticOnNhd ℂ ι (Metric.ball 0 ρ) := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w : ComplexSpace n => (Fin.snoc w (0 : ℂ) : ComplexSpace (n + 1))) w :=
      ((ftT_snocCLM n).analyticAt w).congr (Filter.Eventually.of_forall fun y => ftT_snocCLM_apply n y)
    have h2 : AnalyticAt ℂ (fun w : ComplexSpace n => (∑' κ, φ κ * fastMonomial w κ) •
        (Pi.single (Fin.last n) (1 : ℂ) : ComplexSpace (n + 1))) w :=
      (hφe_an w hw).smul analyticAt_const
    have heq : ι = fun w => (Fin.snoc w (0 : ℂ) : ComplexSpace (n + 1)) +
        (∑' κ, φ κ * fastMonomial w κ) • Pi.single (Fin.last n) (1 : ℂ) := by
      funext w
      exact ftT_snoc_add_last w _
    rw [heq]
    exact h1.add h2
  let Fj : ComplexSpace (n + 1) → ℂ := fun Z =>
    ∑' ν, F ν (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν
  have hGι : (fun w : ComplexSpace n => ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) =
      Fj ∘ ι := by
    funext w
    simp only [Function.comp_apply, Fj, ι, Fin.snoc_last]
    congr 1
    funext ν
    congr 2
    funext i
    exact (Fin.snoc_castSucc (α := fun _ => ℂ) _ w i).symm
  let U : Set (ComplexSpace n) := Metric.ball 0 ρ ∩ ι ⁻¹' Metric.ball 0 (min ρ R)
  have hU : IsOpen U :=
    hι_an.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hι0 : ι 0 = 0 := by
    simp only [ι]
    rw [ftT_series_at_zero, hφ0]
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  have h0U : (0 : ComplexSpace n) ∈ U := ⟨Metric.mem_ball_self hρ, by
    show ι 0 ∈ Metric.ball 0 (min ρ R); rw [hι0]; exact Metric.mem_ball_self hmin⟩
  have hG_an : AnalyticOnNhd ℂ (Fj ∘ ι) U := fun w hw => (hFj (ι w) hw.2).comp (hι_an w hw.1)
  rw [hGι, ← ftT_coeff_init hG_an hU h0U μ]
  rfl

/-- Taylor coefficients of a state composition in `n` variables (polynomial form of the composition). -/
private theorem ftT_stateComposition_gen {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : (Fin n → ℕ) → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : (Fin n → ℕ) → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : (Fin n → ℕ) → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ))
    (hφ0 : φ 0 = 0) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun w : ComplexSpace n =>
        ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) μ =
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ)
          else finiteFastPolynomial (additiveFastDegree μ) φ)
        (finiteFastPolynomial (additiveFastDegree μ) (fun ν : Fin (n + 1) → ℕ =>
          iteratedDeriv (ν (Fin.last n)) (F (fun i => ν (Fin.castAdd 1 i))) 0 /
            ((ν (Fin.last n)).factorial : ℂ)))).coeff (Finsupp.equivFunOnFinite.symm μ) := by
  have hmin : 0 < min ρ R := lt_min hρ hR
  obtain ⟨hFj, hFjc⟩ := ftT_joint_series hρ hR F hF B hFB hB
  obtain ⟨hφj, hφjc⟩ := ftT_joint_series hρ hR (fun κ (_ : ℂ) => φ κ)
    (fun κ => differentiableOn_const _) (fun κ => ‖φ κ‖) (fun κ v _ => le_rfl) hφ
  have hφt0 : (fun Z : ComplexSpace (n + 1) => ∑' κ, (fun κ (_ : ℂ) => φ κ) κ (Z (Fin.last n)) *
      fastMonomial (fun i => Z (Fin.castAdd 1 i)) κ) 0 = 0 := by
    have h0 : (fun i => (0 : ComplexSpace (n + 1)) (Fin.castAdd 1 i)) = (0 : ComplexSpace n) := rfl
    simp only [h0]
    rw [ftT_series_at_zero, hφ0]
  have hdeg : ∑ i, (Fin.append μ (fun _ : Fin 1 => 0) : Fin (n + 1) → ℕ) i ≤ additiveFastDegree μ := by
    show additiveFastDegree (Fin.append μ (fun _ : Fin 1 => 0)) ≤ additiveFastDegree μ
    rw [ftT_degree_append]
    simp
  rw [ftT_stateComposition_lift hρ hR F hF B hFB hB φ hφ hφ0 μ]
  rw [multiTaylorCoefficient_comp_last hmin hFj hφj hφt0 (additiveFastDegree μ)
    (Fin.append μ (fun _ : Fin 1 => 0)) hdeg]
  have hP : finiteFastPolynomial (additiveFastDegree μ) (multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
        ∑' ν, F ν (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν)) =
      finiteFastPolynomial (additiveFastDegree μ) (fun ν : Fin (n + 1) → ℕ =>
          iteratedDeriv (ν (Fin.last n)) (F (fun i => ν (Fin.castAdd 1 i))) 0 /
            ((ν (Fin.last n)).factorial : ℂ)) := by
    congr 1
    funext ν
    have := hFjc (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))
    rw [ftT_append_init_last] at this
    exact this
  rw [hP]
  apply ftT_stateComposition_poly
  intro κ
  have := hφjc κ 0
  simpa using this

/-- Taylor coefficients of the substitution of a fast graph into the state of a fast series: the mixed state
composition. -/
private theorem ftT_mixedStateComposition (S : MixedSpec) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : MixedFastIndex S → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : MixedFastIndex S → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : MixedFastIndex S → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ))
    (hφ0 : φ 0 = 0) (μ : MixedFastIndex S) :
    multiTaylorCoefficient (fun w : ComplexSpace (S.left.count + S.right.count) =>
        ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) μ =
      mixedStateComposition S F φ μ := by
  rw [ftT_stateComposition_gen hρ hR F hF B hFB hB φ hφ hφ0 μ]
  rfl

/-! ### Library part D -/

/-- Taylor coefficients of a product of analytic functions. -/
private theorem ftT_coeff_mul {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {f g : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ)) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun X => f X * g X) μ =
      mixedCoefficientProduct (multiTaylorCoefficient f) (multiTaylorCoefficient g) μ :=
  multiTaylorCoefficient_mul hρ hf hg (additiveFastDegree μ) μ le_rfl

/-- Taylor coefficients of a product of two power series: the coefficient product. -/
private theorem ftT_series_mul_coeff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a b : (Fin n → ℕ) → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α))
    (hb : Summable (fun α => ‖b α‖ * ρ ^ additiveFastDegree α)) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun X : ComplexSpace n =>
        (∑' α, a α * fastMonomial X α) * ∑' α, b α * fastMonomial X α) μ = mixedCoefficientProduct a b μ := by
  rw [ftT_coeff_mul hρ (ftT_series_analytic hρ a ha) (ftT_series_analytic hρ b hb),
    ftT_series_coeff hρ a ha, ftT_series_coeff hρ b hb]

/-- The finite fast polynomial of an array without its constant term. -/
private theorem ftT_finiteFastPolynomial_add_const {n : ℕ} (N : ℕ) (a : (Fin n → ℕ) → ℂ) :
    finiteFastPolynomial N (fun κ => if κ = 0 then 0 else a κ) + MvPolynomial.C (a 0) =
      finiteFastPolynomial N a := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_add, finiteFastPolynomial_coeff, finiteFastPolynomial_coeff, MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_le, ite_true]
    split_ifs with h
    · rw [zero_add]; rfl
    · exact absurd rfl h
  · have hm' : (fun i => m i) ≠ (0 : Fin n → ℕ) := by
      intro h
      apply hm
      ext i
      exact congrFun h i
    have hm'' : (0 : Fin n →₀ ℕ) ≠ m := fun h => hm h.symm
    simp only [hm', ite_false, hm'', add_zero]

/-- A one-variable power polynomial in the last variable. -/
private theorem ftT_finiteFastPolynomial_last {n : ℕ} (N : ℕ) (d : ℕ → ℂ) :
    finiteFastPolynomial N (fun ν : Fin (n + 1) → ℕ =>
        if (fun i => ν (Fin.castAdd 1 i)) = 0 then d (ν (Fin.last n)) else 0) =
      ∑ j ∈ Finset.range (N + 1), MvPolynomial.C (d j) * MvPolynomial.X (Fin.last n) ^ j := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [finiteFastPolynomial_coeff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
  have hiff : ∀ j, (Finsupp.single (Fin.last n) j = m) ↔
      ((fun i => m (Fin.castAdd 1 i)) = (0 : Fin n → ℕ) ∧ m (Fin.last n) = j) := by
    intro j
    constructor
    · rintro rfl
      refine ⟨funext fun i => ?_, by simp⟩
      simp only [Pi.zero_apply]
      rw [Finsupp.single_apply, if_neg]
      exact (Fin.castSucc_lt_last i).ne'
    · rintro ⟨h0, hj⟩
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [hj]
      · rw [Finsupp.single_apply, if_neg (Fin.castSucc_lt_last k).ne']
        exact (congrFun h0 k).symm
  simp_rw [hiff]
  by_cases hinit : (fun i => m (Fin.castAdd 1 i)) = (0 : Fin n → ℕ)
  · have hsum : ∑ i, m i = m (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      have : ∀ k : Fin n, m (Fin.castSucc k) = 0 := fun k => congrFun hinit k
      simp [this]
    simp only [hinit, true_and, if_true]
    rw [hsum]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  · simp [hinit]

/-- Taylor coefficients of an analytic function of a power series: the finite analytic operation. -/
private theorem ftT_coefficientAnalytic {n : ℕ} {ρ R M : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (f : ℂ → ℂ)
    (a : (Fin n → ℕ) → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball (a 0) R))
    (hfM : ∀ v ∈ Metric.ball (a 0) R, ‖f v‖ ≤ M)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) (μ : Fin n → ℕ) :
    multiTaylorCoefficient (fun w : ComplexSpace n => f (∑' κ, a κ * fastMonomial w κ)) μ =
      mixedCoefficientAnalytic f a μ := by
  classical
  let F : (Fin n → ℕ) → ℂ → ℂ := fun ν v => if ν = 0 then f (a 0 + v) else 0
  let φ : (Fin n → ℕ) → ℂ := fun κ => if κ = 0 then 0 else a κ
  have hF : ∀ ν, DifferentiableOn ℂ (F ν) (Metric.ball 0 R) := by
    intro ν
    by_cases hν : ν = 0
    · simp only [F, hν, if_true]
      intro v hv
      have hv' : a 0 + v ∈ Metric.ball (a 0) R := by
        rw [Metric.mem_ball, dist_eq_norm] at hv ⊢; simpa using hv
      have htr : DifferentiableAt ℂ (fun v : ℂ => a 0 + v) v := by fun_prop
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hv')).comp v htr).differentiableWithinAt
    · simp only [F, hν, if_false]
      exact differentiableOn_const _
  let B : (Fin n → ℕ) → ℝ := fun ν => if ν = 0 then M else 0
  have hFB : ∀ ν, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F ν v‖ ≤ B ν := by
    intro ν v hv
    by_cases hν : ν = 0
    · simp only [F, B, hν, if_true]
      apply hfM
      rw [Metric.mem_ball, dist_eq_norm] at hv ⊢; simpa using hv
    · simp [F, B, hν]
  have hB : Summable (fun ν => B ν * ρ ^ additiveFastDegree ν) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro ν hν
    simp only [Finset.mem_singleton] at hν
    simp [B, hν]
  have hφ : Summable (fun κ => ‖φ κ‖ * ρ ^ additiveFastDegree κ) := by
    refine Summable.of_nonneg_of_le (fun κ => by positivity) (fun κ => ?_) ha
    by_cases hκ : κ = 0
    · simp [φ, hκ]; positivity
    · simp [φ, hκ]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφsum : ∀ w : ComplexSpace n, ‖w‖ < ρ →
      ∑' κ, a κ * fastMonomial w κ = a 0 + ∑' κ, φ κ * fastMonomial w κ := by
    intro w hw
    have hs1 := ftT_series_summable hρ.le φ hφ hw.le
    have hsplit : ∀ κ, a κ * fastMonomial w κ =
        (if κ = 0 then a 0 else 0) + φ κ * fastMonomial w κ := by
      intro κ
      by_cases hκ : κ = 0
      · subst hκ; simp [φ, fastMonomial]
      · simp [φ, hκ]
    rw [tsum_congr hsplit, Summable.tsum_add (summable_of_ne_finset_zero (s := {0}) (fun κ hκ => by
      simp only [Finset.mem_singleton] at hκ; simp [hκ])) hs1, tsum_ite_eq]
  have hfun : ∀ w : ComplexSpace n, ‖w‖ < ρ → f (∑' κ, a κ * fastMonomial w κ) =
      ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν := by
    intro w hw'
    symm
    rw [tsum_eq_single 0 (fun ν hν => by simp [F, hν])]
    have hmon0 : fastMonomial w 0 = 1 := by simp [fastMonomial]
    simp only [F, ite_true, hmon0, mul_one]
    rw [hφsum w hw']
  rw [multiTaylorCoefficient_congr hρ hfun, ftT_stateComposition_gen hρ hR F hF B hFB hB φ hφ hφ0 μ]
  -- the polynomial identity
  have hc : (fun ν : Fin (n + 1) → ℕ =>
        iteratedDeriv (ν (Fin.last n)) (F (fun i => ν (Fin.castAdd 1 i))) 0 / ((ν (Fin.last n)).factorial : ℂ)) =
      fun ν => if (fun i => ν (Fin.castAdd 1 i)) = 0 then
        iteratedDeriv (ν (Fin.last n)) f (a 0) / ((ν (Fin.last n)).factorial : ℂ) else 0 := by
    funext ν
    by_cases hν : (fun i => ν (Fin.castAdd 1 i)) = 0
    · simp only [F, hν, ite_true]
      rw [iteratedDeriv_comp_const_add]
      simp only [add_zero]
    · simp only [F, hν, ite_false, iteratedDeriv_const]
      split_ifs <;> simp
  have hlast := ftT_finiteFastPolynomial_last (n := n) (additiveFastDegree μ)
    (fun j => iteratedDeriv j f (a 0) / (j.factorial : ℂ))
  simp only at hlast
  rw [hc, hlast]
  have hpoly : (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin n) ℂ)
          else finiteFastPolynomial (additiveFastDegree μ) φ))
      (∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        MvPolynomial.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * MvPolynomial.X (Fin.last n) ^ j) =
      ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        MvPolynomial.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) *
          (finiteFastPolynomial (additiveFastDegree μ) a - MvPolynomial.C (a 0)) ^ j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    simp only [Fin.val_last, lt_irrefl, dite_false]
    rw [← ftT_finiteFastPolynomial_add_const (additiveFastDegree μ) a, add_sub_cancel_right]
  rw [hpoly]
  rfl

/-! ### Library part E -/

private theorem ftT_degree_le_of_le {n : ℕ} {a b : Fin n →₀ ℕ} (h : a ≤ b) :
    ∑ i, a i ≤ ∑ i, b i :=
  Finset.sum_le_sum fun i _ => h i

/-- The coefficient product at an index is the coefficient of the product of truncations at any level above its
degree. -/
private theorem ftT_product_trunc {n : ℕ} (a b : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) {N : ℕ}
    (hN : additiveFastDegree μ ≤ N) :
    mixedCoefficientProduct a b μ =
      (finiteFastPolynomial N a * finiteFastPolynomial N b).coeff (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  unfold mixedCoefficientProduct
  apply coeff_mul_congr_of_le
  · intro c hc
    rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
    have h1 : ∑ i, c i ≤ additiveFastDegree μ := by
      have := ftT_degree_le_of_le hc
      simpa [additiveFastDegree] using this
    rw [if_pos h1, if_pos (h1.trans hN)]
  · intro c hc
    rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
    have h1 : ∑ i, c i ≤ additiveFastDegree μ := by
      have := ftT_degree_le_of_le hc
      simpa [additiveFastDegree] using this
    rw [if_pos h1, if_pos (h1.trans hN)]

/-- The coefficients of a truncation below the truncation level. -/
private theorem ftT_trunc_coeff {n : ℕ} (a : (Fin n → ℕ) → ℂ) {N : ℕ} {c : Fin n →₀ ℕ}
    (hc : ∑ i, c i ≤ N) : (finiteFastPolynomial N a).coeff c = a ⇑c := by
  rw [finiteFastPolynomial_coeff, if_pos hc]

/-- Leibniz rule for an additive weight on coefficient products. -/
private theorem ftT_leibniz {n : ℕ} (w : (Fin n → ℕ) → ℂ) (hw : ∀ a b, w (a + b) = w a + w b)
    (x y : (Fin n → ℕ) → ℂ) (N : ℕ) (c : Fin n →₀ ℕ) :
    (finiteFastPolynomial N (fun a => w a * x a) * finiteFastPolynomial N y +
        finiteFastPolynomial N x * finiteFastPolynomial N (fun a => w a * y a)).coeff c =
      w ⇑c * (finiteFastPolynomial N x * finiteFastPolynomial N y).coeff c := by
  classical
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpc : p.1 + p.2 = c := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp only [finiteFastPolynomial_coeff]
  have hw' : w ⇑c = w ⇑p.1 + w ⇑p.2 := by
    rw [← hpc, Finsupp.coe_add]
    exact hw _ _
  split_ifs <;> rw [hw'] <;> ring

/-- Elimination of the reduced fibers: for fiber order `m ≥ 2` the fiber itself solves its homological equation on
every lower set of indices where the linear equation, the factorization and the reduced equation hold.
Source: `08-mixed.tex:879–885,906–915`. -/
private theorem ftT_fiber_identity {n : ℕ} (w : (Fin n → ℕ) → ℂ) (hw : ∀ a b, w (a + b) = w a + w b)
    (Lset : Set (Fin n → ℕ)) (hL : ∀ a b, a ≤ b → b ∈ Lset → a ∈ Lset)
    (t1 s tm inv G bb : (Fin n → ℕ) → ℂ) (k : ℂ)
    (hlin : ∀ μ ∈ Lset, w μ * t1 μ = mixedCoefficientProduct bb t1 μ)
    (hfact : ∀ μ ∈ Lset, tm μ = mixedCoefficientProduct t1 s μ)
    (hfeq : ∀ μ ∈ Lset, (w μ - k) * s μ = mixedCoefficientProduct inv G μ)
    (hinv : ∀ μ, mixedCoefficientProduct t1 inv μ = if μ = 0 then 1 else 0) :
    ∀ μ ∈ Lset, w μ * tm μ = mixedCoefficientProduct bb tm μ + k * tm μ + G μ := by
  classical
  intro μ hμ
  set N := additiveFastDegree μ with hNdef
  set m := (Finsupp.equivFunOnFinite.symm μ : Fin n →₀ ℕ) with hmdef
  have hm : ⇑m = μ := rfl
  have hdeg : ∑ i, m i = N := rfl
  let P : ((Fin n → ℕ) → ℂ) → MvPolynomial (Fin n) ℂ := fun x => finiteFastPolynomial N x
  -- below `μ`
  have hbelow : ∀ c : Fin n →₀ ℕ, c ≤ m → ⇑c ∈ Lset ∧ ∑ i, c i ≤ N := by
    intro c hc
    refine ⟨hL _ _ (fun i => hc i) hμ, ?_⟩
    rw [← hdeg]
    exact ftT_degree_le_of_le hc
  have hprod : ∀ (x y : (Fin n → ℕ) → ℂ) (c : Fin n →₀ ℕ), c ≤ m →
      mixedCoefficientProduct x y ⇑c = (P x * P y).coeff c := by
    intro x y c hc
    have := ftT_product_trunc x y ⇑c (N := N) (by
      have := (hbelow c hc).2; simpa [additiveFastDegree] using this)
    simpa using this
  -- the factorization below `μ`
  have htm : ∀ c ≤ m, (P tm).coeff c = (P t1 * P s).coeff c := by
    intro c hc
    rw [ftT_trunc_coeff _ (hbelow c hc).2, hfact _ (hbelow c hc).1, hprod _ _ c hc]
  -- the linear equation below `μ`
  have hDt1 : ∀ c ≤ m, (P (fun a => w a * t1 a)).coeff c = (P bb * P t1).coeff c := by
    intro c hc
    rw [ftT_trunc_coeff _ (hbelow c hc).2, hlin _ (hbelow c hc).1, hprod _ _ c hc]
  -- the reduced equation below `μ`
  have hDs : ∀ c ≤ m, (P (fun a => w a * s a)).coeff c =
      (MvPolynomial.C k * P s + P inv * P G).coeff c := by
    intro c hc
    rw [ftT_trunc_coeff _ (hbelow c hc).2, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      ftT_trunc_coeff _ (hbelow c hc).2, ← hprod _ _ c hc, ← hfeq _ (hbelow c hc).1]
    ring
  -- the inverse below `μ`
  have hone : ∀ c ≤ m, (P t1 * P inv).coeff c = (1 : MvPolynomial (Fin n) ℂ).coeff c := by
    intro c hc
    rw [← hprod _ _ c hc, hinv, MvPolynomial.coeff_one]
    by_cases h : c = 0
    · subst h; simp
    · have h' : (⇑c : Fin n → ℕ) ≠ 0 := fun e => h (DFunLike.coe_injective e)
      rw [if_neg h', if_neg (Ne.symm h)]
  have hle_refl : m ≤ m := le_refl m
  -- the computation
  have hmain : w μ * tm μ = w ⇑m * (P t1 * P s).coeff m := by
    rw [← htm m hle_refl, ftT_trunc_coeff _ (le_of_eq hdeg)]
    rfl
  rw [hmain, ← ftT_leibniz w hw t1 s N m]
  rw [MvPolynomial.coeff_add]
  -- first term
  have h1 : (P (fun a => w a * t1 a) * P s).coeff m = mixedCoefficientProduct bb tm μ := by
    rw [coeff_mul_congr_of_le (P' := P bb * P t1) (Q' := P s) hDt1 (fun _ _ => rfl), mul_assoc,
      coeff_mul_congr_of_le (P' := P bb) (Q' := P tm) (fun _ _ => rfl) (fun c hc => (htm c hc).symm)]
    rw [← hm, hprod _ _ m hle_refl]
  -- second term
  have h2 : (P t1 * P (fun a => w a * s a)).coeff m = k * tm μ + G μ := by
    rw [coeff_mul_congr_of_le (P' := P t1) (Q' := MvPolynomial.C k * P s + P inv * P G)
      (fun _ _ => rfl) hDs]
    rw [mul_add, MvPolynomial.coeff_add, ← mul_assoc, mul_comm (P t1) (MvPolynomial.C k), mul_assoc,
      MvPolynomial.coeff_C_mul, ← mul_assoc,
      coeff_mul_congr_of_le (P' := 1) (Q' := P G) hone (fun _ _ => rfl), one_mul,
      ftT_trunc_coeff _ (le_of_eq hdeg), ← htm m hle_refl, ftT_trunc_coeff _ (le_of_eq hdeg)]
    rfl
  rw [h1, h2]
  ring

/-- Taylor coefficients of the substitution of a fiber polynomial `T(w, u)` into the state of a fast series:
the mixed fiber composition. -/
private theorem ftT_mixedFiberComposition (S : MixedSpec) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : MixedFastIndex S → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : MixedFastIndex S → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : MixedFastIndex S → ℂ) (t : ℕ → MixedFastIndex S → ℂ)
    (hτ : Summable (fun α : Fin (S.left.count + S.right.count + 1) → ℕ =>
      ‖(if α (Fin.last _) = 0 then φ (fun i => α (Fin.castAdd 1 i))
        else t (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i)))‖ * ρ ^ additiveFastDegree α))
    (hφ0 : φ 0 = 0) (m : ℕ) (μ : MixedFastIndex S) :
    multiTaylorCoefficient (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        ∑' ν, F ν (∑' α, (if α (Fin.last _) = 0 then φ (fun i => α (Fin.castAdd 1 i))
            else t (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i))) * fastMonomial Z α) *
          fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν) (Fin.append μ (fun _ : Fin 1 => m)) =
      mixedFiberComposition S F φ t m μ := by
  classical
  set n := S.left.count + S.right.count
  set τ : (Fin (n + 1) → ℕ) → ℂ := fun α => if α (Fin.last _) = 0 then φ (fun i => α (Fin.castAdd 1 i))
    else t (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i)) with hτdef
  have hmin : 0 < min ρ R := lt_min hρ hR
  obtain ⟨hFj, hFjc⟩ := ftT_joint_series hρ hR F hF B hFB hB
  have hTan : AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) => ∑' α, τ α * fastMonomial Z α)
      (Metric.ball 0 (min ρ R)) := (ftT_series_analytic hρ τ hτ).mono (Metric.ball_subset_ball (min_le_left _ _))
  have hT0 : (fun Z : ComplexSpace (n + 1) => ∑' α, τ α * fastMonomial Z α) 0 = 0 := by
    simp only
    rw [ftT_series_at_zero]
    simp only [hτdef, Pi.zero_apply, ite_true]
    exact hφ0
  have hdeg : ∑ i, (Fin.append μ (fun _ : Fin 1 => m) : Fin (n + 1) → ℕ) i ≤ m + additiveFastDegree μ := by
    show additiveFastDegree (Fin.append μ (fun _ : Fin 1 => m)) ≤ m + additiveFastDegree μ
    rw [ftT_degree_append, add_comm]
  have hcomp := multiTaylorCoefficient_comp_last hmin hFj hTan hT0 (m + additiveFastDegree μ)
    (Fin.append μ (fun _ : Fin 1 => m)) hdeg
  have hfun : (fun Z : ComplexSpace (n + 1) =>
      ∑' ν, F ν (∑' α, τ α * fastMonomial Z α) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν) =
      fun Z => (fun Y : ComplexSpace (n + 1) =>
          ∑' ν, F ν (Y (Fin.last n)) * fastMonomial (fun i => Y (Fin.castAdd 1 i)) ν)
        (Fin.snoc (α := fun _ => ℂ) (fun i => Z (Fin.castSucc i))
          ((fun Z : ComplexSpace (n + 1) => ∑' α, τ α * fastMonomial Z α) Z)) := by
    funext Z
    simp only [Fin.snoc_last]
    congr 1
    funext ν
    congr 2
    funext i
    exact (Fin.snoc_castSucc (α := fun _ => ℂ) _ (fun i => Z (Fin.castSucc i)) i).symm
  rw [hfun, hcomp]
  have hP : finiteFastPolynomial (m + additiveFastDegree μ) (multiTaylorCoefficient (fun Y : ComplexSpace (n + 1) =>
        ∑' ν, F ν (Y (Fin.last n)) * fastMonomial (fun i => Y (Fin.castAdd 1 i)) ν)) =
      mixedStateTaylorPolynomial S F (m + additiveFastDegree μ) := by
    unfold mixedStateTaylorPolynomial
    congr 1
    funext ν
    have := hFjc (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))
    rw [ftT_append_init_last] at this
    exact this
  have hQ : finiteFastPolynomial (m + additiveFastDegree μ)
        (multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) => ∑' α, τ α * fastMonomial Z α)) =
      mixedFiberPolynomial S φ t (m + additiveFastDegree μ) := by
    rw [ftT_series_coeff hρ τ hτ]
    rfl
  rw [hP, hQ]
  rfl

/-! ### Library part F -/

/-- The total geometric weight `∑_μ q^{deg μ}` on `n` variables. -/
private theorem ftT_summable_geom_deg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun μ : Fin n → ℕ => q ^ additiveFastDegree μ) := by
  have h := ftT_summable_geom_prod (fun _ : Fin n => q) (fun _ => hq0) (fun _ => hq1)
  refine h.congr fun μ => ?_
  unfold additiveFastDegree
  rw [Finset.prod_pow_eq_pow_sum]

/-- Bound for a tail of the Taylor expansion of a bounded analytic function on a polydisc. -/
private theorem ftT_tail_bound {n : ℕ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hG : AnalyticOnNhd ℂ G U) {r M ρ₁ ε : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : ComplexSpace n) r ⊆ U)
    (hM : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) r, ‖G X‖ ≤ M) (hρ₁ : 0 ≤ ρ₁) (hρr : ρ₁ < r)
    (T : Set (Fin n → ℕ)) [DecidablePred (· ∈ T)] (w : ComplexSpace n) (hε : 0 ≤ ε)
    (hT : ∀ μ ∈ T, ‖fastMonomial w μ‖ ≤ ε * ρ₁ ^ additiveFastDegree μ) :
    Summable (fun μ => (if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ) ∧
    ‖∑' μ, (if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ‖ ≤
      M * ε * ∑' μ : Fin n → ℕ, (ρ₁ / r) ^ additiveFastDegree μ := by
  have hq0 : 0 ≤ ρ₁ / r := div_nonneg hρ₁ hr.le
  have hq1 : ρ₁ / r < 1 := (div_lt_one hr).2 hρr
  have hgeom := ftT_summable_geom_deg (n := n) hq0 hq1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hr.le))
  have hbound : ∀ μ, ‖(if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ‖ ≤
      M * ε * (ρ₁ / r) ^ additiveFastDegree μ := by
    intro μ
    by_cases hμ : μ ∈ T
    · rw [if_pos hμ, norm_mul]
      have hc := ftT_coeff_norm_le hG hr hball hM μ
      calc ‖multiTaylorCoefficient G μ‖ * ‖fastMonomial w μ‖
          ≤ (M * (r⁻¹) ^ additiveFastDegree μ) * (ε * ρ₁ ^ additiveFastDegree μ) :=
            mul_le_mul hc (hT μ hμ) (norm_nonneg _) (by positivity)
        _ = M * ε * (ρ₁ / r) ^ additiveFastDegree μ := by
            rw [div_pow, inv_pow]; field_simp
    · rw [if_neg hμ, zero_mul, norm_zero]
      positivity
  have hsum : Summable (fun μ => (if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ) :=
    Summable.of_norm_bounded (hgeom.mul_left (M * ε)) hbound
  refine ⟨hsum, ?_⟩
  calc ‖∑' μ, (if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ‖
      ≤ ∑' μ, ‖(if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' μ, M * ε * (ρ₁ / r) ^ additiveFastDegree μ :=
        Summable.tsum_le_tsum hbound hsum.norm (hgeom.mul_left _)
    _ = M * ε * ∑' μ : Fin n → ℕ, (ρ₁ / r) ^ additiveFastDegree μ := tsum_mul_left

/-- Splitting the Taylor expansion of an analytic function along an index set. -/
private theorem ftT_taylor_split {n : ℕ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hU : IsOpen U) (hG : AnalyticOnNhd ℂ G U) {r M : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : ComplexSpace n) r ⊆ U)
    (hM : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) r, ‖G X‖ ≤ M)
    (T : Set (Fin n → ℕ)) [DecidablePred (· ∈ T)] (w : ComplexSpace n) (hw : ‖w‖ < r) :
    G w = (∑' μ, (if μ ∈ T then 0 else multiTaylorCoefficient G μ) * fastMonomial w μ) +
      ∑' μ, (if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ := by
  have hT := ftT_polydisc_taylor hU hG hr hball hM w hw
  have hsum := hT.summable
  have hs1 : Summable (fun μ => (if μ ∈ T then 0 else multiTaylorCoefficient G μ) * fastMonomial w μ) := by
    refine Summable.of_norm_bounded hsum.norm fun μ => ?_
    by_cases hμ : μ ∈ T <;> simp [hμ] <;> positivity
  have hs2 : Summable (fun μ => (if μ ∈ T then multiTaylorCoefficient G μ else 0) * fastMonomial w μ) := by
    refine Summable.of_norm_bounded hsum.norm fun μ => ?_
    by_cases hμ : μ ∈ T <;> simp [hμ] <;> positivity
  rw [← Summable.tsum_add hs1 hs2, ← hT.tsum_eq]
  congr 1
  funext μ
  by_cases hμ : μ ∈ T <;> simp [hμ]

/-! ### Library part G -/

/-- The diagonal scaling flow with rates `λ`. -/
private def ftT_scale {m : ℕ} (lam : Fin m → ℂ) (s : ℂ) (Z : ComplexSpace m) : ComplexSpace m :=
  fun i => Complex.exp (lam i * s) * Z i

private theorem ftT_scale_add {m : ℕ} (lam : Fin m → ℂ) (s t : ℂ) (Z : ComplexSpace m) :
    ftT_scale lam s (ftT_scale lam t Z) = ftT_scale lam (s + t) Z := by
  funext i
  simp only [ftT_scale]
  rw [← mul_assoc, ← Complex.exp_add, mul_add]

private theorem ftT_scale_zero {m : ℕ} (lam : Fin m → ℂ) (Z : ComplexSpace m) : ftT_scale lam 0 Z = Z := by
  funext i; simp [ftT_scale]

private theorem ftT_scale_analytic {m : ℕ} (lam : Fin m → ℂ) (p : ℂ × ComplexSpace m) :
    AnalyticAt ℂ (fun q : ℂ × ComplexSpace m => ftT_scale lam q.1 q.2) p := by
  refine AnalyticAt.pi fun i => ?_
  simp only [ftT_scale]
  have h1 : AnalyticAt ℂ (fun q : ℂ × ComplexSpace m => Complex.exp (lam i * q.1)) p :=
    (analyticAt_const.mul analyticAt_fst).cexp
  have h2 : AnalyticAt ℂ (fun q : ℂ × ComplexSpace m => q.2 i) p :=
    ((ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ).analyticAt p.2).comp analyticAt_snd
  exact h1.mul h2

private theorem ftT_norm_scale_le {m : ℕ} (lam : Fin m → ℂ) {s : ℂ} {Λ : ℝ} (hΛ : ∀ i, ‖lam i‖ ≤ Λ)
    (Z : ComplexSpace m) : ‖ftT_scale lam s Z‖ ≤ Real.exp (Λ * ‖s‖) * ‖Z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [ftT_scale, norm_mul, Complex.norm_exp]
  apply mul_le_mul _ (norm_le_pi_norm Z i) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.2
  calc (lam i * s).re ≤ ‖lam i * s‖ := Complex.re_le_norm _
    _ = ‖lam i‖ * ‖s‖ := norm_mul _ _
    _ ≤ Λ * ‖s‖ := mul_le_mul_of_nonneg_right (hΛ i) (norm_nonneg _)

/-- Taylor coefficients of the scaling derivative: the Euler weight times the coefficients. -/
private theorem ftT_coeff_scale_deriv {m : ℕ} {ρ ρ' rs Λ : ℝ} (hρ' : 0 < ρ') (hrs : 0 < rs) (hΛ0 : 0 ≤ Λ)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (lam : Fin m → ℂ)
    (hΛ : ∀ i, ‖lam i‖ ≤ Λ) (hρρ' : Real.exp (Λ * rs) * ρ' ≤ ρ) :
    AnalyticOnNhd ℂ (fun Z => deriv (fun s => f (ftT_scale lam s Z)) 0) (Metric.ball 0 ρ') ∧
      ∀ α, multiTaylorCoefficient (fun Z => deriv (fun s => f (ftT_scale lam s Z)) 0) α =
        (∑ i, lam i * (α i : ℂ)) * multiTaylorCoefficient f α := by
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) rs, ∀ Z : ComplexSpace m, ‖Z‖ < ρ' →
      ftT_scale lam s Z ∈ Metric.ball (0 : ComplexSpace m) ρ := by
    intro s hs Z hZ
    rw [Metric.mem_ball, dist_zero_right] at hs ⊢
    calc ‖ftT_scale lam s Z‖ ≤ Real.exp (Λ * ‖s‖) * ‖Z‖ := ftT_norm_scale_le lam hΛ Z
      _ ≤ Real.exp (Λ * rs) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.le hΛ0)) (norm_nonneg _)
      _ < Real.exp (Λ * rs) * ρ' := mul_lt_mul_of_pos_left hZ (Real.exp_pos _)
      _ ≤ ρ := hρρ'
  have hF : AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace m => f (ftT_scale lam q.1 q.2))
      (Metric.ball (0 : ℂ) rs ×ˢ Metric.ball (0 : ComplexSpace m) ρ') := by
    rintro ⟨s, Z⟩ ⟨hs, hZ⟩
    have hZ' : ‖Z‖ < ρ' := by simpa [Metric.mem_ball, dist_zero_right] using hZ
    exact AnalyticAt.comp (f := fun q : ℂ × ComplexSpace m => ftT_scale lam q.1 q.2)
      (hf _ (hmem s hs Z hZ')) (ftT_scale_analytic lam (s, Z))
  obtain ⟨han, hcoef⟩ := multiTaylorCoefficient_deriv_param hrs hρ' hF
  refine ⟨han, fun α => ?_⟩
  rw [hcoef α]
  have hloc : (fun s => multiTaylorCoefficient (fun Z => f (ftT_scale lam s Z)) α) =ᶠ[𝓝 0]
      fun s => Complex.exp ((∑ i, lam i * (α i : ℂ)) * s) * multiTaylorCoefficient f α := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrs)] with s hs
    have := multiTaylorCoefficient_comp_scale hρ' hf (fun i => Complex.exp (lam i * s))
      (fun X hX => by
        have h := hmem s hs X hX
        rw [Metric.mem_ball, dist_zero_right] at h
        exact h) α
    rw [show (fun Z => f (ftT_scale lam s Z)) = fun X => f (fun i => Complex.exp (lam i * s) * X i) from rfl,
      this]
    congr 1
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun s => Complex.exp ((∑ i, lam i * (α i : ℂ)) * s) * multiTaylorCoefficient f α)
      ((∑ i, lam i * (α i : ℂ)) * multiTaylorCoefficient f α) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (∑ i, lam i * (α i : ℂ))).cexp
    have h2 := h1.mul_const (multiTaylorCoefficient f α)
    simpa using h2
  exact hd.deriv

/-! ### Library part H -/

/-- The layer vector at complex fast time `θ` of the passage with primary clock `L`: left layers
`e_j e^{-α_j θ}`, right layers `h_j e^{-α'_j (L - θ)}`. -/
private def ftW (S : MixedSpec) (L θ : ℂ) (pt : MixedCoefficientPoint S) : ComplexSpace (S.left.count + S.right.count) :=
  Fin.append (fun j => pt.1 j * Complex.exp (-((S.left.intercept j : ℚ) : ℂ) * θ))
    (fun j => pt.2.1 j * Complex.exp (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)))

/-- The mixed field as a function of the layer vector and the state. -/
private def ftG (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  S.field.value (Fin.append (Fin.append w (fun _ : Fin 1 => v)) η)

/-- A solution of the damped equation in fast time along the segment `θa → θb`, in half the state disk. -/
private def FtSegment (S : MixedSpec) (L c : ℂ) (pt : MixedCoefficientPoint S) (θa θb : ℂ) (ζ : ℝ → ℂ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ τ‖ < S.stateRadius / 2 ∧
    HasDerivWithinAt ζ ((θb - θa) * (-c * ζ τ + ftG S pt.2.2.2 (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt) (ζ τ)))
      (Icc 0 1) τ

private theorem ftW_profiles (S : MixedSpec) (h : S.damped = true) (L W t : ℂ) (pt : MixedCoefficientPoint S) :
    Fin.append (mixedComplexProfiles S.left L W t pt.1) (mixedComplexProfiles S.right L W (1 - t) pt.2.1) =
      ftW S L (L * t) pt := by
  obtain ⟨hl, hr⟩ := S.damped_rates h
  unfold ftW mixedComplexProfiles
  congr 1
  · funext j
    rw [(hl j).1]
    congr 2
    push_cast
    ring
  · funext j
    rw [(hr j).1]
    congr 2
    push_cast
    ring

/-- The first part of a segment. -/
private theorem ftSegment_restrict_left {S : MixedSpec} {L c : ℂ} {pt : MixedCoefficientPoint S} {θa θb : ℂ}
    {ζ : ℝ → ℂ} (hζ : FtSegment S L c pt θa θb ζ) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    FtSegment S L c pt θa (θa + (τ₀ : ℂ) * (θb - θa)) (fun τ => ζ (τ₀ * τ)) := by
  intro τ hτ
  have hmem : τ₀ * τ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ₀.1 hτ.1, mul_le_one₀ hτ₀.2 hτ.1 hτ.2⟩
  refine ⟨(hζ _ hmem).1, ?_⟩
  have hd := (hζ _ hmem).2
  have hmaps : MapsTo (fun τ : ℝ => τ₀ * τ) (Icc 0 1) (Icc 0 1) :=
    fun σ hσ => ⟨mul_nonneg hτ₀.1 hσ.1, mul_le_one₀ hτ₀.2 hσ.1 hσ.2⟩
  have hlin : HasDerivWithinAt (fun τ : ℝ => τ₀ * τ) τ₀ (Icc 0 1) τ := by
    simpa using (hasDerivAt_id τ).const_mul τ₀ |>.hasDerivWithinAt
  have hcomp := hd.scomp τ hlin hmaps
  convert hcomp using 1
  · rfl
  · simp only [Complex.real_smul, Complex.ofReal_mul]
    rw [show θa + (τ : ℂ) * (θa + (τ₀ : ℂ) * (θb - θa) - θa) = θa + (τ₀ : ℂ) * (τ : ℂ) * (θb - θa) by ring]
    ring

/-- The last part of a segment. -/
private theorem ftSegment_restrict_right {S : MixedSpec} {L c : ℂ} {pt : MixedCoefficientPoint S} {θa θb : ℂ}
    {ζ : ℝ → ℂ} (hζ : FtSegment S L c pt θa θb ζ) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    FtSegment S L c pt (θa + (τ₀ : ℂ) * (θb - θa)) θb (fun τ => ζ (τ₀ + (1 - τ₀) * τ)) := by
  intro τ hτ
  have hmaps : MapsTo (fun τ : ℝ => τ₀ + (1 - τ₀) * τ) (Icc 0 1) (Icc 0 1) := by
    intro σ hσ
    refine ⟨by nlinarith [hτ₀.1, hτ₀.2, hσ.1, hσ.2], by nlinarith [hτ₀.1, hτ₀.2, hσ.1, hσ.2]⟩
  have hmem := hmaps hτ
  refine ⟨(hζ _ hmem).1, ?_⟩
  have hd := (hζ _ hmem).2
  have hlin : HasDerivWithinAt (fun τ : ℝ => τ₀ + (1 - τ₀) * τ) (1 - τ₀) (Icc 0 1) τ := by
    have := ((hasDerivAt_id τ).const_mul (1 - τ₀)).const_add τ₀
    simpa using this.hasDerivWithinAt
  have hcomp := hd.scomp τ hlin hmaps
  convert hcomp using 1
  · rfl
  · simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [show θa + (τ₀ : ℂ) * (θb - θa) + (τ : ℂ) * (θb - (θa + (τ₀ : ℂ) * (θb - θa))) =
      θa + ((τ₀ : ℂ) + (1 - (τ₀ : ℂ)) * (τ : ℂ)) * (θb - θa) by ring]
    ring

/-! ### Library part I -/

private theorem ftT_append_split {l r : ℕ} (w : ComplexSpace (l + r)) :
    Fin.append (fun i => w (Fin.castAdd r i)) (fun i => w (Fin.natAdd l i)) = w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- The field coefficients of the charts are the Taylor coefficients of the field in the layer variables. -/
private theorem ftG_mixedChartField (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S) (v : ℂ) :
    mixedChartField S η μ v = multiTaylorCoefficient (fun w => ftG S η w v) μ := by
  unfold mixedChartField profileTaylorCoefficient multiTaylorCoefficient ftG
  congr 2
  funext X
  congr 1
  have h0 : (Fin.append X (0 : ComplexSpace 0) : ComplexSpace (S.left.count + S.right.count + 0)) = X := by
    funext j
    exact Fin.append_left X (0 : ComplexSpace 0) j
  rw [h0]
  beta_reduce
  rw [ftT_append_split]

/-- The field argument of a layer vector, a state and an ordinary parameter. -/
private theorem ftG_arg_mem (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < S.profileRadius) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) :
    Fin.append (Fin.append w (fun _ : Fin 1 => v)) η ∈ S.field.domain := by
  have hE : ‖(fun i => w (Fin.castAdd S.right.count i) : ComplexSpace S.left.count)‖ < S.profileRadius :=
    lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => norm_le_pi_norm w _) hw
  have hH : ‖(fun i => w (Fin.natAdd S.left.count i) : ComplexSpace S.right.count)‖ < S.profileRadius :=
    lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => norm_le_pi_norm w _) hw
  have hz : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    rw [S.damped_center h]; simpa using hv
  have := S.larger_room _ _ v η hE hH hz hη
  rwa [ftT_append_split] at this

/-- The field as a function of `n + 1` variables (layers, then the state). -/
private def ftGZ (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (Z : ComplexSpace (S.left.count + S.right.count + 1)) : ℂ :=
  ftG S η (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))

private theorem ftGZ_analytic (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    AnalyticOnNhd ℂ (ftGZ S η) (Metric.ball 0 (min S.profileRadius S.stateRadius)) := by
  intro Z hZ
  rw [Metric.mem_ball, dist_zero_right] at hZ
  have hw : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius :=
    lt_of_le_of_lt (ftT_norm_init_le Z) (lt_of_lt_of_le hZ (min_le_left _ _))
  have hv : ‖Z (Fin.last _)‖ < S.stateRadius :=
    lt_of_le_of_lt (norm_le_pi_norm Z _) (lt_of_lt_of_le hZ (min_le_right _ _))
  have hmem := ftG_arg_mem S h hη hw hv
  have hlin : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (Fin.append (Fin.append (fun i => Z (Fin.castAdd 1 i)) (fun _ : Fin 1 => Z (Fin.last _))) η :
        ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension))) Z := by
    have hZsplit : ∀ Y : ComplexSpace (S.left.count + S.right.count + 1),
        (Fin.append (fun i => Y (Fin.castAdd 1 i)) (fun _ : Fin 1 => Y (Fin.last _)) :
          ComplexSpace (S.left.count + S.right.count + 1)) = Y := by
      intro Y
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right]
        have : j = 0 := Subsingleton.elim _ _
        subst this
        rfl
    simp only [hZsplit]
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (S.left.count + S.right.count + 1) => ℂ)
        j).analyticAt Z
    · simp only [Fin.append_right]
      exact analyticAt_const
  exact AnalyticAt.comp (f := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (Fin.append (Fin.append (fun i => Z (Fin.castAdd 1 i)) (fun _ : Fin 1 => Z (Fin.last _))) η :
        ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension))) (S.field.analytic _ hmem) hlin

/-! ### Library part J -/

private theorem ftT_snoc_affine {n : ℕ} (v : ℂ) (Y : ComplexSpace n) :
    (Fin.snoc Y v : ComplexSpace (n + 1)) = ftT_snocCLM n Y + v • Pi.single (Fin.last n) (1 : ℂ) := by
  rw [ftT_snocCLM_apply, ftT_snoc_add_last]

private theorem ftT_snoc_hasFDerivAt {n : ℕ} (v : ℂ) (X : ComplexSpace n) :
    HasFDerivAt (fun Y : ComplexSpace n => (Fin.snoc Y v : ComplexSpace (n + 1))) (ftT_snocCLM n) X := by
  have : (fun Y : ComplexSpace n => (Fin.snoc Y v : ComplexSpace (n + 1))) =
      fun Y => ftT_snocCLM n Y + v • Pi.single (Fin.last n) (1 : ℂ) := funext (ftT_snoc_affine v)
  rw [this]
  exact (ftT_snocCLM n).hasFDerivAt.add_const _

private theorem ftT_snoc_continuous {n : ℕ} (v : ℂ) :
    Continuous (fun Y : ComplexSpace n => (Fin.snoc Y v : ComplexSpace (n + 1))) := by
  have : (fun Y : ComplexSpace n => (Fin.snoc Y v : ComplexSpace (n + 1))) =
      fun Y => ftT_snocCLM n Y + v • Pi.single (Fin.last n) (1 : ℂ) := funext (ftT_snoc_affine v)
  rw [this]
  exact (ftT_snocCLM n).continuous.add continuous_const

/-- Jets along the slice `last = v`. -/
private theorem ftT_slice_jet_at {n : ℕ} {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (v : ℂ) (w : List (Fin n)) :
    ∀ X : ComplexSpace n, Fin.snoc X v ∈ U →
      complexProfileJet w (fun Y => f (Fin.snoc Y v)) X =
        complexProfileJet (List.map Fin.castSucc w) f (Fin.snoc X v) := by
  induction w with
  | nil => intro X _; rfl
  | cons i w ih =>
      intro X hX
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, List.map_cons,
        Hilbert16.AdditivePrimitives.complexProfileJet_cons, Hilbert16.AdditivePrimitives.coordDeriv,
        Hilbert16.AdditivePrimitives.coordDeriv]
      have hnear : {Y : ComplexSpace n | Fin.snoc Y v ∈ U} ∈ 𝓝 X :=
        (ftT_snoc_continuous v).continuousAt.preimage_mem_nhds (hU.mem_nhds hX)
      have hfun : complexProfileJet w (fun Y => f (Fin.snoc Y v)) =ᶠ[𝓝 X]
          (fun Y => complexProfileJet (List.map Fin.castSucc w) f (Fin.snoc Y v)) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [hfun.fderiv_eq]
      have hJ : DifferentiableAt ℂ (complexProfileJet (List.map Fin.castSucc w) f) (Fin.snoc X v) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf _ _ hX).differentiableAt
      have hcomp := hJ.hasFDerivAt.comp X (ftT_snoc_hasFDerivAt v X)
      rw [show (fun Y => complexProfileJet (List.map Fin.castSucc w) f (Fin.snoc Y v)) =
          (complexProfileJet (List.map Fin.castSucc w) f) ∘ (fun Y : ComplexSpace n =>
            (Fin.snoc Y v : ComplexSpace (n + 1))) from rfl, hcomp.fderiv,
        ContinuousLinearMap.comp_apply, ftT_snocCLM_single]

/-- Taylor coefficients in the first `n` variables, as functions of the last variable. -/
private theorem ftT_param_coeff {n : ℕ} {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (μ : Fin n → ℕ) (v : ℂ)
    (hv : (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1)) ∈ U) :
    multiTaylorCoefficient (fun w => f (Fin.snoc w v)) μ =
      complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (μ i) i) |>.map Fin.castSucc) f
        (Fin.snoc (0 : ComplexSpace n) v) / ∏ i, ((μ i).factorial : ℂ) := by
  unfold multiTaylorCoefficient
  rw [ftT_slice_jet_at hf hU v _ 0 hv]

private theorem ftT_param_coeff_analytic {n : ℕ} {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (μ : Fin n → ℕ) :
    AnalyticOnNhd ℂ (fun v => multiTaylorCoefficient (fun w => f (Fin.snoc w v)) μ)
      {v | (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1)) ∈ U} := by
  intro v hv
  have hopen : IsOpen {v : ℂ | (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1)) ∈ U} := by
    have hc : Continuous (fun v : ℂ => (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1))) := by
      have : (fun v : ℂ => (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1))) =
          fun v => ftT_snocCLM n 0 + v • Pi.single (Fin.last n) (1 : ℂ) :=
        funext fun v => ftT_snoc_affine v 0
      rw [this]
      fun_prop
    exact hU.preimage hc
  have hEq : (fun v => multiTaylorCoefficient (fun w => f (Fin.snoc w v)) μ) =ᶠ[𝓝 v]
      fun v => complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (μ i) i) |>.map Fin.castSucc) f
        (Fin.snoc (0 : ComplexSpace n) v) / ∏ i, ((μ i).factorial : ℂ) := by
    filter_upwards [hopen.mem_nhds hv] with u hu
    exact ftT_param_coeff hf hU μ u hu
  refine AnalyticAt.congr ?_ hEq.symm
  have hJ := Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
    ((List.finRange n).flatMap (fun i => List.replicate (μ i) i) |>.map Fin.castSucc) _ hv
  have hmap : AnalyticAt ℂ (fun v : ℂ => (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1))) v := by
    have : (fun v : ℂ => (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1))) =
        fun v => ftT_snocCLM n 0 + v • Pi.single (Fin.last n) (1 : ℂ) :=
      funext fun v => ftT_snoc_affine v 0
    rw [this]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (AnalyticAt.comp (f := fun v : ℂ => (Fin.snoc (0 : ComplexSpace n) v : ComplexSpace (n + 1)))
    hJ hmap).div_const

/-- The field coefficients are analytic in the state. -/
private theorem ftT_mixedChartField_analytic (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (μ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (fun v => mixedChartField S η μ v) (Metric.ball 0 (min S.profileRadius S.stateRadius)) := by
  have hU := ftGZ_analytic S h hη
  have hfun : (fun v => mixedChartField S η μ v) =
      fun v => multiTaylorCoefficient (fun w => ftGZ S η (Fin.snoc w v)) μ := by
    funext v
    rw [ftG_mixedChartField]
    congr 1
    funext w
    simp only [ftGZ, Fin.snoc_last]
    congr 1
    funext i
    exact (Fin.snoc_castSucc (α := fun _ => ℂ) v w i).symm
  rw [hfun]
  refine (ftT_param_coeff_analytic hU Metric.isOpen_ball μ).mono ?_
  intro v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  show (Fin.snoc (0 : ComplexSpace _) v : ComplexSpace _) ∈ Metric.ball 0 _
  rw [Metric.mem_ball, dist_zero_right]
  rw [pi_norm_lt_iff (lt_of_le_of_lt (norm_nonneg v) hv)]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [Fin.snoc_last] using hv
  · simpa [Fin.snoc_castSucc] using lt_of_le_of_lt (norm_nonneg v) hv

/-- The field is analytic in the layers and the state on the product of the profile and state discs. -/
private theorem ftGZ_analytic' (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    AnalyticOnNhd ℂ (ftGZ S η) {Z | ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ <
      S.profileRadius ∧ ‖Z (Fin.last _)‖ < S.stateRadius} := by
  intro Z hZ
  have hmem := ftG_arg_mem S h hη hZ.1 hZ.2
  have hlin : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (Fin.append (Fin.append (fun i => Z (Fin.castAdd 1 i)) (fun _ : Fin 1 => Z (Fin.last _))) η :
        ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension))) Z := by
    have hZsplit : ∀ Y : ComplexSpace (S.left.count + S.right.count + 1),
        (Fin.append (fun i => Y (Fin.castAdd 1 i)) (fun _ : Fin 1 => Y (Fin.last _)) :
          ComplexSpace (S.left.count + S.right.count + 1)) = Y := by
      intro Y
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right]
        have : j = 0 := Subsingleton.elim _ _
        subst this
        rfl
    simp only [hZsplit]
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (S.left.count + S.right.count + 1) => ℂ)
        j).analyticAt Z
    · simp only [Fin.append_right]
      exact analyticAt_const
  exact AnalyticAt.comp (f := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (Fin.append (Fin.append (fun i => Z (Fin.castAdd 1 i)) (fun _ : Fin 1 => Z (Fin.last _))) η :
        ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension))) (S.field.analytic _ hmem) hlin

private theorem ftG_analytic_w (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ} (hv : ‖v‖ < S.stateRadius) :
    AnalyticOnNhd ℂ (fun w => ftG S η w v) (Metric.ball 0 S.profileRadius) := by
  intro w hw
  have hw' : ‖w‖ < S.profileRadius := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hZ : (Fin.snoc w v : ComplexSpace (S.left.count + S.right.count + 1)) ∈
      {Z : ComplexSpace (S.left.count + S.right.count + 1) |
        ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius ∧
          ‖Z (Fin.last _)‖ < S.stateRadius} := by
    refine ⟨?_, by simpa [Fin.snoc_last] using hv⟩
    have : (fun i => (Fin.snoc w v : ComplexSpace (S.left.count + S.right.count + 1)) (Fin.castAdd 1 i)) = w :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) v w i
    rw [this]; exact hw'
  have h1 := ftGZ_analytic' S h hη _ hZ
  have h2 : AnalyticAt ℂ (fun w : ComplexSpace (S.left.count + S.right.count) =>
      (Fin.snoc w v : ComplexSpace (S.left.count + S.right.count + 1))) w := by
    have : (fun w : ComplexSpace (S.left.count + S.right.count) =>
        (Fin.snoc w v : ComplexSpace (S.left.count + S.right.count + 1))) =
        fun Y => ftT_snocCLM _ Y + v • Pi.single (Fin.last _) (1 : ℂ) := funext (ftT_snoc_affine v)
    rw [this]
    exact ((ftT_snocCLM _).analyticAt w).add analyticAt_const
  have h3 := AnalyticAt.comp (f := fun w : ComplexSpace (S.left.count + S.right.count) =>
      (Fin.snoc w v : ComplexSpace (S.left.count + S.right.count + 1))) h1 h2
  refine h3.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, ftGZ, Fin.snoc_last]
  congr 1
  funext i
  exact Fin.snoc_castSucc (α := fun _ => ℂ) v y i

/-- Cauchy bound of the field coefficients on the half profile polydisc. -/
private theorem ftT_mixedChartField_bound (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ} (hv : ‖v‖ < S.stateRadius)
    (μ : MixedFastIndex S) :
    ‖mixedChartField S η μ v‖ ≤ S.field.bound * ((S.profileRadius / 2)⁻¹) ^ additiveFastDegree μ := by
  rw [ftG_mixedChartField]
  have hpr := S.profileRadius_positive
  exact ftT_coeff_norm_le (ftG_analytic_w S h hη hv) (by positivity)
    (Metric.closedBall_subset_ball (by linarith)) (fun X hX => by
      have hX' : ‖X‖ < S.profileRadius := by
        have := Metric.mem_closedBall.mp hX
        rw [dist_zero_right] at this
        linarith
      exact S.field.bounded _ (ftG_arg_mem S h hη hX' hv)) μ

/-- The field at a layer vector is the sum of its layer Taylor series. -/
private theorem ftT_field_series (S : MixedSpec) (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ} (hv : ‖v‖ < S.stateRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < S.profileRadius / 2) :
    ftG S η w v = ∑' ν, mixedChartField S η ν v * fastMonomial w ν := by
  have hpr := S.profileRadius_positive
  have hT := ftT_polydisc_taylor Metric.isOpen_ball (ftG_analytic_w S h hη hv) (r := S.profileRadius / 2)
    (by positivity) (Metric.closedBall_subset_ball (by linarith)) (fun X hX => by
      have hX' : ‖X‖ < S.profileRadius := by
        have := Metric.mem_closedBall.mp hX
        rw [dist_zero_right] at this
        linarith
      exact S.field.bounded _ (ftG_arg_mem S h hη hX' hv)) w hw
  rw [← hT.tsum_eq]
  congr 1
  funext ν
  rw [ftG_mixedChartField]

/-- The graph equation as an identity of Taylor coefficients of the composite `w ↦ g(w, φ(w))`. -/
private theorem ftT_graph_identity (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) (μ : MixedFastIndex S)
    (hμ : mixedChartLeftCharge S μ < Nc) :
    ((mixedChartImbalance S μ : ℂ) + x.1) * (Φ.chart Nc M hN hM).graph μ x =
      multiTaylorCoefficient (fun w => ftG S x.2.2 w
        (∑' κ, (Φ.chart Nc M hN hM).graph κ x * fastMonomial w κ)) μ := by
  set χ := Φ.chart Nc M hN hM
  rw [χ.graph_equation μ x hx hμ]
  have hpr := S.profileRadius_positive
  have hsr := S.stateRadius_positive
  have ha := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsi := Φ.state_inside
  set ρ : ℝ := 4 * Φ.amplitude with hρdef
  have hρ : 0 < ρ := by positivity
  -- the graph series
  have hφ : Summable (fun κ => ‖χ.graph κ x‖ * ρ ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul_of_nonneg_right (χ.graph_bound κ x hx) (by positivity)) χ.graph_summable
  have hφsmall : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ ≤ ρ →
      ‖∑' κ, χ.graph κ x * fastMonomial w κ‖ < S.stateRadius := by
    intro w hw
    have hs := ftT_series_summable hρ.le _ hφ hw
    calc ‖∑' κ, χ.graph κ x * fastMonomial w κ‖ ≤ ∑' κ, ‖χ.graph κ x * fastMonomial w κ‖ :=
          norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' κ, χ.graphMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ := by
          refine Summable.tsum_le_tsum (fun κ => ?_) hs.norm χ.graph_summable
          rw [norm_mul]
          exact mul_le_mul (χ.graph_bound κ x hx) (ftT_norm_fastMonomial_le hρ.le w hw κ) (norm_nonneg _)
            (χ.majorants_nonnegative κ).1
      _ < Φ.stateRadius / 16 := χ.graph_small
      _ < S.stateRadius := by linarith
  -- replace the composite by its series form near the origin
  have hρ2 : ρ < S.profileRadius / 2 := by rw [hρdef]; linarith
  have hcongr : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ftG S x.2.2 w (∑' κ, χ.graph κ x * fastMonomial w κ) =
        ∑' ν, mixedChartField S x.2.2 ν (∑' κ, χ.graph κ x * fastMonomial w κ) * fastMonomial w ν := by
    intro w hw
    exact ftT_field_series S h hη (hφsmall w hw.le) (lt_trans hw hρ2)
  rw [multiTaylorCoefficient_congr hρ hcongr]
  -- the composition rule
  have hR : 0 < min S.profileRadius S.stateRadius := lt_min hpr hsr
  have hgeom : Summable (fun ν : MixedFastIndex S =>
      S.field.bound * ((S.profileRadius / 2)⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    have hq0 : 0 ≤ ρ / (S.profileRadius / 2) := by positivity
    have hq1 : ρ / (S.profileRadius / 2) < 1 := (div_lt_one (by positivity)).2 hρ2
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) hq0 hq1).mul_left S.field.bound).congr
      fun ν => ?_
    rw [div_pow, inv_pow, div_eq_mul_inv]; ring
  symm
  exact ftT_mixedStateComposition S hρ hR (mixedChartField S x.2.2)
    (fun ν => (ftT_mixedChartField_analytic S h hη ν).differentiableOn)
    (fun ν => S.field.bound * ((S.profileRadius / 2)⁻¹) ^ additiveFastDegree ν)
    (fun ν v hv => ftT_mixedChartField_bound S h hη (by
      have := Metric.mem_ball.mp hv
      rw [dist_zero_right] at this
      exact lt_of_lt_of_le this (min_le_right _ _)) ν)
    hgeom (fun κ => χ.graph κ x) hφ (χ.graph_zero x) μ

/-! ### Library part K -/

/-- The product region `‖w‖ < ρ, |v| < R` in `n + 1` variables. -/
private def ftT_prodRegion (n : ℕ) (ρ R : ℝ) : Set (ComplexSpace (n + 1)) :=
  {Z | ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace n)‖ < ρ ∧ ‖Z (Fin.last n)‖ < R}

private theorem ftT_prodRegion_open (n : ℕ) (ρ R : ℝ) : IsOpen (ftT_prodRegion n ρ R) := by
  have h1 : Continuous (fun Z : ComplexSpace (n + 1) => (fun i => Z (Fin.castAdd 1 i) : ComplexSpace n)) :=
    (ftT_initCLM n).continuous
  have h2 : Continuous (fun Z : ComplexSpace (n + 1) => Z (Fin.last n)) := continuous_apply _
  exact (isOpen_lt (continuous_norm.comp h1) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

/-- A fast series with analytic scalar coefficients is analytic on the product region. -/
private theorem ftT_joint_series_prod {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (b : (Fin n → ℕ) → ℂ → ℂ)
    (hb : ∀ μ, DifferentiableOn ℂ (b μ) (Metric.ball 0 R)) (B : (Fin n → ℕ) → ℝ)
    (hbB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖b μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) =>
        ∑' μ, b μ (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
        (ftT_prodRegion n ρ R) := by
  have hB0 : ∀ μ, 0 ≤ B μ := fun μ => (norm_nonneg _).trans (hbB μ 0 (Metric.mem_ball_self hR))
  refine ftT_analytic_tsum (ftT_prodRegion_open n ρ R) (fun μ Z hZ => ?_) hB ?_
  · have hlast : Z (Fin.last n) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact hZ.2
    have h1 : AnalyticAt ℂ (b μ) (Z (Fin.last n)) :=
      (hb μ).analyticAt (Metric.isOpen_ball.mem_nhds hlast)
    have hproj : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => Z (Fin.last n)) Z :=
      (ContinuousLinearMap.proj (Fin.last n) : ComplexSpace (n + 1) →L[ℂ] ℂ).analyticAt Z
    have h2 : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => b μ (Z (Fin.last n))) Z :=
      AnalyticAt.comp (f := fun Z : ComplexSpace (n + 1) => Z (Fin.last n)) h1 hproj
    have h3 : AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) Z :=
      (ftT_monomial_analytic μ _ (Set.mem_univ _)).comp ((ftT_initCLM n).analyticAt Z)
    exact h2.mul h3
  · intro μ Z hZ
    rw [norm_mul]
    exact mul_le_mul (hbB μ _ (by rw [Metric.mem_ball, dist_zero_right]; exact hZ.2))
      (ftT_norm_fastMonomial_le hρ.le _ hZ.1.le μ) (norm_nonneg _) (hB0 μ)

/-- A bounded analytic function on a neighbourhood of a closed polydisc is the sum of its Taylor series inside. -/
private theorem ftT_taylor_of_analytic {n : ℕ} {f : ComplexSpace n → ℂ} {ρ : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) {w : ComplexSpace n} (hw : ‖w‖ < ρ) :
    HasSum (fun α => multiTaylorCoefficient f α * fastMonomial w α) (f w) := by
  set r : ℝ := (‖w‖ + ρ) / 2 with hrdef
  have hr : 0 < r := by have := norm_nonneg w; rw [hrdef]; linarith
  have hwr : ‖w‖ < r := by rw [hrdef]; linarith
  have hrρ : r < ρ := by rw [hrdef]; linarith
  have hsub : Metric.closedBall (0 : ComplexSpace n) r ⊆ Metric.ball 0 ρ := Metric.closedBall_subset_ball hrρ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace n) r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  exact ftT_polydisc_taylor Metric.isOpen_ball hf hr hsub hM w hwr

/-- Termwise state derivative of a fast series with analytic coefficients. -/
private theorem ftT_series_deriv_v {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (b : (Fin n → ℕ) → ℂ → ℂ)
    (hb : ∀ μ, DifferentiableOn ℂ (b μ) (Metric.ball 0 R)) (B : (Fin n → ℕ) → ℝ)
    (hbB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖b μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ)) {w : ComplexSpace n} (hw : ‖w‖ < ρ)
    {v : ℂ} (hv : ‖v‖ < R) :
    HasDerivAt (fun v' => ∑' μ, b μ v' * fastMonomial w μ) (∑' μ, deriv (b μ) v * fastMonomial w μ) v := by
  have hjoint := ftT_joint_series_prod hρ hR b hb B hbB hB
  -- the function of `(s, Z)`
  let F : ℂ × ComplexSpace n → ℂ := fun q => ∑' μ, b μ q.1 * fastMonomial q.2 μ
  set r : ℝ := (R - ‖v‖) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hballv : Metric.ball v r ⊆ Metric.ball (0 : ℂ) R := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hs
    calc ‖s‖ ≤ ‖s - v‖ + ‖v‖ := by
          have := norm_add_le (s - v) v; simpa using this
      _ < r + ‖v‖ := by linarith
      _ ≤ R := by rw [hrdef]; linarith
  have hF : AnalyticOnNhd ℂ F (Metric.ball v r ×ˢ Metric.ball (0 : ComplexSpace n) ρ) := by
    rintro ⟨s, Z⟩ ⟨hs, hZ⟩
    have hmem : (Fin.snoc Z s : ComplexSpace (n + 1)) ∈ ftT_prodRegion n ρ R := by
      refine ⟨?_, ?_⟩
      · have : (fun i => (Fin.snoc Z s : ComplexSpace (n + 1)) (Fin.castAdd 1 i)) = Z :=
          funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) s Z i
        rw [this]; simpa [Metric.mem_ball, dist_zero_right] using hZ
      · simpa [Fin.snoc_last, Metric.mem_ball, dist_zero_right] using hballv hs
    have h1 := hjoint _ hmem
    have h2 : AnalyticAt ℂ (fun q : ℂ × ComplexSpace n => (Fin.snoc q.2 q.1 : ComplexSpace (n + 1))) (s, Z) := by
      have : (fun q : ℂ × ComplexSpace n => (Fin.snoc q.2 q.1 : ComplexSpace (n + 1))) =
          fun q => ftT_snocCLM n q.2 + q.1 • Pi.single (Fin.last n) (1 : ℂ) := by
        funext q; exact ftT_snoc_affine q.1 q.2
      rw [this]
      exact (((ftT_snocCLM n).analyticAt Z).comp analyticAt_snd).add (analyticAt_fst.smul analyticAt_const)
    have h3 := AnalyticAt.comp (f := fun q : ℂ × ComplexSpace n => (Fin.snoc q.2 q.1 : ComplexSpace (n + 1))) h1 h2
    refine h3.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, Fin.snoc_last, F]
    congr 1
    funext μ
    congr 2
    funext i
    exact Fin.snoc_castSucc (α := fun _ => ℂ) q.1 q.2 i
  obtain ⟨hDan, hDc⟩ := multiTaylorCoefficient_deriv_param hr hρ hF
  -- coefficients of the derivative
  have hcoef : ∀ α, multiTaylorCoefficient (fun Z => deriv (fun s => F (s, Z)) v) α = deriv (b α) v := by
    intro α
    rw [hDc α]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hs
    have hsR := hballv hs
    have hBs : Summable (fun μ => ‖b μ s‖ * ρ ^ additiveFastDegree μ) :=
      Summable.of_nonneg_of_le (fun μ => by positivity)
        (fun μ => mul_le_mul_of_nonneg_right (hbB μ s hsR) (by positivity)) hB
    exact congrFun (ftT_series_coeff hρ (fun μ => b μ s) hBs) α
  -- the derivative function is the sum of its Taylor series
  have hT := ftT_taylor_of_analytic hDan hw
  simp only [hcoef] at hT
  -- differentiability in the state
  have hdiff : DifferentiableAt ℂ (fun s => F (s, w)) v := by
    have hmem : (v, w) ∈ Metric.ball v r ×ˢ Metric.ball (0 : ComplexSpace n) ρ :=
      ⟨Metric.mem_ball_self hr, by simpa [Metric.mem_ball, dist_zero_right] using hw⟩
    have := (hF _ hmem).differentiableAt
    exact this.comp v ((hasDerivAt_id v).prodMk (hasDerivAt_const v w)).differentiableAt
  have hd := hdiff.hasDerivAt
  rw [hT.tsum_eq.symm] at hd
  exact hd

/-- Termwise scaling derivative of a power series. -/
private theorem ftT_series_scale_deriv {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : (Fin n → ℕ) → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) (lam : Fin n → ℂ)
    {w : ComplexSpace n} (hw : ‖w‖ < ρ) :
    HasDerivAt (fun s => ∑' α, a α * fastMonomial (ftT_scale lam s w) α)
      (∑' α, (∑ i, lam i * (α i : ℂ)) * a α * fastMonomial w α) 0 := by
  set f : ComplexSpace n → ℂ := fun Z => ∑' α, a α * fastMonomial Z α with hfdef
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := ftT_series_analytic hρ a ha
  set Λ : ℝ := ∑ i, ‖lam i‖ with hΛdef
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hΛ : ∀ i, ‖lam i‖ ≤ Λ := fun i =>
    Finset.single_le_sum (f := fun i => ‖lam i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  set ρ' : ℝ := (‖w‖ + ρ) / 2 with hρ'def
  have hwρ' : ‖w‖ < ρ' := by rw [hρ'def]; linarith
  have hρ'ρ : ρ' < ρ := by rw [hρ'def]; linarith
  have hρ'pos : 0 < ρ' := lt_of_le_of_lt (norm_nonneg w) hwρ'
  -- a small time radius with `exp (Λ rs) ρ' ≤ ρ`
  set rs : ℝ := Real.log (ρ / ρ') / (Λ + 1) with hrsdef
  have hlog : 0 < Real.log (ρ / ρ') := Real.log_pos ((one_lt_div hρ'pos).2 hρ'ρ)
  have hrs : 0 < rs := by rw [hrsdef]; positivity
  have hexp : Real.exp (Λ * rs) * ρ' ≤ ρ := by
    have h1 : Λ * rs ≤ Real.log (ρ / ρ') := by
      rw [hrsdef, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    calc Real.exp (Λ * rs) * ρ' ≤ Real.exp (Real.log (ρ / ρ')) * ρ' :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) hρ'pos.le
      _ = ρ := by rw [Real.exp_log (div_pos hρ hρ'pos)]; field_simp
  obtain ⟨hDan, hDc⟩ := ftT_coeff_scale_deriv hρ'pos hrs hΛ0 hf lam hΛ hexp
  have hcoefa : multiTaylorCoefficient f = a := ftT_series_coeff hρ a ha
  have hcoef : ∀ α, multiTaylorCoefficient (fun Z => deriv (fun s => f (ftT_scale lam s Z)) 0) α =
      (∑ i, lam i * (α i : ℂ)) * a α := fun α => by rw [hDc, hcoefa]
  have hT := ftT_taylor_of_analytic hDan hwρ'
  simp only [hcoef] at hT
  -- differentiability in the time
  have hdiff : DifferentiableAt ℂ (fun s => f (ftT_scale lam s w)) 0 := by
    have hmem : ftT_scale lam 0 w ∈ Metric.ball (0 : ComplexSpace n) ρ := by
      rw [ftT_scale_zero, Metric.mem_ball, dist_zero_right]; exact hw
    have h1 := (hf _ hmem).differentiableAt
    have h2' : AnalyticAt ℂ (fun s : ℂ => ((s, w) : ℂ × ComplexSpace n)) 0 := analyticAt_id.prod analyticAt_const
    have h2 : DifferentiableAt ℂ (fun s : ℂ => ftT_scale lam s w) 0 :=
      (AnalyticAt.comp (f := fun s : ℂ => ((s, w) : ℂ × ComplexSpace n)) (ftT_scale_analytic lam (0, w)) h2').differentiableAt
    exact h1.comp (0 : ℂ) h2
  have hd := hdiff.hasDerivAt
  rw [show deriv (fun s => f (ftT_scale lam s w)) 0 = ∑' α, (∑ i, lam i * (α i : ℂ)) * a α * fastMonomial w α
    from hT.tsum_eq.symm] at hd
  exact hd

/-- The fast-time layer vector is the scaling flow of its value at time zero. -/
private theorem ftW_scale (S : MixedSpec) (L θ s : ℂ) (pt : MixedCoefficientPoint S) :
    ftW S L (θ + s) pt = ftT_scale (Fin.append (fun j => -((S.left.intercept j : ℚ) : ℂ))
      (fun j => ((S.right.intercept j : ℚ) : ℂ))) s (ftW S L θ pt) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [ftW, ftT_scale, Fin.append_left]
    rw [← mul_assoc, mul_comm (Complex.exp _) (pt.1 j), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  · simp only [ftW, ftT_scale, Fin.append_right]
    rw [← mul_assoc, mul_comm (Complex.exp _) (pt.2.1 j), mul_assoc, ← Complex.exp_add]
    congr 2; ring

/-- The input unit of the charts is the exponential of the input logarithm, as functions of the layers. -/
private theorem ftT_inputUnit_eval {N M : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N M amp sr pr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    (hamp : 0 < amp) {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < 4 * amp) :
    HasSum (fun μ => mixedInputUnit χ.inputLog x v μ * fastMonomial w μ)
      (Complex.exp (∑' μ, χ.inputLog μ (x, v) * fastMonomial w μ)) := by
  have hρ : 0 < 4 * amp := by positivity
  have ha : Summable (fun μ => ‖χ.inputLog μ (x, v)‖ * (4 * amp) ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun μ => by positivity)
      (fun μ => mul_le_mul_of_nonneg_right (χ.input_bound μ x v hx hv) (by positivity)) χ.input_summable
  have hcoef : ∀ μ, mixedInputUnit χ.inputLog x v μ =
      multiTaylorCoefficient (fun w : ComplexSpace (S.left.count + S.right.count) =>
        Complex.exp (∑' κ, χ.inputLog κ (x, v) * fastMonomial w κ)) μ := by
    intro μ
    unfold mixedInputUnit
    symm
    exact ftT_coefficientAnalytic hρ one_pos Complex.exp (fun κ => χ.inputLog κ (x, v))
      (Complex.differentiable_exp.differentiableOn) (M := Real.exp (‖χ.inputLog 0 (x, v)‖ + 1))
      (fun z hz => by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        have hz' : ‖z - χ.inputLog 0 (x, v)‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc z.re ≤ ‖z‖ := Complex.re_le_norm z
          _ ≤ ‖z - χ.inputLog 0 (x, v)‖ + ‖χ.inputLog 0 (x, v)‖ := by
              have := norm_add_le (z - χ.inputLog 0 (x, v)) (χ.inputLog 0 (x, v))
              simpa using this
          _ ≤ ‖χ.inputLog 0 (x, v)‖ + 1 := by linarith) ha μ
  have han : AnalyticOnNhd ℂ (fun w : ComplexSpace (S.left.count + S.right.count) =>
      Complex.exp (∑' κ, χ.inputLog κ (x, v) * fastMonomial w κ)) (Metric.ball 0 (4 * amp)) :=
    fun w hw => (ftT_series_analytic hρ _ ha w hw).cexp
  have hT := ftT_taylor_of_analytic han hw
  simp only [← hcoef] at hT
  exact hT

/-! ### Library part L -/

/-- Cauchy's estimate for the derivative inside a disc about the origin. -/
private theorem ftT_deriv_bound {b : ℂ → ℂ} {R B : ℝ} (hb : DifferentiableOn ℂ b (Metric.ball 0 R))
    (hbB : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖b z‖ ≤ B) {v : ℂ} (hv : ‖v‖ < R) :
    ‖deriv b v‖ ≤ B / ((R - ‖v‖) / 2) := by
  set r : ℝ := (R - ‖v‖) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hsub : Metric.closedBall v r ⊆ Metric.ball (0 : ℂ) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by have := norm_add_le (z - v) v; simpa using this
      _ ≤ r + ‖v‖ := by linarith
      _ < R := by rw [hrdef]; linarith
  have hdc : DiffContOnCl ℂ b (Metric.ball v r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball v hr.ne']
    exact hb.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
    (fun z hz => hbB z (hsub (Metric.sphere_subset_closedBall hz)))

/-- The state derivative of a field coefficient is the Taylor coefficient of the state derivative of the field. -/
private theorem ftT_deriv_field_coeff (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ} (hv : ‖v‖ < S.stateRadius)
    (μ : MixedFastIndex S) :
    deriv (mixedChartField S η μ) v =
      multiTaylorCoefficient (fun w => deriv (fun z => ftG S η w z) v) μ := by
  set r : ℝ := (S.stateRadius - ‖v‖) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hpr := S.profileRadius_positive
  have hF : AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace (S.left.count + S.right.count) => ftG S η q.2 q.1)
      (Metric.ball v r ×ˢ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) S.profileRadius) := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    have hs' : ‖s‖ < S.stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      calc ‖s‖ ≤ ‖s - v‖ + ‖v‖ := by have := norm_add_le (s - v) v; simpa using this
        _ < r + ‖v‖ := by linarith
        _ ≤ S.stateRadius := by rw [hrdef]; linarith
    have hw' : ‖w‖ < S.profileRadius := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hmem : (Fin.snoc w s : ComplexSpace (S.left.count + S.right.count + 1)) ∈
        {Z : ComplexSpace (S.left.count + S.right.count + 1) |
          ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius ∧
            ‖Z (Fin.last _)‖ < S.stateRadius} := by
      refine ⟨?_, by simpa [Fin.snoc_last] using hs'⟩
      have : (fun i => (Fin.snoc w s : ComplexSpace (S.left.count + S.right.count + 1)) (Fin.castAdd 1 i)) = w :=
        funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) s w i
      rw [this]; exact hw'
    have h1 := ftGZ_analytic' S h hη _ hmem
    have h2 : AnalyticAt ℂ (fun q : ℂ × ComplexSpace (S.left.count + S.right.count) =>
        (Fin.snoc q.2 q.1 : ComplexSpace (S.left.count + S.right.count + 1))) (s, w) := by
      have : (fun q : ℂ × ComplexSpace (S.left.count + S.right.count) =>
          (Fin.snoc q.2 q.1 : ComplexSpace (S.left.count + S.right.count + 1))) =
          fun q => ftT_snocCLM _ q.2 + q.1 • Pi.single (Fin.last _) (1 : ℂ) := by
        funext q; exact ftT_snoc_affine q.1 q.2
      rw [this]
      exact (((ftT_snocCLM _).analyticAt w).comp analyticAt_snd).add (analyticAt_fst.smul analyticAt_const)
    have h3 := AnalyticAt.comp (f := fun q : ℂ × ComplexSpace (S.left.count + S.right.count) =>
      (Fin.snoc q.2 q.1 : ComplexSpace (S.left.count + S.right.count + 1))) h1 h2
    refine h3.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, ftGZ, Fin.snoc_last]
    congr 1
    funext i
    exact Fin.snoc_castSucc (α := fun _ => ℂ) q.1 q.2 i
  obtain ⟨_, hc⟩ := multiTaylorCoefficient_deriv_param hr hpr hF
  rw [hc μ]
  congr 1
  funext s
  rw [ftG_mixedChartField]

/-- The input logarithm of a chart is analytic in the state. -/
private theorem ftT_inputLog_differentiable {N M : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N M amp sr pr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) (μ : MixedFastIndex S) :
    DifferentiableOn ℂ (fun z => χ.inputLog μ (x, z)) (Metric.ball 0 (4 * sr)) := by
  intro z hz
  have hz' : ‖z‖ < 4 * sr := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1 := χ.input_analytic μ (x, z) ⟨hx, hz'⟩
  exact (AnalyticAt.comp (f := fun z : ℂ => (x, z)) h1 (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt

/-- The input equation of the charts as an identity of Taylor coefficients of the field and the state derivative of the
input logarithm. Source: `08-mixed.tex:836–855`. -/
private theorem ftT_input_identity (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ} (hv : ‖v‖ < 4 * Φ.stateRadius)
    (μ : MixedFastIndex S) (hμ : mixedChartRightCharge S μ < Nc) :
    (mixedChartImbalance S μ : ℂ) * (Φ.chart Nc M hN hM).inputLog μ (x, v) -
        x.1 * v * deriv (fun z => (Φ.chart Nc M hN hM).inputLog μ (x, z)) v =
      (Φ.chart Nc M hN hM).beta μ x -
        multiTaylorCoefficient (fun w => deriv (fun z => ftG S x.2.2 w z) v) μ -
        multiTaylorCoefficient (fun w => ftG S x.2.2 w v *
          ∑' κ, deriv (fun z => (Φ.chart Nc M hN hM).inputLog κ (x, z)) v * fastMonomial w κ) μ := by
  set χ := Φ.chart Nc M hN hM
  rw [χ.input_equation μ x v hx hv hμ]
  have hsi := Φ.state_inside
  have hsr := S.stateRadius_positive
  have hpr := S.profileRadius_positive
  have ha := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hΦs := Φ.state_positive
  have hv' : ‖v‖ < S.stateRadius := by linarith
  rw [ftT_deriv_field_coeff h hη hv' μ]
  congr 1
  -- the product term
  set ρ : ℝ := 4 * Φ.amplitude with hρdef
  have hρ : 0 < ρ := by positivity
  set δ : ℝ := (4 * Φ.stateRadius - ‖v‖) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hH' : Summable (fun κ => ‖deriv (fun z => χ.inputLog κ (x, z)) v‖ * ρ ^ additiveFastDegree κ) := by
    refine Summable.of_nonneg_of_le (fun κ => by positivity) (fun κ => ?_)
      (χ.input_summable.mul_left δ⁻¹)
    have hd := ftT_deriv_bound (ftT_inputLog_differentiable χ hx κ)
      (fun z hz => χ.input_bound κ x z hx (by simpa [Metric.mem_ball, dist_zero_right] using hz)) hv
    rw [← hδdef] at hd
    calc ‖deriv (fun z => χ.inputLog κ (x, z)) v‖ * ρ ^ additiveFastDegree κ
        ≤ χ.inputMajorant κ / δ * ρ ^ additiveFastDegree κ := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = δ⁻¹ * (χ.inputMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ) := by
          rw [hρdef]; field_simp
  have hgan : AnalyticOnNhd ℂ (fun w => ftG S x.2.2 w v) (Metric.ball 0 ρ) :=
    (ftG_analytic_w S h hη hv').mono (Metric.ball_subset_ball (by rw [hρdef]; linarith))
  rw [ftT_coeff_mul hρ hgan (ftT_series_analytic hρ _ hH'), ftT_series_coeff hρ _ hH']
  congr 1
  funext ν
  rw [ftG_mixedChartField]

/-- The input unit coefficients are the Taylor coefficients of the exponential of the input logarithm. -/
private theorem ftT_inputUnit_coeff {N M : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N M amp sr pr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    (hamp : 0 < amp) (μ : MixedFastIndex S) :
    mixedInputUnit χ.inputLog x v μ =
      multiTaylorCoefficient (fun w : ComplexSpace (S.left.count + S.right.count) =>
        Complex.exp (∑' κ, χ.inputLog κ (x, v) * fastMonomial w κ)) μ := by
  have hρ : 0 < 4 * amp := by positivity
  have ha : Summable (fun μ => ‖χ.inputLog μ (x, v)‖ * (4 * amp) ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun μ => by positivity)
      (fun μ => mul_le_mul_of_nonneg_right (χ.input_bound μ x v hx hv) (by positivity)) χ.input_summable
  unfold mixedInputUnit
  symm
  exact ftT_coefficientAnalytic hρ one_pos Complex.exp (fun κ => χ.inputLog κ (x, v))
    (Complex.differentiable_exp.differentiableOn) (M := Real.exp (‖χ.inputLog 0 (x, v)‖ + 1))
    (fun z hz => by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have hz' : ‖z - χ.inputLog 0 (x, v)‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc z.re ≤ ‖z‖ := Complex.re_le_norm z
        _ ≤ ‖z - χ.inputLog 0 (x, v)‖ + ‖χ.inputLog 0 (x, v)‖ := by
            have := norm_add_le (z - χ.inputLog 0 (x, v)) (χ.inputLog 0 (x, v))
            simpa using this
        _ ≤ ‖χ.inputLog 0 (x, v)‖ + 1 := by linarith) ha μ

/-- The constant equation of the charts as an identity of Taylor coefficients. Source: `08-mixed.tex:857–868`. -/
private theorem ftT_constant_identity (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (μ : MixedFastIndex S) (hμ : mixedChartRightCharge S μ < Nc) :
    ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1) * (Φ.chart Nc M hN hM).inputConstant μ x =
      -multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
        Complex.exp (∑' κ, (Φ.chart Nc M hN hM).inputLog κ (x, 0) * fastMonomial w κ)) μ := by
  set χ := Φ.chart Nc M hN hM
  rw [χ.constant_equation μ x hx hμ]
  congr 1
  have hsr := S.stateRadius_positive
  have hpr := S.profileRadius_positive
  have ha := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hΦs := Φ.state_positive
  set ρ : ℝ := 4 * Φ.amplitude with hρdef
  have hρ : 0 < ρ := by positivity
  have h0 : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by simp; linarith
  have hHs : Summable (fun μ => ‖χ.inputLog μ (x, 0)‖ * ρ ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun μ => by positivity)
      (fun μ => mul_le_mul_of_nonneg_right (χ.input_bound μ x 0 hx h0) (by positivity)) χ.input_summable
  have hgan : AnalyticOnNhd ℂ (fun w => ftG S x.2.2 w 0) (Metric.ball 0 ρ) :=
    (ftG_analytic_w S h hη (by simpa using hsr)).mono (Metric.ball_subset_ball (by rw [hρdef]; linarith))
  have hean : AnalyticOnNhd ℂ (fun w : ComplexSpace (S.left.count + S.right.count) =>
      Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) (Metric.ball 0 ρ) :=
    fun w hw => (ftT_series_analytic hρ _ hHs w hw).cexp
  rw [ftT_coeff_mul hρ hgan hean]
  congr 1
  · funext ν; rw [ftG_mixedChartField]
  · funext ν; exact ftT_inputUnit_coeff χ hx h0 ha ν

/-! ### Library part M: the layer vector along the path -/

/-- The weights of the layer derivation: `-α_j` on the left layers, `α'_j` on the right ones. -/
private def ftLam (S : MixedSpec) : Fin (S.left.count + S.right.count) → ℂ :=
  Fin.append (fun j => -((S.left.intercept j : ℚ) : ℂ)) (fun j => ((S.right.intercept j : ℚ) : ℂ))

private theorem ftLam_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    ∑ i, ftLam S i * (μ i : ℂ) = (mixedChartImbalance S μ : ℂ) := by
  unfold ftLam mixedChartImbalance mixedChartRightCharge mixedChartLeftCharge mixedRightCost mixedLeftCost
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Bool.false_eq_true, if_false]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

private theorem ftW_scale' (S : MixedSpec) (L θ s : ℂ) (pt : MixedCoefficientPoint S) :
    ftW S L (θ + s) pt = ftT_scale (ftLam S) s (ftW S L θ pt) :=
  ftW_scale S L θ s pt

/-- A layer monomial along the path: its amplitude monomial times `e^{-Aθ - B(L - θ)}`. -/
private theorem ftW_monomial (S : MixedSpec) (L θ : ℂ) (pt : MixedCoefficientPoint S) (μ : MixedFastIndex S) :
    fastMonomial (ftW S L θ pt) μ = fastMonomial (fastAmplitudes pt) μ *
      Complex.exp (-(mixedChartLeftCharge S μ : ℂ) * θ - (mixedChartRightCharge S μ : ℂ) * (L - θ)) := by
  unfold fastMonomial ftW fastAmplitudes mixedChartLeftCharge mixedChartRightCharge mixedLeftCost mixedRightCost
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Bool.false_eq_true, if_false, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : ∀ (s : Finset (Fin S.left.count)), ∏ j ∈ s, Complex.exp (-((S.left.intercept j : ℚ) : ℂ) * θ) ^
      μ (Fin.castAdd S.right.count j) = Complex.exp (∑ j ∈ s,
        -(((S.left.intercept j : ℚ) : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)) * θ) := by
    intro s
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have h2 : ∀ (s : Finset (Fin S.right.count)), ∏ j ∈ s, Complex.exp (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)) ^
      μ (Fin.natAdd S.left.count j) = Complex.exp (∑ j ∈ s,
        -(((S.right.intercept j : ℚ) : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)) * (L - θ)) := by
    intro s
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [h1, h2]
  have h3 : Complex.exp (-(((∑ j, (S.left.intercept j : ℚ) * (μ (Fin.castAdd S.right.count j) : ℚ) : ℚ) : ℂ)) * θ -
      (((∑ j, (S.right.intercept j : ℚ) * (μ (Fin.natAdd S.left.count j) : ℚ) : ℚ) : ℂ)) * (L - θ)) =
      Complex.exp (∑ j, -(((S.left.intercept j : ℚ) : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)) * θ) *
      Complex.exp (∑ j, -(((S.right.intercept j : ℚ) : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)) * (L - θ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [h3]
  ring

/-- The norm of a layer monomial along the path. -/
private theorem ftW_monomial_norm (S : MixedSpec) (L θ : ℂ) (pt : MixedCoefficientPoint S) (μ : MixedFastIndex S) :
    ‖fastMonomial (ftW S L θ pt) μ‖ = ‖fastMonomial (fastAmplitudes pt) μ‖ *
      Real.exp (-(mixedChartLeftCharge S μ : ℝ) * θ.re - (mixedChartRightCharge S μ : ℝ) * (L - θ).re) := by
  rw [ftW_monomial, norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.sub_re, Complex.mul_re]

private theorem ftCharge_nonneg (h : S.damped = true) (μ : MixedFastIndex S) :
    0 ≤ mixedChartLeftCharge S μ ∧ 0 ≤ mixedChartRightCharge S μ := by
  obtain ⟨hl, hr⟩ := S.damped_rates h
  unfold mixedChartLeftCharge mixedChartRightCharge mixedLeftCost mixedRightCost
  simp only [Bool.false_eq_true, if_false]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hl j).2.1.le (Nat.cast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hr j).2.1.le (Nat.cast_nonneg _)

/-- Monomials of large right charge are small on the path. -/
private theorem ftW_monomial_le_right (h : S.damped = true) (L θ : ℂ) (pt : MixedCoefficientPoint S)
    (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) {Nc : ℝ} (μ : MixedFastIndex S)
    (hμ : Nc ≤ (mixedChartRightCharge S μ : ℝ)) :
    ‖fastMonomial (ftW S L θ pt) μ‖ ≤ Real.exp (-(Nc * (L - θ).re)) *
      ‖fastAmplitudes pt‖ ^ additiveFastDegree μ := by
  rw [ftW_monomial_norm]
  have hA := (ftCharge_nonneg h μ).1
  have hA' : (0 : ℝ) ≤ (mixedChartLeftCharge S μ : ℝ) := by exact_mod_cast hA
  have hexp : Real.exp (-(mixedChartLeftCharge S μ : ℝ) * θ.re - (mixedChartRightCharge S μ : ℝ) * (L - θ).re) ≤
      Real.exp (-(Nc * (L - θ).re)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hA' hθ, mul_le_mul_of_nonneg_right hμ hLθ]
  rw [mul_comm]
  exact mul_le_mul hexp (ftT_norm_fastMonomial_le (norm_nonneg _) _ le_rfl μ) (norm_nonneg _) (Real.exp_pos _).le

/-- Monomials of large left charge are small on the path. -/
private theorem ftW_monomial_le_left (h : S.damped = true) (L θ : ℂ) (pt : MixedCoefficientPoint S)
    (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) {Nc : ℝ} (μ : MixedFastIndex S)
    (hμ : Nc ≤ (mixedChartLeftCharge S μ : ℝ)) :
    ‖fastMonomial (ftW S L θ pt) μ‖ ≤ Real.exp (-(Nc * θ.re)) *
      ‖fastAmplitudes pt‖ ^ additiveFastDegree μ := by
  rw [ftW_monomial_norm]
  have hB := (ftCharge_nonneg h μ).2
  have hB' : (0 : ℝ) ≤ (mixedChartRightCharge S μ : ℝ) := by exact_mod_cast hB
  have hexp : Real.exp (-(mixedChartLeftCharge S μ : ℝ) * θ.re - (mixedChartRightCharge S μ : ℝ) * (L - θ).re) ≤
      Real.exp (-(Nc * θ.re)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hB' hLθ, mul_le_mul_of_nonneg_right hμ hθ]
  rw [mul_comm]
  exact mul_le_mul hexp (ftT_norm_fastMonomial_le (norm_nonneg _) _ le_rfl μ) (norm_nonneg _) (Real.exp_pos _).le

/-- Balanced monomials are constant along the path. -/
private theorem ftW_monomial_balanced (L θ θ' : ℂ) (pt : MixedCoefficientPoint S) (μ : MixedFastIndex S)
    (hμ : mixedChartImbalance S μ = 0) :
    fastMonomial (ftW S L θ pt) μ = fastMonomial (ftW S L θ' pt) μ := by
  rw [ftW_monomial, ftW_monomial]
  have hAB : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
    unfold mixedChartImbalance at hμ; linarith
  rw [hAB]
  congr 2
  ring

/-- On the path the layer vector is bounded by the amplitudes. -/
private theorem ftW_norm_le (h : S.damped = true) (L θ : ℂ) (pt : MixedCoefficientPoint S)
    (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) : ‖ftW S L θ pt‖ ≤ ‖fastAmplitudes pt‖ := by
  obtain ⟨hl, hr⟩ := S.damped_rates h
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [ftW, Fin.append_left, norm_mul, Complex.norm_exp]
    have hq : (0 : ℝ) < (S.left.intercept j : ℝ) := by exact_mod_cast (hl j).2.1
    have he : Real.exp (-((S.left.intercept j : ℚ) : ℂ) * θ).re ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (-((S.left.intercept j : ℚ) : ℂ) * θ).re = -((S.left.intercept j : ℝ) * θ.re) := by
        simp [Complex.mul_re]
      rw [this]; nlinarith
    have hamp : ‖pt.1 j‖ ≤ ‖fastAmplitudes pt‖ := by
      have := norm_le_pi_norm (fastAmplitudes pt) (Fin.castAdd S.right.count j)
      simpa [fastAmplitudes] using this
    calc ‖pt.1 j‖ * Real.exp (-((S.left.intercept j : ℚ) : ℂ) * θ).re ≤ ‖pt.1 j‖ * 1 :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hamp
  · simp only [ftW, Fin.append_right, norm_mul, Complex.norm_exp]
    have hq : (0 : ℝ) < (S.right.intercept j : ℝ) := by exact_mod_cast (hr j).2.1
    have he : Real.exp (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)).re ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)).re = -((S.right.intercept j : ℝ) * (L - θ).re) := by
        simp [Complex.mul_re]
      rw [this]; nlinarith
    have hamp : ‖pt.2.1 j‖ ≤ ‖fastAmplitudes pt‖ := by
      have := norm_le_pi_norm (fastAmplitudes pt) (Fin.natAdd S.left.count j)
      simpa [fastAmplitudes] using this
    calc ‖pt.2.1 j‖ * Real.exp (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)).re ≤ ‖pt.2.1 j‖ * 1 :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hamp

/-- The fast-time derivative of a layer series along the path. -/
private theorem ftPath_series_deriv {ρ : ℝ} (hρ : 0 < ρ) (a : MixedFastIndex S → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) (L θ : ℂ) (pt : MixedCoefficientPoint S)
    (hw : ‖ftW S L θ pt‖ < ρ) :
    HasDerivAt (fun θ' => ∑' α, a α * fastMonomial (ftW S L θ' pt) α)
      (∑' α, (mixedChartImbalance S α : ℂ) * a α * fastMonomial (ftW S L θ pt) α) θ := by
  have hd := ftT_series_scale_deriv hρ a ha (ftLam S) hw
  simp only [ftLam_sum] at hd
  have hd' : HasDerivAt (fun s => ∑' α, a α * fastMonomial (ftT_scale (ftLam S) s (ftW S L θ pt)) α)
      (∑' α, (mixedChartImbalance S α : ℂ) * a α * fastMonomial (ftW S L θ pt) α) (θ - θ) := by
    rw [sub_self]; exact hd
  refine (hd'.comp_sub_const θ θ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ' => ?_)
  simp only
  rw [← ftW_scale']
  congr 3
  ring

/-! ### Library part N: the input-side functions of a chart and their bounds -/

private theorem ftT_tsum_norm_le {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a : (Fin m → ℕ) → ℂ)
    (ha : Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α)) {w : ComplexSpace m} (hw : ‖w‖ ≤ ρ) :
    ‖∑' α, a α * fastMonomial w α‖ ≤ ∑' α, ‖a α‖ * ρ ^ additiveFastDegree α := by
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact Summable.of_nonneg_of_le (fun α => norm_nonneg _) (fun α => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ftT_norm_fastMonomial_le hρ w hw α) (norm_nonneg _)) ha
  · refine Summable.tsum_le_tsum (fun α => ?_) ?_ ha
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ftT_norm_fastMonomial_le hρ w hw α) (norm_nonneg _)
    · exact Summable.of_nonneg_of_le (fun α => norm_nonneg _) (fun α => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ftT_norm_fastMonomial_le hρ w hw α) (norm_nonneg _)) ha

/-- Geometric coefficient bounds give the weighted summability at a smaller radius. -/
private theorem ftT_summable_of_geom {m : ℕ} {a : (Fin m → ℕ) → ℂ} {C r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (ha : ∀ α, ‖a α‖ ≤ C * (r⁻¹) ^ additiveFastDegree α) :
    Summable (fun α => ‖a α‖ * ρ ^ additiveFastDegree α) := by
  have hq0 : 0 ≤ ρ / r := div_nonneg hρ hr.le
  have hq1 : ρ / r < 1 := (div_lt_one hr).2 hρr
  refine Summable.of_nonneg_of_le (fun α => by positivity) (fun α => ?_)
    ((ftT_summable_geom_deg (n := m) hq0 hq1).mul_left C)
  calc ‖a α‖ * ρ ^ additiveFastDegree α ≤ C * (r⁻¹) ^ additiveFastDegree α * ρ ^ additiveFastDegree α :=
        mul_le_mul_of_nonneg_right (ha α) (by positivity)
    _ = C * (ρ / r) ^ additiveFastDegree α := by rw [div_eq_mul_inv, mul_pow]; ring

section InputFunctions

variable {N M : ℕ} {amp sr pr : ℝ}

/-- The input logarithm as a function of the layers and the state. -/
private def ftH (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  ∑' μ, χ.inputLog μ (x, v) * fastMonomial w μ

/-- The input unit `Ψ = e^H`. -/
private def ftPsi (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  Complex.exp (ftH χ x w v)

/-- The input constant `f` as a function of the layers. -/
private def ftF (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  ∑' μ, χ.inputConstant μ x * fastMonomial w μ

/-- The input coordinate `Φ` as a function of the layers and the state. -/
private def ftPhi (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  ∑' μ, mixedInputCoordinate χ.inputLog χ.inputConstant x v μ * fastMonomial w μ

/-- The balanced detuning series as a function of the layers. -/
private def ftBetaE (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  ∑' μ, χ.beta μ x * fastMonomial w μ

private theorem ftInputLog_summable (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    Summable (fun μ => ‖χ.inputLog μ (x, v)‖ * (4 * amp) ^ additiveFastDegree μ) :=
  Summable.of_nonneg_of_le (fun μ => by positivity)
    (fun μ => mul_le_mul_of_nonneg_right (χ.input_bound μ x v hx hv) (by positivity)) χ.input_summable

private theorem ftH_norm_lt (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 4 * amp) :
    ‖ftH χ x w v‖ < 1 / 16 := by
  refine lt_of_le_of_lt (ftT_tsum_norm_le (by positivity) _ (ftInputLog_summable χ hamp hx hv) hw) ?_
  refine lt_of_le_of_lt (Summable.tsum_le_tsum (fun μ => mul_le_mul_of_nonneg_right
    (χ.input_bound μ x v hx hv) (by positivity)) (ftInputLog_summable χ hamp hx hv) χ.input_summable) ?_
  exact χ.input_small

private theorem ftH_analytic (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    AnalyticOnNhd ℂ (fun w => ftH χ x w v) (Metric.ball 0 (4 * amp)) :=
  ftT_series_analytic (by positivity) _ (ftInputLog_summable χ hamp hx hv)

private theorem ftPsi_analytic (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    AnalyticOnNhd ℂ (fun w => ftPsi χ x w v) (Metric.ball 0 (4 * amp)) :=
  fun w hw => (ftH_analytic χ hamp hx hv w hw).cexp

private theorem ftPsi_norm_le (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 4 * amp) :
    ‖ftPsi χ x w v‖ ≤ Real.exp (1 / 16) := by
  unfold ftPsi
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (ftH_norm_lt χ hamp hx hv hw).le)

private theorem ftPsi_sub_one (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 4 * amp) :
    ‖ftPsi χ x w v - 1‖ ≤ 1 / 8 := by
  have h := ftH_norm_lt χ hamp hx hv hw
  unfold ftPsi
  calc ‖Complex.exp (ftH χ x w v) - 1‖ ≤ 2 * ‖ftH χ x w v‖ := Complex.norm_exp_sub_one_le (by linarith)
    _ ≤ 1 / 8 := by linarith

private theorem ftInputUnit_bound (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr) (μ : MixedFastIndex S) :
    ‖mixedInputUnit χ.inputLog x v μ‖ ≤ Real.exp (1 / 16) * ((2 * amp)⁻¹) ^ additiveFastDegree μ := by
  rw [ftT_inputUnit_coeff χ hx hv hamp μ]
  refine ftT_coeff_norm_le (ftPsi_analytic χ hamp hx hv) (by positivity) ?_ ?_ μ
  · intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    rw [Metric.mem_ball, dist_zero_right]; linarith
  · intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    exact ftPsi_norm_le χ hamp hx hv (by linarith)

/-- The input logarithm as a function on the product of the layer polydisk and the state disk. -/
private theorem ftH_joint_analytic (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        ∑' μ, χ.inputLog μ (x, Z (Fin.last _)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
      (ftT_prodRegion _ (4 * amp) (4 * sr)) :=
  ftT_joint_series_prod (by positivity) (by positivity) (fun μ v => χ.inputLog μ (x, v))
    (fun μ => ftT_inputLog_differentiable χ hx μ) χ.inputMajorant
    (fun μ v hv => χ.input_bound μ x v hx (by simpa [Metric.mem_ball, dist_zero_right] using hv))
    χ.input_summable

private theorem ftT_snoc_init {n : ℕ} (w : ComplexSpace n) (v : ℂ) :
    (fun i => (Fin.snoc w v : ComplexSpace (n + 1)) (Fin.castAdd 1 i)) = w :=
  funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) v w i

private theorem ftInputUnit_differentiable (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) (μ : MixedFastIndex S) :
    DifferentiableOn ℂ (fun v => mixedInputUnit χ.inputLog x v μ) (Metric.ball 0 (4 * sr)) := by
  set f : ComplexSpace (S.left.count + S.right.count + 1) → ℂ := fun Z =>
    Complex.exp (∑' κ, χ.inputLog κ (x, Z (Fin.last _)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) κ)
  have hf : AnalyticOnNhd ℂ f (ftT_prodRegion _ (4 * amp) (4 * sr)) :=
    fun Z hZ => (ftH_joint_analytic χ hamp hsr hx Z hZ).cexp
  have hA := ftT_param_coeff_analytic hf (ftT_prodRegion_open _ _ _) μ
  have hsub : Metric.ball (0 : ℂ) (4 * sr) ⊆
      {v | (Fin.snoc (0 : ComplexSpace (S.left.count + S.right.count)) v :
        ComplexSpace (S.left.count + S.right.count + 1)) ∈ ftT_prodRegion _ (4 * amp) (4 * sr)} := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    refine ⟨?_, ?_⟩
    · rw [ftT_snoc_init]; simp; positivity
    · simpa [Fin.snoc_last] using hv
  refine (hA.mono hsub).differentiableOn.congr fun v hv => ?_
  have hv' : ‖v‖ < 4 * sr := by simpa [Metric.mem_ball, dist_zero_right] using hv
  rw [ftT_inputUnit_coeff χ hx hv' hamp μ]
  congr 1
  funext w
  simp only [f, Fin.snoc_last, ftT_snoc_init]

private theorem ftInputCoordinate_hasDerivAt (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) (μ : MixedFastIndex S)
    {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    HasDerivAt (fun v => mixedInputCoordinate χ.inputLog χ.inputConstant x v μ) (mixedInputUnit χ.inputLog x v μ) v := by
  have h := hasDerivAt_mul_integral_comp_mul (ftInputUnit_differentiable χ hamp hsr hx μ) hv
  have h2 := (hasDerivAt_const v (χ.inputConstant μ x)).add h
  simp only [zero_add] at h2
  exact h2

private theorem ftInputCoordinate_bound (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) (μ : MixedFastIndex S)
    {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    ‖mixedInputCoordinate χ.inputLog χ.inputConstant x v μ‖ ≤
      ‖χ.inputConstant μ x‖ + ‖v‖ * (Real.exp (1 / 16) * ((2 * amp)⁻¹) ^ additiveFastDegree μ) := by
  unfold mixedInputCoordinate
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ)
    (C := Real.exp (1 / 16) * ((2 * amp)⁻¹) ^ additiveFastDegree μ) (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      refine ftInputUnit_bound χ hamp hx ?_ μ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
      nlinarith [hs.2, norm_nonneg v])
  simpa using hb

end InputFunctions

/-! ### Library part O: derivatives of the input-side functions -/

/-- The bound of the layer weights. -/
private def ftLamBound (S : MixedSpec) : ℝ := ∑ i, ‖ftLam S i‖

private theorem ftLamBound_nonneg (S : MixedSpec) : 0 ≤ ftLamBound S :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem ftImbalance_norm_le (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedChartImbalance S μ : ℂ)‖ ≤ ftLamBound S * additiveFastDegree μ := by
  rw [← ftLam_sum]
  refine (norm_sum_le _ _).trans ?_
  unfold ftLamBound additiveFastDegree
  push_cast
  rw [Finset.sum_mul_sum]
  calc ∑ i, ‖ftLam S i * (μ i : ℂ)‖ = ∑ i, ‖ftLam S i‖ * (μ i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ i, ∑ j, ‖ftLam S i‖ * (μ j : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (f := fun j => ‖ftLam S i‖ * (μ j : ℝ))
          (fun j _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)

private theorem ftT_nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ 2 ^ k := by
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- The imbalance factor costs one halving of the radius. -/
private theorem ftImbalance_summable {m : ℕ} {S : MixedSpec} (hm : m = S.left.count + S.right.count)
    {a : MixedFastIndex S → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ha : Summable (fun α => ‖a α‖ * (2 * ρ) ^ additiveFastDegree α)) :
    Summable (fun α => ‖(mixedChartImbalance S α : ℂ) * a α‖ * ρ ^ additiveFastDegree α) := by
  refine Summable.of_nonneg_of_le (fun α => by positivity) (fun α => ?_) (ha.mul_left (ftLamBound S))
  rw [norm_mul]
  calc ‖(mixedChartImbalance S α : ℂ)‖ * ‖a α‖ * ρ ^ additiveFastDegree α
      ≤ ftLamBound S * additiveFastDegree α * ‖a α‖ * ρ ^ additiveFastDegree α := by
        gcongr; exact ftImbalance_norm_le S α
    _ ≤ ftLamBound S * 2 ^ additiveFastDegree α * ‖a α‖ * ρ ^ additiveFastDegree α := by
        gcongr
        · exact ftLamBound_nonneg S
        · exact ftT_nat_le_two_pow _
    _ = ftLamBound S * (‖a α‖ * (2 * ρ) ^ additiveFastDegree α) := by rw [mul_pow]; ring

section InputDerivatives

variable {N M : ℕ} {amp sr pr : ℝ}

/-- The state derivative of the input logarithm as a function of the layers. -/
private def ftHv (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  ∑' μ, deriv (fun z => χ.inputLog μ (x, z)) v * fastMonomial w μ

/-- The layer derivation of the input logarithm. -/
private def ftDH (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  ∑' μ, (mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, v) * fastMonomial w μ

private theorem ftH_hasDerivAt_v (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < 4 * amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    HasDerivAt (fun v' => ftH χ x w v') (ftHv χ x w v) v :=
  ftT_series_deriv_v (by positivity) (by positivity) (fun μ v => χ.inputLog μ (x, v))
    (fun μ => ftT_inputLog_differentiable χ hx μ) χ.inputMajorant
    (fun μ v hv => χ.input_bound μ x v hx (by simpa [Metric.mem_ball, dist_zero_right] using hv))
    χ.input_summable hw hv

private theorem ftPsi_hasDerivAt_v (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < 4 * amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    HasDerivAt (fun v' => ftPsi χ x w v') (ftPsi χ x w v * ftHv χ x w v) v :=
  (ftH_hasDerivAt_v χ hamp hsr hx hw hv).cexp

/-- The layer derivation of the input unit is the unit times the derivation of the logarithm. -/
private theorem ftInputUnit_scale_sum (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < 2 * amp) :
    ∑' μ, (mixedChartImbalance S μ : ℂ) * mixedInputUnit χ.inputLog x v μ * fastMonomial w μ =
      ftPsi χ x w v * ftDH χ x w v := by
  set ρ : ℝ := (‖w‖ + 2 * amp) / 2 with hρdef
  have hwρ : ‖w‖ < ρ := by rw [hρdef]; linarith
  have hρ2 : ρ < 2 * amp := by rw [hρdef]; linarith
  have hρpos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hwρ
  have ha : Summable (fun α => ‖mixedInputUnit χ.inputLog x v α‖ * ρ ^ additiveFastDegree α) :=
    ftT_summable_of_geom (by positivity) hρpos.le hρ2 (ftInputUnit_bound χ hamp hx hv)
  have h1 := ftT_series_scale_deriv hρpos (fun α => mixedInputUnit χ.inputLog x v α) ha (ftLam S) hwρ
  simp only [ftLam_sum] at h1
  have hH := ftInputLog_summable χ hamp hx hv
  have hw4 : ‖w‖ < 4 * amp := by linarith
  have h2 := ftT_series_scale_deriv (by positivity) (fun α => χ.inputLog α (x, v)) hH (ftLam S) hw4
  simp only [ftLam_sum] at h2
  have h3 := h2.cexp
  rw [ftT_scale_zero] at h3
  have hcont : ContinuousAt (fun s : ℂ => ftT_scale (ftLam S) s w) 0 := by
    have h2' : AnalyticAt ℂ (fun s : ℂ => ((s, w) : ℂ × ComplexSpace (S.left.count + S.right.count))) 0 :=
      analyticAt_id.prod analyticAt_const
    exact (AnalyticAt.comp (f := fun s : ℂ => ((s, w) : ℂ × ComplexSpace (S.left.count + S.right.count)))
      (ftT_scale_analytic (ftLam S) (0, w)) h2').continuousAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), ftT_scale (ftLam S) s w ∈ Metric.ball (0 : ComplexSpace _) (4 * amp) := by
    apply hcont.eventually_mem
    rw [ftT_scale_zero]
    exact Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hw4)
  have heq : (fun s => ∑' α, mixedInputUnit χ.inputLog x v α * fastMonomial (ftT_scale (ftLam S) s w) α) =ᶠ[𝓝 0]
      (fun s => Complex.exp (∑' α, χ.inputLog α (x, v) * fastMonomial (ftT_scale (ftLam S) s w) α)) := by
    filter_upwards [hev] with s hs
    have hs' : ‖ftT_scale (ftLam S) s w‖ < 4 * amp := by simpa [Metric.mem_ball, dist_zero_right] using hs
    exact (ftT_inputUnit_eval χ hx hv hamp hs').tsum_eq
  have h4 := h3.congr_of_eventuallyEq heq
  exact h1.unique h4

end InputDerivatives

/-- The field is holomorphic in the state. -/
private theorem ftG_hasDerivAt_v (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < S.profileRadius) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) :
    HasDerivAt (fun z => ftG S η w z) (deriv (fun z => ftG S η w z) v) v := by
  have hA := ftGZ_analytic' S h hη
  have hmem : (Fin.snoc w v : ComplexSpace (S.left.count + S.right.count + 1)) ∈
      {Z : ComplexSpace (S.left.count + S.right.count + 1) |
        ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius ∧
          ‖Z (Fin.last _)‖ < S.stateRadius} := by
    refine ⟨?_, by simpa [Fin.snoc_last] using hv⟩
    rw [ftT_snoc_init]; exact hw
  have hs : AnalyticAt ℂ (fun z : ℂ => (Fin.snoc w z : ComplexSpace (S.left.count + S.right.count + 1))) v := by
    have : (fun z : ℂ => (Fin.snoc w z : ComplexSpace (S.left.count + S.right.count + 1))) =
        fun z => ftT_snocCLM _ w + z • Pi.single (Fin.last _) (1 : ℂ) :=
      funext fun z => ftT_snoc_affine z w
    rw [this]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hc := (AnalyticAt.comp (hA _ hmem) hs).differentiableAt
  have heq : (fun z => ftG S η w z) = ftGZ S η ∘ (fun z : ℂ => (Fin.snoc w z : ComplexSpace _)) := by
    funext z
    simp only [Function.comp, ftGZ, ftT_snoc_init, Fin.snoc_last]
  rw [heq]
  exact hc.hasDerivAt

private theorem ftG_norm_le (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < S.profileRadius) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) : ‖ftG S η w v‖ ≤ S.field.bound :=
  S.field.bounded _ (ftG_arg_mem S h hη hw hv)

/-! ### Library part P: the input conjugacy as an identity of functions -/

/-- The state derivative of the field is holomorphic in the layers. -/
private theorem ftGv_analytic (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ} (hv : ‖v‖ < S.stateRadius) :
    AnalyticOnNhd ℂ (fun w => deriv (fun z => ftG S η w z) v) (Metric.ball 0 S.profileRadius) := by
  set r : ℝ := (S.stateRadius - ‖v‖) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hpr := S.profileRadius_positive
  have hF : AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace (S.left.count + S.right.count) => ftG S η q.2 q.1)
      (Metric.ball v r ×ˢ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) S.profileRadius) := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    have hs' : ‖s‖ < S.stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      calc ‖s‖ ≤ ‖s - v‖ + ‖v‖ := by have := norm_add_le (s - v) v; simpa using this
        _ < r + ‖v‖ := by linarith
        _ ≤ S.stateRadius := by rw [hrdef]; linarith
    have hw' : ‖w‖ < S.profileRadius := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hmem : (Fin.snoc w s : ComplexSpace (S.left.count + S.right.count + 1)) ∈
        {Z : ComplexSpace (S.left.count + S.right.count + 1) |
          ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius ∧
            ‖Z (Fin.last _)‖ < S.stateRadius} := by
      refine ⟨?_, by simpa [Fin.snoc_last] using hs'⟩
      have : (fun i => (Fin.snoc w s : ComplexSpace (S.left.count + S.right.count + 1)) (Fin.castAdd 1 i)) = w :=
        funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) s w i
      rw [this]; exact hw'
    have h1 := ftGZ_analytic' S h hη _ hmem
    have h2 : AnalyticAt ℂ (fun q : ℂ × ComplexSpace (S.left.count + S.right.count) =>
        (Fin.snoc q.2 q.1 : ComplexSpace (S.left.count + S.right.count + 1))) (s, w) := by
      have : (fun q : ℂ × ComplexSpace (S.left.count + S.right.count) =>
          (Fin.snoc q.2 q.1 : ComplexSpace (S.left.count + S.right.count + 1))) =
          fun q => ftT_snocCLM _ q.2 + q.1 • Pi.single (Fin.last _) (1 : ℂ) := by
        funext q; exact ftT_snoc_affine q.1 q.2
      rw [this]
      exact (((ftT_snocCLM _).analyticAt w).comp analyticAt_snd).add (analyticAt_fst.smul analyticAt_const)
    have h3 := AnalyticAt.comp (f := fun q : ℂ × ComplexSpace (S.left.count + S.right.count) =>
      (Fin.snoc q.2 q.1 : ComplexSpace (S.left.count + S.right.count + 1))) h1 h2
    refine h3.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, ftGZ, Fin.snoc_last]
    congr 1
    funext i
    exact Fin.snoc_castSucc (α := fun _ => ℂ) q.1 q.2 i
  exact (multiTaylorCoefficient_deriv_param hr hpr hF).1

section InputIdentity

variable {N M : ℕ} {amp sr pr : ℝ}

private theorem ftHv_summable (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    Summable (fun κ => ‖deriv (fun z => χ.inputLog κ (x, z)) v‖ * (4 * amp) ^ additiveFastDegree κ) := by
  set δ : ℝ := (4 * sr - ‖v‖) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  refine Summable.of_nonneg_of_le (fun κ => by positivity) (fun κ => ?_)
    (χ.input_summable.mul_left δ⁻¹)
  have hd := ftT_deriv_bound (ftT_inputLog_differentiable χ hx κ)
    (fun z hz => χ.input_bound κ x z hx (by simpa [Metric.mem_ball, dist_zero_right] using hz)) hv
  rw [← hδdef] at hd
  calc ‖deriv (fun z => χ.inputLog κ (x, z)) v‖ * (4 * amp) ^ additiveFastDegree κ
      ≤ χ.inputMajorant κ / δ * (4 * amp) ^ additiveFastDegree κ := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = δ⁻¹ * (χ.inputMajorant κ * (4 * amp) ^ additiveFastDegree κ) := by field_simp

private theorem ftHv_analytic (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    AnalyticOnNhd ℂ (fun w => ftHv χ x w v) (Metric.ball 0 (4 * amp)) :=
  ftT_series_analytic (by positivity) _ (ftHv_summable χ hamp hx hv)

/-- The set of indices of right charge at least the cutoff. -/
private def ftRightTail (S : MixedSpec) (Nc : ℕ) : Set (MixedFastIndex S) :=
  {μ | ¬ mixedChartRightCharge S μ < Nc}

open Classical in
/-- The residual of the constant equation: the omitted right charges of `g(·, 0) Ψ(·, 0)`. -/
private def ftRf (S : MixedSpec) (Nc : ℕ) (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  ∑' μ, (if μ ∈ ftRightTail S Nc then
      multiTaylorCoefficient (fun w' => ftG S x.2.2 w' 0 * ftPsi χ x w' 0) μ else 0) * fastMonomial w μ

/-- The function whose omitted right charges are the residual of the input equation. -/
private def ftGH (S : MixedSpec) (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S) (σ : ℂ)
    (w : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  deriv (fun z => ftG S x.2.2 w z) σ + ftG S x.2.2 w σ * ftHv χ x w σ

open Classical in
/-- The residual of the input equation. -/
private def ftRH (S : MixedSpec) (Nc : ℕ) (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (σ : ℂ) : ℂ :=
  ∑' μ, (if μ ∈ ftRightTail S Nc then multiTaylorCoefficient (ftGH S χ x σ) μ else 0) * fastMonomial w μ

/-- The layer derivation of the input coordinate. -/
private def ftDPhi (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (w : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) : ℂ :=
  ∑' μ, (mixedChartImbalance S μ : ℂ) * mixedInputCoordinate χ.inputLog χ.inputConstant x v μ * fastMonomial w μ

end InputIdentity

section InputConstant

/-- The input constant is small for a large imaginary part of the clock ratio. -/
private theorem ftInputConstant_bound (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) (hIm : 0 < |x.1.im|)
    (hβ : 2 * ‖x.2.1‖ ≤ |x.1.im|) (μ : MixedFastIndex S) :
    ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤
      2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) := by
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsr := S.stateRadius_positive
  have hB := S.field.bound_positive
  by_cases hμ : mixedChartRightCharge S μ < Nc
  · have hid := ftT_constant_identity h Φ hN hM hx hη μ hμ
    set d : ℂ := (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 with hd
    have him : d.im = x.1.im - x.2.1.im := by
      rw [hd]; simp
    have hdn : |x.1.im| / 2 ≤ ‖d‖ := by
      have h1 : |d.im| ≤ ‖d‖ := Complex.abs_im_le_norm d
      have h2 : |x.2.1.im| ≤ ‖x.2.1‖ := Complex.abs_im_le_norm _
      have h3 : |x.1.im| - |x.2.1.im| ≤ |x.1.im - x.2.1.im| := abs_sub_abs_le_abs_sub _ _
      rw [him] at h1
      linarith
    have hdpos : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hdn
    have hT : ‖multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
        Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ‖ ≤
        S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
      have h0 : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by simpa using Φ.state_positive
      have hgan : AnalyticOnNhd ℂ (fun w => ftG S x.2.2 w 0) (Metric.ball 0 (4 * Φ.amplitude)) :=
        (ftG_analytic_w S h hη (by simpa using hsr)).mono (Metric.ball_subset_ball (by linarith))
      have hpan := ftPsi_analytic χ hamp hx h0
      refine ftT_coeff_norm_le (hgan.mul hpan) (by positivity) ?_ ?_ μ
      · intro X hX
        rw [Metric.mem_closedBall, dist_zero_right] at hX
        rw [Metric.mem_ball, dist_zero_right]; linarith
      · intro X hX
        rw [Metric.mem_closedBall, dist_zero_right] at hX
        rw [norm_mul]
        have hg := ftG_norm_le h hη (w := X) (v := 0) (by linarith) (by simpa using hsr)
        have hp := ftPsi_norm_le χ hamp hx h0 (w := X) (by linarith)
        unfold ftPsi ftH at hp
        exact mul_le_mul hg hp (norm_nonneg _) hB.le
    have hfeq : χ.inputConstant μ x = -multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
        Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ / d := by
      rw [eq_div_iff (norm_pos_iff.mp hdpos), mul_comm]; exact hid
    rw [hfeq, norm_div, norm_neg]
    calc ‖multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
          Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ‖ / ‖d‖
        ≤ (S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) / (|x.1.im| / 2) :=
          div_le_div₀ (by positivity) hT (by positivity) hdn
      _ = _ := by field_simp
  · rw [χ.constant_support μ x hμ, norm_zero]
    positivity

end InputConstant

/-! ### Library part Q: the input coordinate as a radial integral; the constant and input identities -/

section Radial

variable {N M : ℕ} {amp sr pr : ℝ}

private theorem ftT_geom_half {m : ℕ} (amp : ℝ) (hamp : 0 < amp) (C : ℝ) (α : Fin m → ℕ) :
    C * ((2 * amp)⁻¹) ^ additiveFastDegree α * amp ^ additiveFastDegree α = C * (1 / 2) ^ additiveFastDegree α := by
  rw [mul_assoc, ← mul_pow]
  congr 2
  field_simp

private theorem ftInputUnit_continuousOn (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) (μ : MixedFastIndex S)
    {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    ContinuousOn (fun s : ℝ => mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ) (Icc 0 1) := by
  refine (ftInputUnit_differentiable χ hamp hsr hx μ).continuousOn.comp
    ((continuous_const.mul Complex.continuous_ofReal).continuousOn) fun s hs => ?_
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  nlinarith [hs.2, norm_nonneg v]

private theorem ftT_ray_mem {v : ℂ} {R : ℝ} (hv : ‖v‖ < R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖v * (s : ℂ)‖ < R := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  nlinarith [hs.2, norm_nonneg v]

/-- The input coordinate is the input constant plus the radial integral of the input unit. -/
private theorem ftPhi_eq (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr)) {v : ℂ} (hv : ‖v‖ < 4 * sr)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ amp)
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ)) :
    ftPhi χ x w v = ftF χ x w + v * ∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ)) := by
  set I : MixedFastIndex S → ℂ := fun μ => ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ
  set Bμ : MixedFastIndex S → ℝ := fun μ =>
    Real.exp (1 / 16) * ((2 * amp)⁻¹) ^ additiveFastDegree μ * amp ^ additiveFastDegree μ
  have hBs : Summable Bμ := by
    have := (ftT_summable_geom_deg (n := S.left.count + S.right.count) (q := 1 / 2) (by norm_num)
      (by norm_num)).mul_left (Real.exp (1 / 16))
    refine this.congr fun μ => ?_
    simp only [Bμ]
    rw [ftT_geom_half amp hamp]
  have hpt : ∀ μ, ∀ s ∈ Icc (0 : ℝ) 1, ‖mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ‖ ≤ Bμ μ := by
    intro μ s hs
    rw [norm_mul]
    exact mul_le_mul (ftInputUnit_bound χ hamp hx (ftT_ray_mem hv hs) μ)
      (ftT_norm_fastMonomial_le hamp.le w hw μ) (norm_nonneg _) (by positivity)
  have hIb : ∀ μ, ‖I μ * fastMonomial w μ‖ ≤ Bμ μ := by
    intro μ
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ) (C := Bμ μ)
      (fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact hpt μ s ⟨hs.1.le, hs.2⟩)
    simp only [sub_zero, abs_one, mul_one] at hb
    rw [show I μ * fastMonomial w μ = ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ *
      fastMonomial w μ from (intervalIntegral.integral_mul_const _ _).symm]
    exact hb
  have hs1 : Summable (fun μ => χ.inputConstant μ x * fastMonomial w μ) := ftT_series_summable hamp.le _ hf hw
  have hs2 : Summable (fun μ => I μ * fastMonomial w μ) := Summable.of_norm_bounded hBs hIb
  have hsum := hasSum_intervalIntegral_of_dominated (a := fun μ s => mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ *
      fastMonomial w μ) (fun μ => (ftInputUnit_continuousOn χ hamp hsr hx μ hv).mul continuousOn_const) hpt hBs
  have hI : ∑' μ, I μ * fastMonomial w μ = ∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ)) := by
    have h1 : (fun μ => I μ * fastMonomial w μ) = fun μ => ∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ :=
      funext fun μ => (intervalIntegral.integral_mul_const _ _).symm
    rw [h1, hsum.tsum_eq]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hw4 : ‖w‖ < 4 * amp := by linarith
    exact (ftT_inputUnit_eval χ hx (ftT_ray_mem hv hs) hamp hw4).tsum_eq
  unfold ftPhi ftF mixedInputCoordinate
  rw [show (fun μ => (χ.inputConstant μ x + v * I μ) * fastMonomial w μ) =
      fun μ => χ.inputConstant μ x * fastMonomial w μ + v * (I μ * fastMonomial w μ) from
    funext fun μ => by ring]
  rw [Summable.tsum_add hs1 (hs2.mul_left v), tsum_mul_left, hI]

end Radial

section Identities

/-- The constant equation of the charts as an identity of functions of the layers. -/
private theorem ftF_identity (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ Φ.amplitude / 2) {Cf : ℝ}
    (hfb : ∀ μ, ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤ Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) :
    ∑' μ, (mixedChartImbalance S μ : ℂ) * (Φ.chart Nc M hN hM).inputConstant μ x * fastMonomial w μ +
        (x.1 - x.2.1) * ftF (Φ.chart Nc M hN hM) x w +
        ftG S x.2.2 w 0 * ftPsi (Φ.chart Nc M hN hM) x w 0 =
      ftRf S Nc (Φ.chart Nc M hN hM) x w := by
  classical
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsr := S.stateRadius_positive
  have h0 : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by simpa using Φ.state_positive
  set G0 : ComplexSpace (S.left.count + S.right.count) → ℂ := fun w' => ftG S x.2.2 w' 0 * ftPsi χ x w' 0
  have hG0 : AnalyticOnNhd ℂ G0 (Metric.ball 0 (4 * Φ.amplitude)) :=
    ((ftG_analytic_w S h hη (by simpa using hsr)).mono (Metric.ball_subset_ball (by linarith))).mul
      (ftPsi_analytic χ hamp hx h0)
  have hw4 : ‖w‖ < 4 * Φ.amplitude := by linarith
  have hT := ftT_taylor_of_analytic hG0 hw4
  have hfa : Summable (fun μ => ‖χ.inputConstant μ x‖ * (2 * (Φ.amplitude / 2)) ^ additiveFastDegree μ) :=
    ftT_summable_of_geom (by positivity) (by positivity) (by linarith) hfb
  have hfi := ftImbalance_summable rfl (by positivity) hfa
  have hs1 : Summable (fun μ => (mixedChartImbalance S μ : ℂ) * χ.inputConstant μ x * fastMonomial w μ) :=
    ftT_series_summable (by positivity) _ hfi hw
  have hfa' : Summable (fun μ => ‖χ.inputConstant μ x‖ * (Φ.amplitude / 2) ^ additiveFastDegree μ) :=
    ftT_summable_of_geom (by positivity) (by positivity) (by linarith) hfb
  have hs2 : Summable (fun μ => χ.inputConstant μ x * fastMonomial w μ) := ftT_series_summable (by positivity) _ hfa' hw
  have hG0w : G0 w = ftG S x.2.2 w 0 * ftPsi χ x w 0 := rfl
  rw [← hG0w, ← hT.tsum_eq]
  unfold ftF
  rw [← tsum_mul_left, ← Summable.tsum_add hs1 (hs2.mul_left _), ← Summable.tsum_add (hs1.add (hs2.mul_left _)) hT.summable]
  unfold ftRf
  refine tsum_congr fun μ => ?_
  by_cases hμ : mixedChartRightCharge S μ < Nc
  · have hid := ftT_constant_identity h Φ hN hM hx hη μ hμ
    have hnot : μ ∉ ftRightTail S Nc := fun hm => hm hμ
    rw [if_neg hnot, zero_mul]
    have hG0c : multiTaylorCoefficient G0 μ = multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
        Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ := rfl
    rw [hG0c]
    have : (mixedChartImbalance S μ : ℂ) * χ.inputConstant μ x * fastMonomial w μ +
        (x.1 - x.2.1) * (χ.inputConstant μ x * fastMonomial w μ) +
        multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
          Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ * fastMonomial w μ =
        (((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1) * χ.inputConstant μ x +
          multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
            Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ) * fastMonomial w μ := by ring
    rw [this, hid, neg_add_cancel, zero_mul]
  · have hm : μ ∈ ftRightTail S Nc := hμ
    rw [if_pos hm, χ.constant_support μ x hμ]
    ring

/-- The input equation of the charts as an identity of functions of the layers and the state. -/
private theorem ftH_identity (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ Φ.amplitude) {σ : ℂ}
    (hσ : ‖σ‖ < 2 * Φ.stateRadius) :
    ftDH (Φ.chart Nc M hN hM) x w σ - x.1 * σ * ftHv (Φ.chart Nc M hN hM) x w σ +
        ftGH S (Φ.chart Nc M hN hM) x σ w =
      ftBetaE (Φ.chart Nc M hN hM) x w + ftRH S Nc (Φ.chart Nc M hN hM) x w σ := by
  classical
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsi := Φ.state_inside
  have hsp := Φ.state_positive
  have hσ4 : ‖σ‖ < 4 * Φ.stateRadius := by linarith
  have hσS : ‖σ‖ < S.stateRadius := by linarith
  have hw4 : ‖w‖ < 4 * Φ.amplitude := by linarith
  -- the function `g_v + g H_v`
  have hgv : AnalyticOnNhd ℂ (fun w' => deriv (fun z => ftG S x.2.2 w' z) σ) (Metric.ball 0 (4 * Φ.amplitude)) :=
    (ftGv_analytic h hη hσS).mono (Metric.ball_subset_ball (by linarith))
  have hg : AnalyticOnNhd ℂ (fun w' => ftG S x.2.2 w' σ) (Metric.ball 0 (4 * Φ.amplitude)) :=
    (ftG_analytic_w S h hη hσS).mono (Metric.ball_subset_ball (by linarith))
  have hHv := ftHv_analytic χ hamp hx hσ4
  have hGH : AnalyticOnNhd ℂ (ftGH S χ x σ) (Metric.ball 0 (4 * Φ.amplitude)) := hgv.add (hg.mul hHv)
  have hT := ftT_taylor_of_analytic hGH hw4
  have hcoef : ∀ μ, multiTaylorCoefficient (ftGH S χ x σ) μ =
      multiTaylorCoefficient (fun w' => deriv (fun z => ftG S x.2.2 w' z) σ) μ +
        multiTaylorCoefficient (fun w' => ftG S x.2.2 w' σ * ftHv χ x w' σ) μ :=
    fun μ => multiTaylorCoefficient_add (by positivity) hgv (hg.mul hHv) μ
  -- summabilities
  have hH := ftInputLog_summable χ hamp hx hσ4
  have hH2 : Summable (fun μ => ‖χ.inputLog μ (x, σ)‖ * (2 * Φ.amplitude) ^ additiveFastDegree μ) := by
    refine Summable.of_nonneg_of_le (fun μ => by positivity) (fun μ => ?_) hH
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
  have hDHs := ftImbalance_summable rfl hamp.le hH2
  have hs1 : Summable (fun μ => (mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, σ) * fastMonomial w μ) :=
    ftT_series_summable hamp.le _ hDHs hw
  have hs2 : Summable (fun μ => deriv (fun z => χ.inputLog μ (x, z)) σ * fastMonomial w μ) :=
    ftT_series_summable (by positivity) _ (ftHv_summable χ hamp hx hσ4) hw4.le
  have hβs : Summable (fun μ => ‖χ.beta μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun μ => by positivity)
      (fun μ => mul_le_mul_of_nonneg_right (χ.beta_bound μ x hx) (by positivity)) χ.beta_summable
  have hs3 : Summable (fun μ => χ.beta μ x * fastMonomial w μ) := ftT_series_summable (by positivity) _ hβs hw4.le
  have hs4 : Summable (fun μ => (if μ ∈ ftRightTail S Nc then multiTaylorCoefficient (ftGH S χ x σ) μ else 0) *
      fastMonomial w μ) := by
    refine Summable.of_norm_bounded (hT.summable.norm) fun μ => ?_
    split_ifs
    · simp
    · simp only [zero_mul, norm_zero]; exact norm_nonneg _
  unfold ftDH ftHv ftBetaE ftRH
  rw [← hT.tsum_eq, ← tsum_mul_left, ← Summable.tsum_sub hs1 (hs2.mul_left _), ← Summable.tsum_add (hs1.sub (hs2.mul_left _)) hT.summable,
    ← Summable.tsum_add hs3 hs4]
  refine tsum_congr fun μ => ?_
  by_cases hμ : mixedChartRightCharge S μ < Nc
  · have hid := ftT_input_identity h Φ hN hM hx hη hσ4 μ hμ
    have hnot : μ ∉ ftRightTail S Nc := fun hm => hm hμ
    rw [if_neg hnot, zero_mul, add_zero, hcoef μ]
    have : (mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, σ) * fastMonomial w μ -
        x.1 * σ * (deriv (fun z => χ.inputLog μ (x, z)) σ * fastMonomial w μ) +
        (multiTaylorCoefficient (fun w' => deriv (fun z => ftG S x.2.2 w' z) σ) μ +
          multiTaylorCoefficient (fun w' => ftG S x.2.2 w' σ * ftHv χ x w' σ) μ) * fastMonomial w μ =
        ((mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, σ) -
          x.1 * σ * deriv (fun z => χ.inputLog μ (x, z)) σ +
          multiTaylorCoefficient (fun w' => deriv (fun z => ftG S x.2.2 w' z) σ) μ +
          multiTaylorCoefficient (fun w' => ftG S x.2.2 w' σ * ftHv χ x w' σ) μ) * fastMonomial w μ := by ring
    rw [this]
    have hid' : (mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, σ) -
        x.1 * σ * deriv (fun z => χ.inputLog μ (x, z)) σ =
        χ.beta μ x - multiTaylorCoefficient (fun w' => deriv (fun z => ftG S x.2.2 w' z) σ) μ -
          multiTaylorCoefficient (fun w' => ftG S x.2.2 w' σ * ftHv χ x w' σ) μ := hid
    rw [hid']
    ring
  · have hm : μ ∈ ftRightTail S Nc := hμ
    rw [if_pos hm]
    have hH0 : ∀ z, χ.inputLog μ (x, z) = 0 := fun z => χ.input_support μ x z hμ
    have hfun : (fun z => χ.inputLog μ (x, z)) = fun _ => 0 := funext hH0
    have hβ0 : χ.beta μ x = 0 := by
      refine χ.beta_support μ x ?_
      by_cases hb : mixedChartImbalance S μ = 0
      · right; left
        intro hA
        apply hμ
        have : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
          unfold mixedChartImbalance at hb; linarith
        rw [this]; exact hA
      · left; exact hb
    rw [hH0, hfun, hβ0, deriv_const]
    ring

end Identities

/-! ### Library part R: the input conjugacy defect -/

section Defect

variable {N M : ℕ} {amp sr pr : ℝ}

private theorem ftDH_hasDerivAt_v (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    HasDerivAt (fun v' => ftDH χ x w v')
      (∑' μ, deriv (fun v' => (mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, v')) v * fastMonomial w μ) v := by
  have hB : Summable (fun μ => ‖(mixedChartImbalance S μ : ℂ) * (χ.inputMajorant μ : ℂ)‖ * amp ^ additiveFastDegree μ) := by
    refine ftImbalance_summable rfl hamp.le ?_
    refine Summable.of_nonneg_of_le (fun μ => by positivity) (fun μ => ?_) χ.input_summable
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χ.majorants_nonnegative μ).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (χ.majorants_nonnegative μ).2
  refine ftT_series_deriv_v hamp (by positivity) (fun μ v' => (mixedChartImbalance S μ : ℂ) * χ.inputLog μ (x, v'))
    (fun μ => (ftT_inputLog_differentiable χ hx μ).const_mul _)
    (fun μ => ‖(mixedChartImbalance S μ : ℂ) * (χ.inputMajorant μ : ℂ)‖) (fun μ v' hv' => ?_)
    (by simpa using hB) hw hv
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χ.majorants_nonnegative μ).2]
  exact mul_le_mul_of_nonneg_left (χ.input_bound μ x v' hx (by simpa [Metric.mem_ball, dist_zero_right] using hv'))
    (norm_nonneg _)

private theorem ftPsi_continuousOn_ray (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < 4 * amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    ContinuousOn (fun s : ℝ => ftPsi χ x w (v * (s : ℂ))) (Icc 0 1) := by
  intro s hs
  have h := (ftPsi_hasDerivAt_v χ hamp hsr hx hw (ftT_ray_mem hv hs)).continuousAt
  have hc : Continuous (fun s : ℝ => v * (s : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  exact (ContinuousAt.comp (f := fun s : ℝ => v * (s : ℂ)) h hc.continuousAt).continuousWithinAt

private theorem ftDH_continuousOn_ray (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    ContinuousOn (fun s : ℝ => ftDH χ x w (v * (s : ℂ))) (Icc 0 1) := by
  intro s hs
  have h := (ftDH_hasDerivAt_v χ hamp hsr hx hw (ftT_ray_mem hv hs)).continuousAt
  have hc : Continuous (fun s : ℝ => v * (s : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  exact (ContinuousAt.comp (f := fun s : ℝ => v * (s : ℂ)) h hc.continuousAt).continuousWithinAt

end Defect

/-- The defect of the input conjugacy `ΔΦ + (-c v + g) Φ_v - (-c + β) Φ`: the omitted right charges of the constant
equation, plus the radial integral of the input unit times the omitted right charges of the input equation and the
difference of the balanced series and the scalar detuning. -/
private theorem ftE_identity (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc)
    (hM : 1 ≤ M) {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ Φ.amplitude / 2) {v : ℂ}
    (hv : ‖v‖ < 2 * Φ.stateRadius) {Cf : ℝ}
    (hfb : ∀ μ, ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤ Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) :
    ftDPhi (Φ.chart Nc M hN hM) x w v + (-x.1 * v + ftG S x.2.2 w v) * ftPsi (Φ.chart Nc M hN hM) x w v -
        (-x.1 + x.2.1) * ftPhi (Φ.chart Nc M hN hM) x w v =
      ftRf S Nc (Φ.chart Nc M hN hM) x w + v * ∫ s in (0 : ℝ)..1,
        ftPsi (Φ.chart Nc M hN hM) x w (v * (s : ℂ)) *
          (ftBetaE (Φ.chart Nc M hN hM) x w - x.2.1 + ftRH S Nc (Φ.chart Nc M hN hM) x w (v * (s : ℂ))) := by
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsi := Φ.state_inside
  have hsp := Φ.state_positive
  have hv4 : ‖v‖ < 4 * Φ.stateRadius := by linarith
  have hw1 : ‖w‖ ≤ Φ.amplitude := by linarith
  have hw2 : ‖w‖ < 2 * Φ.amplitude := by linarith
  have hw4 : ‖w‖ < 4 * Φ.amplitude := by linarith
  have hwa : ‖w‖ < Φ.amplitude := by linarith
  have hfa : Summable (fun μ => ‖χ.inputConstant μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    ftT_summable_of_geom (by positivity) hamp.le (by linarith) hfb
  -- (a) the derivation of the input coordinate
  set c : MixedFastIndex S → ℂ := fun μ => ((Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ : ℝ) : ℂ)
  have hc : Summable (fun μ => ‖c μ‖ * (2 * (Φ.amplitude / 2)) ^ additiveFastDegree μ) := by
    have := (ftT_summable_geom_deg (n := S.left.count + S.right.count) (q := 1 / 2) (by norm_num)
      (by norm_num)).mul_left (Real.exp (1 / 16))
    refine this.congr fun μ => ?_
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), show 2 * (Φ.amplitude / 2) = Φ.amplitude by ring, ftT_geom_half _ hamp]
  have hcB := ftImbalance_summable rfl (by positivity) hc
  have hpt : ∀ μ, ∀ s ∈ Icc (0 : ℝ) 1, ‖(mixedChartImbalance S μ : ℂ) *
      mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ‖ ≤
        ‖(mixedChartImbalance S μ : ℂ) * c μ‖ * (Φ.amplitude / 2) ^ additiveFastDegree μ := by
    intro μ s hs
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := ftInputUnit_bound χ hamp hx (ftT_ray_mem hv4 hs) μ
    have h2 := ftT_norm_fastMonomial_le (by positivity) w hw μ
    have hcn : ‖c μ‖ = Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_nonneg (by positivity)]
    rw [hcn]
    calc ‖(mixedChartImbalance S μ : ℂ)‖ * ‖mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ‖ * ‖fastMonomial w μ‖ =
        ‖(mixedChartImbalance S μ : ℂ)‖ * (‖mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ‖ * ‖fastMonomial w μ‖) := by
          ring
      _ ≤ ‖(mixedChartImbalance S μ : ℂ)‖ * ((Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) *
          (Φ.amplitude / 2) ^ additiveFastDegree μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have hsumI := hasSum_intervalIntegral_of_dominated
    (a := fun μ s => (mixedChartImbalance S μ : ℂ) * mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ)
    (fun μ => (continuousOn_const.mul (ftInputUnit_continuousOn χ hamp hsp hx μ hv4)).mul continuousOn_const)
    hpt hcB
  have hDPhi : ftDPhi χ x w v = (∑' μ, (mixedChartImbalance S μ : ℂ) * χ.inputConstant μ x * fastMonomial w μ) +
      v * ∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ)) * ftDH χ x w (v * (s : ℂ)) := by
    have hfi := ftImbalance_summable rfl (by positivity)
      (show Summable (fun μ => ‖χ.inputConstant μ x‖ * (2 * (Φ.amplitude / 2)) ^ additiveFastDegree μ) by
        rw [show 2 * (Φ.amplitude / 2) = Φ.amplitude by ring]; exact hfa)
    have hs1 : Summable (fun μ => (mixedChartImbalance S μ : ℂ) * χ.inputConstant μ x * fastMonomial w μ) :=
      ftT_series_summable (by positivity) _ hfi hw
    have hs2 : Summable (fun μ => ∫ s in (0 : ℝ)..1, (mixedChartImbalance S μ : ℂ) *
        mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ) := hsumI.summable
    unfold ftDPhi mixedInputCoordinate
    have hsplit : (fun μ => (mixedChartImbalance S μ : ℂ) * (χ.inputConstant μ x +
        v * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ) * fastMonomial w μ) =
        fun μ => (mixedChartImbalance S μ : ℂ) * χ.inputConstant μ x * fastMonomial w μ +
          v * ∫ s in (0 : ℝ)..1, (mixedChartImbalance S μ : ℂ) *
            mixedInputUnit χ.inputLog x (v * (s : ℂ)) μ * fastMonomial w μ := by
      funext μ
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      ring
    rw [hsplit, Summable.tsum_add hs1 (hs2.mul_left v), tsum_mul_left, hsumI.tsum_eq]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [← ftInputUnit_scale_sum χ hamp hx (ftT_ray_mem hv4 hs) hw2]
  -- (c) the input coordinate
  have hPhi := ftPhi_eq χ hamp hsp hx hv4 hw1 hfa
  -- (d) the field term along the ray
  set hfun : ℂ → ℂ := fun σ => (-x.1 * σ + ftG S x.2.2 w σ) * ftPsi χ x w σ with hfundef
  have hhd : ∀ σ : ℂ, ‖σ‖ < 2 * Φ.stateRadius → HasDerivAt hfun
      ((-x.1 + deriv (fun z => ftG S x.2.2 w z) σ) * ftPsi χ x w σ +
        (-x.1 * σ + ftG S x.2.2 w σ) * (ftPsi χ x w σ * ftHv χ x w σ)) σ := by
    intro σ hσ
    have hσS : ‖σ‖ < S.stateRadius := by linarith
    have h1 : HasDerivAt (fun σ => -x.1 * σ + ftG S x.2.2 w σ) (-x.1 + deriv (fun z => ftG S x.2.2 w z) σ) σ := by
      have := ((hasDerivAt_id' σ).const_mul (-x.1)).add (ftG_hasDerivAt_v h hη (w := w) (by linarith) hσS)
      convert this using 1; ring
    exact h1.mul (ftPsi_hasDerivAt_v χ hamp hsp hx hw4 (by linarith))
  have hdiff : DifferentiableOn ℂ hfun (Metric.ball 0 (2 * Φ.stateRadius)) := fun σ hσ =>
    (hhd σ (by simpa [Metric.mem_ball, dist_zero_right] using hσ)).differentiableAt.differentiableWithinAt
  have hray := sub_eq_mul_integral_deriv_comp_mul hdiff hv
  have hfun0 : hfun 0 = ftG S x.2.2 w 0 * ftPsi χ x w 0 := by simp [hfundef]
  -- integrability
  have hcontΨ := ftPsi_continuousOn_ray χ hamp hsp hx hw4 hv4
  have hcontD := ftDH_continuousOn_ray χ hamp hsp hx hwa hv4
  have hcontd : ContinuousOn (fun s : ℝ => deriv hfun (v * (s : ℂ))) (Icc 0 1) := by
    refine ((hdiff.deriv Metric.isOpen_ball).continuousOn).comp
      ((continuous_const.mul Complex.continuous_ofReal).continuousOn) fun s hs => ?_
    simpa [Metric.mem_ball, dist_zero_right] using ftT_ray_mem hv hs
  have hI1 : IntervalIntegrable (fun s : ℝ => ftPsi χ x w (v * (s : ℂ)) * ftDH χ x w (v * (s : ℂ)))
      MeasureTheory.volume 0 1 := (hcontΨ.mul hcontD).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun s : ℝ => deriv hfun (v * (s : ℂ))) MeasureTheory.volume 0 1 :=
    hcontd.intervalIntegrable_of_Icc zero_le_one
  have hI3 : IntervalIntegrable (fun s : ℝ => ftPsi χ x w (v * (s : ℂ))) MeasureTheory.volume 0 1 :=
    hcontΨ.intervalIntegrable_of_Icc zero_le_one
  have hJ : (∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ)) * ftDH χ x w (v * (s : ℂ))) +
      (∫ s in (0 : ℝ)..1, deriv hfun (v * (s : ℂ))) + (x.1 - x.2.1) * ∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ)) =
      ∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ)) *
        (ftBetaE χ x w - x.2.1 + ftRH S Nc χ x w (v * (s : ℂ))) := by
    rw [← intervalIntegral.integral_add hI1 hI2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hI1.add hI2) (hI3.const_mul _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hσ : ‖v * (s : ℂ)‖ < 2 * Φ.stateRadius := ftT_ray_mem hv hs
    have hFH := ftH_identity h Φ hN hM hx hη hw1 hσ
    rw [(hhd _ hσ).deriv]
    unfold ftGH at hFH
    linear_combination ftPsi χ x w (v * (s : ℂ)) * hFH
  have hFf := ftF_identity h Φ hN hM hx hη hw hfb
  have hhv : hfun v = (-x.1 * v + ftG S x.2.2 w v) * ftPsi χ x w v := rfl
  rw [hDPhi, hPhi, ← hhv, show hfun v = hfun 0 + (hfun v - hfun 0) by ring, hray, hfun0, ← hJ, ← hFf]
  ring

/-! ### Library part T: the input coordinate along a segment of the path -/

private theorem ftW_analyticAt (S : MixedSpec) (L θ : ℂ) (pt : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun θ' => ftW S L θ' pt) θ := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [ftW, Fin.append_left]
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
  · simp only [ftW, Fin.append_right]
    exact analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp)

/-- The chain rule for a function of two complex variables along a real curve, from its partial derivatives. -/
private theorem ftT_chain2 {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p) {d1 d2 : ℂ}
    (h1 : HasDerivAt (fun a => F (a, p.2)) d1 p.1) (h2 : HasDerivAt (fun b => F (p.1, b)) d2 p.2)
    {γ : ℝ → ℂ × ℂ} {γ' : ℂ × ℂ} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ γ' s t) (hγt : γ t = p) :
    HasDerivWithinAt (fun τ => F (γ τ)) (d1 * γ'.1 + d2 * γ'.2) s t := by
  have hD := hF.hasFDerivAt
  set D := fderiv ℂ F p
  have e1 : D (1, 0) = d1 := by
    have hin : HasDerivAt (fun a : ℂ => ((a, p.2) : ℂ × ℂ)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have := HasFDerivAt.comp_hasDerivAt_of_eq p.1 hD hin (by simp)
    exact this.unique h1
  have e2 : D (0, 1) = d2 := by
    have hin : HasDerivAt (fun b : ℂ => ((p.1, b) : ℂ × ℂ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have := HasFDerivAt.comp_hasDerivAt_of_eq p.2 hD hin (by simp)
    exact this.unique h2
  have hR := (hD.restrictScalars ℝ).comp_hasDerivWithinAt_of_eq t hγ hγt.symm
  have hsplit : γ' = γ'.1 • ((1 : ℂ), (0 : ℂ)) + γ'.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have heq : (D.restrictScalars ℝ) γ' = d1 * γ'.1 + d2 * γ'.2 := by
    rw [ContinuousLinearMap.coe_restrictScalars']
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]
    ring
  exact hR.congr_deriv heq

section Segment

variable {N M : ℕ} {amp sr pr : ℝ}

/-- The joint bound of the input coordinate coefficients on the state disk. -/
private def ftPhiMajorant (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S) (μ : MixedFastIndex S) : ℝ :=
  ‖χ.inputConstant μ x‖ + 4 * sr * (Real.exp (1 / 16) * ((2 * amp)⁻¹) ^ additiveFastDegree μ)

private theorem ftPhiMajorant_summable (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ)) :
    Summable (fun μ => ftPhiMajorant χ x μ * amp ^ additiveFastDegree μ) := by
  have h2 := ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (q := 1 / 2) (by norm_num)
    (by norm_num)).mul_left (4 * sr * Real.exp (1 / 16)))
  refine (hf.add h2).congr fun μ => ?_
  unfold ftPhiMajorant
  have := ftT_geom_half (m := S.left.count + S.right.count) amp hamp (4 * sr * Real.exp (1 / 16)) μ
  rw [add_mul, ← this]
  ring

private theorem ftPhiCoeff_summable (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ)) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    Summable (fun μ => ‖mixedInputCoordinate χ.inputLog χ.inputConstant x v μ‖ * amp ^ additiveFastDegree μ) := by
  refine Summable.of_nonneg_of_le (fun μ => by positivity) (fun μ => mul_le_mul_of_nonneg_right ?_ (by positivity))
    (ftPhiMajorant_summable χ hamp hf)
  refine (ftInputCoordinate_bound χ hamp hx μ hv).trans ?_
  unfold ftPhiMajorant
  gcongr

/-- The input coordinate along the path is holomorphic in the fast time and the state. -/
private theorem ftPhi_path_analytic (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ)) (L : ℂ)
    (pt : MixedCoefficientPoint S) {q : ℂ × ℂ} (hq1 : ‖ftW S L q.1 pt‖ < amp) (hq2 : ‖q.2‖ < 4 * sr) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => ftPhi χ x (ftW S L q.1 pt) q.2) q := by
  have hJ := ftT_joint_series_prod (ρ := amp) (R := 4 * sr) hamp (by positivity)
    (fun μ v => mixedInputCoordinate χ.inputLog χ.inputConstant x v μ)
    (fun μ v hv => (ftInputCoordinate_hasDerivAt χ hamp hsr hx μ
      (by simpa [Metric.mem_ball, dist_zero_right] using hv)).differentiableAt.differentiableWithinAt)
    (ftPhiMajorant χ x) (fun μ v hv => by
      refine (ftInputCoordinate_bound χ hamp hx μ (by simpa [Metric.mem_ball, dist_zero_right] using hv)).trans ?_
      unfold ftPhiMajorant
      have : ‖v‖ ≤ 4 * sr := by
        have := (show v ∈ Metric.ball (0 : ℂ) (4 * sr) from hv); rw [Metric.mem_ball, dist_zero_right] at this
        exact this.le
      gcongr) (ftPhiMajorant_summable χ hamp hf)
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      (Fin.snoc (ftW S L q.1 pt) q.2 : ComplexSpace (S.left.count + S.right.count + 1))) q := by
    have : (fun q : ℂ × ℂ => (Fin.snoc (ftW S L q.1 pt) q.2 : ComplexSpace (S.left.count + S.right.count + 1))) =
        fun q => ftT_snocCLM _ (ftW S L q.1 pt) + q.2 • Pi.single (Fin.last _) (1 : ℂ) :=
      funext fun q => ftT_snoc_affine q.2 (ftW S L q.1 pt)
    rw [this]
    exact (((ftT_snocCLM _).analyticAt _).comp ((ftW_analyticAt S L q.1 pt).comp analyticAt_fst)).add
      (analyticAt_snd.smul analyticAt_const)
  have hmem : (Fin.snoc (ftW S L q.1 pt) q.2 : ComplexSpace (S.left.count + S.right.count + 1)) ∈
      ftT_prodRegion _ amp (4 * sr) := by
    refine ⟨?_, by simpa [Fin.snoc_last] using hq2⟩
    rw [ftT_snoc_init]; exact hq1
  refine (AnalyticAt.comp (f := fun q : ℂ × ℂ =>
      (Fin.snoc (ftW S L q.1 pt) q.2 : ComplexSpace (S.left.count + S.right.count + 1))) (hJ _ hmem) hs).congr (Filter.Eventually.of_forall fun q' => ?_)
  simp only [Function.comp, ftPhi, Fin.snoc_last, ftT_snoc_init]

private theorem ftPhi_hasDerivAt_v (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    HasDerivAt (fun v' => ftPhi χ x w v') (ftPsi χ x w v) v := by
  have hd := ftT_series_deriv_v (ρ := amp) (R := 4 * sr) hamp (by positivity)
    (fun μ v => mixedInputCoordinate χ.inputLog χ.inputConstant x v μ)
    (fun μ v hv => (ftInputCoordinate_hasDerivAt χ hamp hsr hx μ
      (by simpa [Metric.mem_ball, dist_zero_right] using hv)).differentiableAt.differentiableWithinAt)
    (ftPhiMajorant χ x) (fun μ v hv => by
      refine (ftInputCoordinate_bound χ hamp hx μ (by simpa [Metric.mem_ball, dist_zero_right] using hv)).trans ?_
      unfold ftPhiMajorant
      have : ‖v‖ ≤ 4 * sr := by
        have := (show v ∈ Metric.ball (0 : ℂ) (4 * sr) from hv); rw [Metric.mem_ball, dist_zero_right] at this
        exact this.le
      gcongr) (ftPhiMajorant_summable χ hamp hf) hw hv
  have hderiv : ∀ μ, deriv (fun v => mixedInputCoordinate χ.inputLog χ.inputConstant x v μ) v =
      mixedInputUnit χ.inputLog x v μ := fun μ => (ftInputCoordinate_hasDerivAt χ hamp hsr hx μ hv).deriv
  simp only [hderiv] at hd
  have hw4 : ‖w‖ < 4 * amp := by linarith
  rw [(ftT_inputUnit_eval χ hx hv hamp hw4).tsum_eq] at hd
  exact hd

/-- The fast-time derivative of the input coordinate along a segment, in the direction of the segment and of the state. -/
private theorem ftU_hasDerivWithinAt (χ : MixedFastChart S N M amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * pr))
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ)) {L c : ℂ}
    {pt : MixedCoefficientPoint S} {θa θb : ℂ} {ζ : ℝ → ℂ} (hseg : FtSegment S L c pt θa θb ζ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hw : ‖ftW S L (θa + (τ : ℂ) * (θb - θa)) pt‖ < amp) (hζ : ‖ζ τ‖ < 4 * sr) :
    HasDerivWithinAt (fun τ : ℝ => ftPhi χ x (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt) (ζ τ))
      ((θb - θa) * (ftDPhi χ x (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt) (ζ τ) +
        ftPsi χ x (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt) (ζ τ) *
          (-c * ζ τ + ftG S pt.2.2.2 (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt) (ζ τ)))) (Icc 0 1) τ := by
  have hFd : DifferentiableAt ℂ (fun q : ℂ × ℂ => ftPhi χ x (ftW S L q.1 pt) q.2)
      (θa + (τ : ℂ) * (θb - θa), ζ τ) :=
    (ftPhi_path_analytic χ hamp hsr hx hf L pt (q := (θa + (τ : ℂ) * (θb - θa), ζ τ)) hw hζ).differentiableAt
  have hΦs := ftPhiCoeff_summable χ hamp hx hf hζ
  have h1 := ftPath_series_deriv hamp (fun μ => mixedInputCoordinate χ.inputLog χ.inputConstant x (ζ τ) μ) hΦs L
    (θa + (τ : ℂ) * (θb - θa)) pt hw
  have h2 := ftPhi_hasDerivAt_v χ hamp hsr hx hf hw hζ
  have hlin : HasDerivWithinAt (fun τ : ℝ => θa + (τ : ℂ) * (θb - θa)) (θb - θa) (Icc 0 1) τ := by
    have := ((hasDerivAt_id τ).ofReal_comp.mul_const (θb - θa)).const_add θa
    simpa using this.hasDerivWithinAt
  have hγ : HasDerivWithinAt (fun τ : ℝ => ((θa + (τ : ℂ) * (θb - θa), ζ τ) : ℂ × ℂ))
      ((θb - θa, (θb - θa) * (-c * ζ τ + ftG S pt.2.2.2 (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt) (ζ τ))) : ℂ × ℂ)
      (Icc 0 1) τ := hlin.prodMk (hseg τ hτ).2
  have hc := ftT_chain2 hFd h1 h2 hγ rfl
  refine hc.congr_deriv ?_
  unfold ftDPhi
  ring

end Segment

/-! ### Library part U: bounds of the input conjugacy defect along the path -/

/-- The geometric constant of the tail bounds. -/
private def ftKgeo (S : MixedSpec) : ℝ := ∑' μ : MixedFastIndex S, (1 / 4 : ℝ) ^ additiveFastDegree μ

private theorem ftKgeo_nonneg (S : MixedSpec) : 0 ≤ ftKgeo S := tsum_nonneg fun _ => by positivity

private theorem ftT_geom_le {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    ∑' μ : Fin m → ℕ, q ^ additiveFastDegree μ ≤ ∑' μ : Fin m → ℕ, (1 / 4 : ℝ) ^ additiveFastDegree μ :=
  Summable.tsum_le_tsum (fun μ => pow_le_pow_left₀ hq0 hq _) (ftT_summable_geom_deg hq0 (by linarith))
    (ftT_summable_geom_deg (by norm_num) (by norm_num))

/-- The state-derivative constant of the input residual. -/
private def ftCGH (S : MixedSpec) (sr : ℝ) : ℝ := 4 * S.field.bound / S.stateRadius + S.field.bound / (16 * sr)

private theorem ftCGH_nonneg (S : MixedSpec) {sr : ℝ} (hsr : 0 < sr) : 0 ≤ ftCGH S sr := by
  have := S.field.bound_positive; have := S.stateRadius_positive
  unfold ftCGH; positivity

section Tails

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
private theorem ftRf_path_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {L θ : ℂ} {pt : MixedCoefficientPoint S}
    (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) :
    ‖ftRf S Nc (Φ.chart Nc M hN hM) x (ftW S L θ pt)‖ ≤
      S.field.bound * Real.exp (1 / 16) * Real.exp (-((Nc : ℝ) * (L - θ).re)) * ftKgeo S := by
  classical
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsr := S.stateRadius_positive
  have hB := S.field.bound_positive
  have h0 : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by simpa using Φ.state_positive
  set G0 : ComplexSpace (S.left.count + S.right.count) → ℂ := fun w' => ftG S x.2.2 w' 0 * ftPsi χ x w' 0
  have hG0 : AnalyticOnNhd ℂ G0 (Metric.ball 0 (4 * Φ.amplitude)) :=
    ((ftG_analytic_w S h hη (by simpa using hsr)).mono (Metric.ball_subset_ball (by linarith))).mul
      (ftPsi_analytic χ hamp hx h0)
  have hball : Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count)) (2 * Φ.amplitude) ⊆
      Metric.ball 0 (4 * Φ.amplitude) := Metric.closedBall_subset_ball (by linarith)
  have hMb : ∀ X ∈ Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count)) (2 * Φ.amplitude),
      ‖G0 X‖ ≤ S.field.bound * Real.exp (1 / 16) := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    rw [norm_mul]
    exact mul_le_mul (ftG_norm_le h hη (by linarith) (by simpa using hsr))
      (ftPsi_norm_le χ hamp hx h0 (by linarith)) (norm_nonneg _) hB.le
  have hT : ∀ μ ∈ ftRightTail S Nc, ‖fastMonomial (ftW S L θ pt) μ‖ ≤
      Real.exp (-((Nc : ℝ) * (L - θ).re)) * ‖fastAmplitudes pt‖ ^ additiveFastDegree μ := by
    intro μ hμ
    refine ftW_monomial_le_right h L θ pt hθ hLθ μ ?_
    have : ¬ mixedChartRightCharge S μ < Nc := hμ
    push_neg at this
    exact_mod_cast this
  have htail := ftT_tail_bound hG0 (by positivity) hball hMb (norm_nonneg _) (by linarith) (ftRightTail S Nc)
    (ftW S L θ pt) (Real.exp_pos _).le hT
  have hq : ‖fastAmplitudes pt‖ / (2 * Φ.amplitude) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hgeo := ftT_geom_le (m := S.left.count + S.right.count) (by positivity) hq
  unfold ftRf
  refine htail.2.trans ?_
  have hpos : 0 ≤ S.field.bound * Real.exp (1 / 16) * Real.exp (-((Nc : ℝ) * (L - θ).re)) := by positivity
  calc S.field.bound * Real.exp (1 / 16) * Real.exp (-((Nc : ℝ) * (L - θ).re)) *
        ∑' μ : MixedFastIndex S, (‖fastAmplitudes pt‖ / (2 * Φ.amplitude)) ^ additiveFastDegree μ
      ≤ S.field.bound * Real.exp (1 / 16) * Real.exp (-((Nc : ℝ) * (L - θ).re)) * ftKgeo S :=
        mul_le_mul_of_nonneg_left hgeo hpos

include h in
private theorem ftGH_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {σ : ℂ} (hσ : ‖σ‖ < 2 * Φ.stateRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 2 * Φ.amplitude) :
    ‖ftGH S (Φ.chart Nc M hN hM) x σ w‖ ≤ ftCGH S Φ.stateRadius := by
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsi := Φ.state_inside
  have hsp := Φ.state_positive
  have hB := S.field.bound_positive
  have hwP : ‖w‖ < S.profileRadius := by linarith
  have hσS : ‖σ‖ < S.stateRadius := by linarith
  -- the state derivative of the field
  have hgv : ‖deriv (fun z => ftG S x.2.2 w z) σ‖ ≤ 4 * S.field.bound / S.stateRadius := by
    have hd := ftT_deriv_bound (R := S.stateRadius) (B := S.field.bound) (b := fun z => ftG S x.2.2 w z)
      (fun z hz => (ftG_hasDerivAt_v h hη hwP (by simpa [Metric.mem_ball, dist_zero_right] using hz)).differentiableAt
        |>.differentiableWithinAt)
      (fun z hz => ftG_norm_le h hη hwP (by simpa [Metric.mem_ball, dist_zero_right] using hz)) hσS
    refine hd.trans ?_
    rw [div_le_div_iff₀ (by linarith) S.stateRadius_positive]
    nlinarith
  -- the state derivative of the input logarithm
  have hHv : ‖ftHv χ x w σ‖ ≤ 1 / (16 * Φ.stateRadius) := by
    have hσ4 : ‖σ‖ < 4 * Φ.stateRadius := by linarith
    set δ : ℝ := (4 * Φ.stateRadius - ‖σ‖) / 2 with hδdef
    have hδ : Φ.stateRadius ≤ δ := by rw [hδdef]; linarith
    have hδpos : 0 < δ := by linarith
    have hs := ftHv_summable χ hamp hx hσ4
    refine (ftT_tsum_norm_le (by positivity) _ hs (show ‖w‖ ≤ 4 * Φ.amplitude by linarith)).trans ?_
    have hle : ∀ κ, ‖deriv (fun z => χ.inputLog κ (x, z)) σ‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ ≤
        δ⁻¹ * (χ.inputMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ) := by
      intro κ
      have hd := ftT_deriv_bound (ftT_inputLog_differentiable χ hx κ)
        (fun z hz => χ.input_bound κ x z hx (by simpa [Metric.mem_ball, dist_zero_right] using hz)) hσ4
      rw [← hδdef] at hd
      calc ‖deriv (fun z => χ.inputLog κ (x, z)) σ‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ
          ≤ χ.inputMajorant κ / δ * (4 * Φ.amplitude) ^ additiveFastDegree κ :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = _ := by field_simp
    refine (Summable.tsum_le_tsum hle hs (χ.input_summable.mul_left _)).trans ?_
    rw [tsum_mul_left]
    have h16 := χ.input_small
    calc δ⁻¹ * ∑' κ, χ.inputMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ ≤ δ⁻¹ * (1 / 16) :=
          mul_le_mul_of_nonneg_left h16.le (by positivity)
      _ ≤ (Φ.stateRadius)⁻¹ * (1 / 16) := by gcongr
      _ = 1 / (16 * Φ.stateRadius) := by field_simp
  have hg := ftG_norm_le h hη hwP hσS
  unfold ftGH ftCGH
  calc ‖deriv (fun z => ftG S x.2.2 w z) σ + ftG S x.2.2 w σ * ftHv χ x w σ‖
      ≤ ‖deriv (fun z => ftG S x.2.2 w z) σ‖ + ‖ftG S x.2.2 w σ‖ * ‖ftHv χ x w σ‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 4 * S.field.bound / S.stateRadius + S.field.bound * (1 / (16 * Φ.stateRadius)) := by
        gcongr
    _ = _ := by field_simp

include h in
private theorem ftRH_path_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {L θ : ℂ} {pt : MixedCoefficientPoint S}
    (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) {σ : ℂ}
    (hσ : ‖σ‖ < 2 * Φ.stateRadius) :
    ‖ftRH S Nc (Φ.chart Nc M hN hM) x (ftW S L θ pt) σ‖ ≤
      ftCGH S Φ.stateRadius * Real.exp (-((Nc : ℝ) * (L - θ).re)) * ftKgeo S := by
  classical
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsi := Φ.state_inside
  have hsp := Φ.state_positive
  have hσ4 : ‖σ‖ < 4 * Φ.stateRadius := by linarith
  have hσS : ‖σ‖ < S.stateRadius := by linarith
  have hgv : AnalyticOnNhd ℂ (fun w' => deriv (fun z => ftG S x.2.2 w' z) σ) (Metric.ball 0 (4 * Φ.amplitude)) :=
    (ftGv_analytic h hη hσS).mono (Metric.ball_subset_ball (by linarith))
  have hg : AnalyticOnNhd ℂ (fun w' => ftG S x.2.2 w' σ) (Metric.ball 0 (4 * Φ.amplitude)) :=
    (ftG_analytic_w S h hη hσS).mono (Metric.ball_subset_ball (by linarith))
  have hGH : AnalyticOnNhd ℂ (ftGH S χ x σ) (Metric.ball 0 (4 * Φ.amplitude)) :=
    hgv.add (hg.mul (ftHv_analytic χ hamp hx hσ4))
  have hball : Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count)) (2 * Φ.amplitude) ⊆
      Metric.ball 0 (4 * Φ.amplitude) := Metric.closedBall_subset_ball (by linarith)
  have hMb : ∀ X ∈ Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count)) (2 * Φ.amplitude),
      ‖ftGH S χ x σ X‖ ≤ ftCGH S Φ.stateRadius := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    exact ftGH_bound h Φ hN hM hx hη hσ hX
  have hT : ∀ μ ∈ ftRightTail S Nc, ‖fastMonomial (ftW S L θ pt) μ‖ ≤
      Real.exp (-((Nc : ℝ) * (L - θ).re)) * ‖fastAmplitudes pt‖ ^ additiveFastDegree μ := by
    intro μ hμ
    refine ftW_monomial_le_right h L θ pt hθ hLθ μ ?_
    have : ¬ mixedChartRightCharge S μ < Nc := hμ
    push_neg at this
    exact_mod_cast this
  have htail := ftT_tail_bound hGH (by positivity) hball hMb (norm_nonneg _) (by linarith) (ftRightTail S Nc)
    (ftW S L θ pt) (Real.exp_pos _).le hT
  have hq : ‖fastAmplitudes pt‖ / (2 * Φ.amplitude) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hgeo := ftT_geom_le (m := S.left.count + S.right.count) (by positivity) hq
  unfold ftRH
  refine htail.2.trans ?_
  have hpos : 0 ≤ ftCGH S Φ.stateRadius * Real.exp (-((Nc : ℝ) * (L - θ).re)) :=
    mul_nonneg (ftCGH_nonneg S hsp) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left hgeo hpos

end Tails

/-! ### Library part V: the input coordinate along a segment, with the state kept in the chart disk -/

/-- The constant of the input conjugacy defect. -/
private def ftKin (S : MixedSpec) (sr : ℝ) : ℝ :=
  (S.field.bound * Real.exp (1 / 16) + 2 * sr * Real.exp (1 / 16) * ftCGH S sr) * ftKgeo S

private theorem ftKin_nonneg (S : MixedSpec) {sr : ℝ} (hsr : 0 < sr) : 0 ≤ ftKin S sr := by
  have := S.field.bound_positive
  unfold ftKin
  exact mul_nonneg (by have := ftCGH_nonneg S hsr; positivity) (ftKgeo_nonneg S)

section Path

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- Along the path the input conjugacy defect pays the omitted right charges. -/
private theorem ftE_path_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {Cf : ℝ}
    (hfb : ∀ μ, ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤ Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ)
    {L θ : ℂ} {pt : MixedCoefficientPoint S} (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re)
    (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2)
    (hβe : ftBetaE (Φ.chart Nc M hN hM) x (ftW S L θ pt) = x.2.1) {v : ℂ} (hv : ‖v‖ < 2 * Φ.stateRadius) :
    ‖ftDPhi (Φ.chart Nc M hN hM) x (ftW S L θ pt) v +
        (-x.1 * v + ftG S x.2.2 (ftW S L θ pt) v) * ftPsi (Φ.chart Nc M hN hM) x (ftW S L θ pt) v -
        (-x.1 + x.2.1) * ftPhi (Φ.chart Nc M hN hM) x (ftW S L θ pt) v‖ ≤
      ftKin S Φ.stateRadius * Real.exp (-((Nc : ℝ) * (L - θ).re)) := by
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hsp := Φ.state_positive
  have hw : ‖ftW S L θ pt‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h L θ pt hθ hLθ).trans hpt
  rw [ftE_identity h Φ hN hM hx hη hw hv hfb, hβe, sub_self]
  simp only [zero_add]
  set ε := Real.exp (-((Nc : ℝ) * (L - θ).re))
  have hRf := ftRf_path_bound h Φ hN hM hx hη hθ hLθ hpt
  have hint : ‖∫ s in (0 : ℝ)..1, ftPsi χ x (ftW S L θ pt) (v * (s : ℂ)) *
      ftRH S Nc χ x (ftW S L θ pt) (v * (s : ℂ))‖ ≤ Real.exp (1 / 16) * (ftCGH S Φ.stateRadius * ε * ftKgeo S) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => ftPsi χ x (ftW S L θ pt) (v * (s : ℂ)) * ftRH S Nc χ x (ftW S L θ pt) (v * (s : ℂ)))
      (C := Real.exp (1 / 16) * (ftCGH S Φ.stateRadius * ε * ftKgeo S)) (fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hσ := ftT_ray_mem hv ⟨hs.1.le, hs.2⟩
        rw [norm_mul]
        exact mul_le_mul (ftPsi_norm_le χ hamp hx (by linarith) (by linarith))
          (ftRH_path_bound h Φ hN hM hx hη hθ hLθ hpt hσ) (norm_nonneg _) (Real.exp_pos _).le)
    simpa using hb
  calc ‖ftRf S Nc χ x (ftW S L θ pt) + v * ∫ s in (0 : ℝ)..1, ftPsi χ x (ftW S L θ pt) (v * (s : ℂ)) *
        ftRH S Nc χ x (ftW S L θ pt) (v * (s : ℂ))‖
      ≤ ‖ftRf S Nc χ x (ftW S L θ pt)‖ + ‖v‖ * ‖∫ s in (0 : ℝ)..1, ftPsi χ x (ftW S L θ pt) (v * (s : ℂ)) *
        ftRH S Nc χ x (ftW S L θ pt) (v * (s : ℂ))‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ S.field.bound * Real.exp (1 / 16) * ε * ftKgeo S +
        2 * Φ.stateRadius * (Real.exp (1 / 16) * (ftCGH S Φ.stateRadius * ε * ftKgeo S)) := by
        gcongr
    _ = ftKin S Φ.stateRadius * ε := by unfold ftKin; ring

private theorem ftF_norm_le {N' M' : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N' M' amp sr pr) (hamp : 0 < amp)
    {x : MixedChartParameter S} {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ μ, ‖χ.inputConstant μ x‖ ≤ Cf * ((2 * amp)⁻¹) ^ additiveFastDegree μ)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ amp / 2) :
    ‖ftF χ x w‖ ≤ Cf * ftKgeo S := by
  have hs : Summable (fun μ => ‖χ.inputConstant μ x‖ * (amp / 2) ^ additiveFastDegree μ) :=
    ftT_summable_of_geom (by positivity) (by positivity) (by linarith) hfb
  refine (ftT_tsum_norm_le (by positivity) _ hs hw).trans ?_
  have hle : ∀ μ, ‖χ.inputConstant μ x‖ * (amp / 2) ^ additiveFastDegree μ ≤ Cf * (1 / 4) ^ additiveFastDegree μ := by
    intro μ
    calc ‖χ.inputConstant μ x‖ * (amp / 2) ^ additiveFastDegree μ
        ≤ Cf * ((2 * amp)⁻¹) ^ additiveFastDegree μ * (amp / 2) ^ additiveFastDegree μ :=
          mul_le_mul_of_nonneg_right (hfb μ) (by positivity)
      _ = Cf * (1 / 4) ^ additiveFastDegree μ := by
          rw [mul_assoc, ← mul_pow]; congr 2; field_simp; ring
  refine (Summable.tsum_le_tsum hle hs ((ftT_summable_geom_deg (by norm_num) (by norm_num)).mul_left Cf)).trans ?_
  rw [tsum_mul_left]; rfl

/-- The input coordinate is the state up to the input constant and an eighth of the state. -/
private theorem ftPhi_near {N' M' : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N' M' amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N' M' (4 * pr))
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ amp) {v : ℂ} (hv : ‖v‖ < 4 * sr) :
    ‖ftPhi χ x w v - ftF χ x w - v‖ ≤ ‖v‖ / 8 := by
  rw [ftPhi_eq χ hamp hsr hx hv hw hf]
  have hcont := ftPsi_continuousOn_ray χ hamp hsr hx (show ‖w‖ < 4 * amp by linarith) hv
  have hI : IntervalIntegrable (fun s : ℝ => ftPsi χ x w (v * (s : ℂ))) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have h1 : ftF χ x w + v * (∫ s in (0 : ℝ)..1, ftPsi χ x w (v * (s : ℂ))) - ftF χ x w - v =
      v * ∫ s in (0 : ℝ)..1, (ftPsi χ x w (v * (s : ℂ)) - 1) := by
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const]
    simp
    ring
  rw [h1, norm_mul]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => ftPsi χ x w (v * (s : ℂ)) - 1) (C := 1 / 8) (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact ftPsi_sub_one χ hamp hx (ftT_ray_mem hv ⟨hs.1.le, hs.2⟩) (by linarith))
  simp only [sub_zero, abs_one, mul_one] at hb
  calc ‖v‖ * ‖∫ s in (0 : ℝ)..1, (ftPsi χ x w (v * (s : ℂ)) - 1)‖ ≤ ‖v‖ * (1 / 8) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖v‖ / 8 := by ring

end Path

/-! ### Library part W: the input coordinate along a segment of the first half -/

section InputSegment

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

end InputSegment

/-! ### Library part Y: the coefficient algebra of the output conjugacy -/

private theorem ftT_fFP_sub {n : ℕ} (N : ℕ) (a b : (Fin n → ℕ) → ℂ) :
    finiteFastPolynomial N (fun μ => a μ - b μ) = finiteFastPolynomial N a - finiteFastPolynomial N b := by
  unfold finiteFastPolynomial
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_sub]

private theorem ftT_product_sub_left {n : ℕ} (a b c : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) :
    mixedCoefficientProduct (fun ν => a ν - b ν) c μ = mixedCoefficientProduct a c μ - mixedCoefficientProduct b c μ := by
  unfold mixedCoefficientProduct
  rw [ftT_fFP_sub, sub_mul, MvPolynomial.coeff_sub]

private theorem ftT_product_zero {n : ℕ} (a b : (Fin n → ℕ) → ℂ) :
    mixedCoefficientProduct a b 0 = a 0 * b 0 := by
  have hdeg : additiveFastDegree (0 : Fin n → ℕ) = 0 := by simp [additiveFastDegree]
  have hP : ∀ c : (Fin n → ℕ) → ℂ, finiteFastPolynomial 0 c = MvPolynomial.C (c 0) := by
    intro c
    unfold finiteFastPolynomial
    have huniv : ((Finset.univ : Finset (Fin n → Fin (0 + 1))).filter
        (fun μ => (∑ i, (μ i).val) ≤ 0)) = {fun _ => 0} := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.eq_zero (μ i)
      · intro hμ; subst hμ; simp
    rw [huniv, Finset.sum_singleton]
    have h0 : (fun i => ((fun _ : Fin n => (0 : Fin (0 + 1))) i).val) = (0 : Fin n → ℕ) := by
      funext i; simp
    have hz : (Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) : Fin n →₀ ℕ) = 0 := by ext; simp
    rw [h0, hz, ← MvPolynomial.C_apply]
  unfold mixedCoefficientProduct
  have hz : (Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) : Fin n →₀ ℕ) = 0 := by ext; simp
  rw [hdeg, hP, hP, ← MvPolynomial.C_mul, hz, MvPolynomial.coeff_C, if_pos rfl]

private theorem ftImbalance_add (S : MixedSpec) (a b : MixedFastIndex S) :
    mixedChartImbalance S (a + b) = mixedChartImbalance S a + mixedChartImbalance S b := by
  unfold mixedChartImbalance mixedChartRightCharge mixedChartLeftCharge mixedRightCost mixedLeftCost
  simp only [Bool.false_eq_true, if_false, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem ftLeftCharge_mono (h : S.damped = true) {a b : MixedFastIndex S} (hab : a ≤ b) :
    mixedChartLeftCharge S a ≤ mixedChartLeftCharge S b := by
  obtain ⟨hl, _⟩ := S.damped_rates h
  unfold mixedChartLeftCharge mixedLeftCost
  simp only [Bool.false_eq_true, if_false]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hl j).2.1.le
  exact_mod_cast hab _

section Algebra

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- The first fiber has a unit constant term. -/
private theorem ftFiberOne_zero_ne {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) :
    (Φ.chart Nc M hN hM).fiber 1 0 x ≠ 0 := by
  have h0A : mixedChartLeftCharge S (0 : MixedFastIndex S) < Nc := by
    simp [mixedChartLeftCharge, mixedLeftCost]; exact_mod_cast hN
  have h0B : mixedChartRightCharge S (0 : MixedFastIndex S) < Nc := by
    simp [mixedChartRightCharge, mixedRightCost]; exact_mod_cast hN
  have hn := (Φ.chart Nc M hN hM).linear_normalization 0 x hx h0A h0B
  rw [ftT_product_zero, if_pos rfl] at hn
  intro h1
  rw [h1, mul_zero] at hn
  exact zero_ne_one hn

include h in
/-- The coefficient identity of the output conjugacy at a positive fiber order (`08-mixed.tex:866–915`):
`(Δ - (m-1)(c - β)) t_m - [g(T)]_m + β∗t_m = 0` below the left cutoff. -/
private theorem ftOut_coeff_algebra {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) (μ : MixedFastIndex S) (hμ : mixedChartLeftCharge S μ < Nc) :
    ((mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)) * (Φ.chart Nc M hN hM).fiber m μ x -
        mixedFiberComposition S (mixedChartField S x.2.2) (fun ν => (Φ.chart Nc M hN hM).graph ν x)
          (fun k ν => (Φ.chart Nc M hN hM).fiber k ν x) m μ +
        mixedCoefficientProduct (fun ν => (Φ.chart Nc M hN hM).beta ν x)
          (fun ν => (Φ.chart Nc M hN hM).fiber m ν x) μ = 0 := by
  set χ := Φ.chart Nc M hN hM
  set φ : MixedFastIndex S → ℂ := fun ν => χ.graph ν x
  set t : ℕ → MixedFastIndex S → ℂ := fun k ν => χ.fiber k ν x
  set g' : MixedFastIndex S → ℂ := mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v) φ
  have hφ0 : φ 0 = 0 := χ.graph_zero x
  have htop := mixedFiberComposition_top S (mixedChartField S x.2.2) φ hφ0 t hm1 μ
  rw [htop]
  rcases eq_or_lt_of_le hm1 with hm | hm2
  · -- the first fiber
    subst hm
    have hnone := mixedFiberComposition_no_fibers S (mixedChartField S x.2.2) φ
      (fun k ν => if k < 1 then t k ν else 0) (fun k hk => by funext ν; simp [Nat.not_lt.2 hk]) le_rfl μ
    rw [hnone]
    have hlin := χ.linear_equation μ x hx hμ
    have hlin' : (mixedChartImbalance S μ : ℂ) * t 1 μ = mixedCoefficientProduct g' (t 1) μ -
        mixedCoefficientProduct (fun ν => χ.beta ν x) (t 1) μ := by
      rw [← ftT_product_sub_left]; exact hlin
    simp only [Nat.cast_one, sub_self, zero_mul, sub_zero]
    rw [hlin']
    ring
  · -- higher fibers: eliminate the reduced fiber
    have hm2' : 2 ≤ m := hm2
    set Lset : Set (MixedFastIndex S) := {ν | mixedChartLeftCharge S ν < Nc}
    have hL : ∀ a b : MixedFastIndex S, a ≤ b → b ∈ Lset → a ∈ Lset :=
      fun a b hab hb => lt_of_le_of_lt (ftLeftCharge_mono h hab) hb
    have hw : ∀ a b : MixedFastIndex S, (mixedChartImbalance S (a + b) : ℂ) =
        (mixedChartImbalance S a : ℂ) + (mixedChartImbalance S b : ℂ) := by
      intro a b; rw [ftImbalance_add]; push_cast; ring
    have hinv := mixedCoefficientProduct_inv (t 1) (ftFiberOne_zero_ne h Φ hN hM hx)
    have hid := ftT_fiber_identity (fun ν => (mixedChartImbalance S ν : ℂ)) hw Lset hL (t 1)
      (fun ν => χ.reducedFiber m ν x) (t m) (mixedCoefficientAnalytic (fun z => z⁻¹) (t 1))
      (mixedFiberComposition S (mixedChartField S x.2.2) φ (fun k ν => if k < m then t k ν else 0) m)
      (fun ν => g' ν - χ.beta ν x) (((m : ℂ) - 1) * (x.1 - x.2.1))
      (fun ν hν => χ.linear_equation ν x hx hν)
      (fun ν hν => χ.fiber_factorization m ν x hm2' hmM hx hν)
      (fun ν hν => χ.fiber_equation m ν x hm2' hmM hx hν) hinv μ hμ
    rw [ftT_product_sub_left] at hid
    have : ((mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)) * t m μ =
        (mixedChartImbalance S μ : ℂ) * t m μ - ((m : ℂ) - 1) * (x.1 - x.2.1) * t m μ := by ring
    rw [this, hid]
    ring

end Algebra

/-! ### Library part X: the output coordinate in the layers and the rescaled fiber variable -/

section OutputDefs

variable {N M : ℕ} {amp sr pr : ℝ}

/-- The coefficients of the output coordinate in the layers and the fiber variable rescaled by `κ`: the graph at fiber
order zero, `κ^m t_m` at fiber orders `1 ≤ m ≤ M`, zero above. -/
private def ftTau (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S) (κ : ℂ)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℂ :=
  if α (Fin.last _) = 0 then χ.graph (fun i => α (Fin.castAdd 1 i)) x
  else if α (Fin.last _) ≤ M then κ ^ (α (Fin.last _)) * χ.fiber (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i)) x
  else 0

/-- The output coordinate `T(w, κ û) = φ(w) + ∑_{m ≤ M} t_m(w) κ^m û^m`. -/
private def ftTout (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S) (κ : ℂ)
    (Z : ComplexSpace (S.left.count + S.right.count + 1)) : ℂ :=
  ∑' α, ftTau χ x κ α * fastMonomial Z α

/-- The weights of the joint flow: the layer derivation and the linear rate `-c + β` of the fiber. -/
private def ftLamOut (S : MixedSpec) (c β : ℂ) : Fin (S.left.count + S.right.count + 1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (ftLam S) (-c + β)

/-- The defect of the output conjugacy, corrected by the difference of the scalar detuning and the balanced series. -/
private def ftQ (S : MixedSpec) (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S) (κ : ℂ)
    (Z : ComplexSpace (S.left.count + S.right.count + 1)) : ℂ :=
  deriv (fun s => ftTout χ x κ (ftT_scale (ftLamOut S x.1 x.2.1) s Z)) 0 + x.1 * ftTout χ x κ Z -
    ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) -
    (x.2.1 - ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) *
      (ftTout χ x κ Z - ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0))

end OutputDefs

/-! ### Library part Z: the output conjugacy -/

private theorem ftT_append_init {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    (fun i => (Fin.append μ (fun _ : Fin 1 => j) : Fin (n + 1) → ℕ) (Fin.castAdd 1 i)) = μ := by
  funext i; exact Fin.append_left μ _ i

private theorem ftT_append_injective {n : ℕ} (j : ℕ) :
    Function.Injective (fun μ : Fin n → ℕ => (Fin.append μ (fun _ : Fin 1 => j) : Fin (n + 1) → ℕ)) := by
  intro a b hab
  have h := congrArg (fun α : Fin (n + 1) → ℕ => fun i => α (Fin.castAdd 1 i)) hab
  simpa only [ftT_append_init] using h

private theorem ftT_coeff_zero {n : ℕ} (α : Fin n → ℕ) :
    multiTaylorCoefficient (fun _ : ComplexSpace n => (0 : ℂ)) α = 0 := by
  have h := multiTaylorCoefficient_const_mul (m := n) zero_lt_one (f := fun _ => (1 : ℂ))
    (fun _ _ => analyticAt_const) 0 α
  simpa using h

/-- Summability of a coefficient array of `n + 1` variables of finite degree `M` in the last variable. -/
private theorem ftT_summable_fiber {n : ℕ} {ρ : ℝ} (M : ℕ) (d : ℕ → (Fin n → ℕ) → ℂ)
    (hd : ∀ m ≤ M, Summable (fun μ => ‖d m μ‖ * ρ ^ additiveFastDegree μ)) :
    Summable (fun α : Fin (n + 1) → ℕ =>
      ‖if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0‖ *
        ρ ^ additiveFastDegree α) := by
  have hsplit : (fun α : Fin (n + 1) → ℕ =>
      ‖if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0‖ *
        ρ ^ additiveFastDegree α) = fun α => ∑ m ∈ Finset.range (M + 1),
      if α (Fin.last n) = m then ‖d m (fun i => α (Fin.castAdd 1 i))‖ * ρ ^ additiveFastDegree α else 0 := by
    funext α
    rw [Finset.sum_ite_eq]
    by_cases hα : α (Fin.last n) ≤ M
    · rw [if_pos hα, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hα))]
    · rw [if_neg hα, if_neg (fun h => hα (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))), norm_zero, zero_mul]
  rw [hsplit]
  refine summable_sum fun m hm => ?_
  have hm' : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine ((ftT_append_injective (n := n) m).summable_iff ?_).mp ?_
  · intro α hα
    rw [if_neg]
    intro hαm
    apply hα
    refine ⟨fun i => α (Fin.castAdd 1 i), ?_⟩
    simp only
    rw [← hαm]
    exact ftT_append_init_last α
  · refine ((hd m hm').mul_right (ρ ^ m)).congr fun μ => ?_
    simp only [Function.comp_apply, ftT_append_last, ftT_append_init, if_true, ftT_degree_append, pow_add]
    ring

/-- A polynomial in the last variable with analytic coefficients in the others: analyticity and Taylor
coefficients. -/
private theorem ftT_fiberPoly {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ) (hf : ℕ → ComplexSpace n → ℂ)
    (han : ∀ m ≤ M, AnalyticOnNhd ℂ (hf m) (Metric.ball 0 ρ)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) =>
        ∑ m ∈ Finset.range (M + 1), hf m (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last n) ^ m)
        (Metric.ball 0 ρ) ∧
      ∀ μ j, multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
        ∑ m ∈ Finset.range (M + 1), hf m (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last n) ^ m)
          (Fin.append μ (fun _ : Fin 1 => j)) = if j ≤ M then multiTaylorCoefficient (hf j) μ else 0 := by
  have hinit : ∀ m ≤ M, AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) => hf m (fun i => Z (Fin.castAdd 1 i)))
      (Metric.ball 0 ρ) := by
    intro m hm Z hZ
    have h1 : (fun i => Z (Fin.castAdd 1 i)) ∈ Metric.ball (0 : ComplexSpace n) ρ := by
      rw [mem_ball_zero_iff] at hZ ⊢; exact lt_of_le_of_lt (ftT_norm_init_le Z) hZ
    have h2 := (han m hm _ h1).comp ((ftT_initCLM n).analyticAt Z)
    simpa only [Function.comp_def, ftT_initCLM_apply] using h2
  have han' : AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) =>
      ∑ m ∈ Finset.range (M + 1), hf m (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last n) ^ m)
      (Metric.ball 0 ρ) := by
    intro Z hZ
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (Finset.range (M + 1))
      (f := fun m (Z : ComplexSpace (n + 1)) => hf m (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last n) ^ m)
      (c := Z) fun m hm => (hinit m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) Z hZ).mul
        (((ContinuousLinearMap.proj (Fin.last n) : ComplexSpace (n + 1) →L[ℂ] ℂ).analyticAt Z).pow m)
    convert h using 1
    funext Y
    simp only [Finset.sum_apply]
  refine ⟨han', fun μ j => ?_⟩
  have hcoef := multiTaylorCoefficient_eq_of_hasSum hρ han'
    (b := fun α => if α (Fin.last n) ≤ M then
      multiTaylorCoefficient (hf (α (Fin.last n))) (fun i => α (Fin.castAdd 1 i)) else 0) (fun Z hZ => by
      have hw : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace n)‖ < ρ := lt_of_le_of_lt (ftT_norm_init_le Z) hZ
      have hs := hasSum_fiberSeries (fun m μ => multiTaylorCoefficient (hf m) μ) M Z
        (fun m hm => (ftT_taylor_of_analytic (han m hm) hw).summable)
      convert hs using 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [(ftT_taylor_of_analytic (han m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) hw).tsum_eq])
  rw [hcoef]
  simp only [ftT_append_last, ftT_append_init]

section OutputCoeff

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The fiber coefficients of the output coordinate: the graph at order zero, `κ^m t_m` above. -/
private def ftTd (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (m : ℕ) (μ : MixedFastIndex S) : ℂ :=
  if m = 0 then χ.graph μ x else κ ^ m * χ.fiber m μ x

private theorem ftTau_eq (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    (x : MixedChartParameter S) (κ : ℂ) (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ftTau χ x κ α = if α (Fin.last _) ≤ M then ftTd Φ χ x κ (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i))
      else 0 := by
  unfold ftTau ftTd
  by_cases h0 : α (Fin.last _) = 0
  · simp [h0]
  · simp only [h0, if_false]

include h in
/-- The output conjugacy (`08-mixed.tex:866–906`, the opposite conjugacy through degree `M`): the defect has no
coefficient of left charge below the cutoff and fiber order at most `M`. -/
private theorem ftQ_coeff {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) (κ : ℂ)
    (μ : MixedFastIndex S) (hμ : mixedChartLeftCharge S μ < Nc) {m : ℕ} (hm : m ≤ M) :
    multiTaylorCoefficient (ftQ S (Φ.chart Nc M hN hM) x κ) (Fin.append μ (fun _ : Fin 1 => m)) = 0 := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hpr := S.profileRadius_positive
  have hsr := S.stateRadius_positive
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsi := Φ.state_inside
  -- summability of the coefficient arrays
  have hgraph : Summable (fun μ => ‖χ.graph μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul (χ.graph_bound κ x hx)
        (pow_le_pow_left₀ hamp.le (by linarith) _) (by positivity) (χ.majorants_nonnegative κ).1)
      χ.graph_summable
  have hbeta : Summable (fun μ => ‖χ.beta μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul (χ.beta_bound κ x hx)
        (pow_le_pow_left₀ hamp.le (by linarith) _) (by positivity)
        (le_trans (norm_nonneg _) (χ.beta_bound κ x hx)))
      χ.beta_summable
  have hd : ∀ k ≤ M, Summable (fun μ => ‖ftTd Φ χ x κ k μ‖ * Φ.amplitude ^ additiveFastDegree μ) := by
    intro k hk
    by_cases hk0 : k = 0
    · simpa [ftTd, hk0] using hgraph
    · have := (hfib k (Nat.one_le_iff_ne_zero.mpr hk0) hk).mul_left (‖κ‖ ^ k)
      refine this.congr fun μ => ?_
      simp only [ftTd, hk0, if_false, norm_mul, norm_pow]
      ring
  have hτ : Summable (fun α => ‖ftTau χ x κ α‖ * Φ.amplitude ^ additiveFastDegree α) := by
    simp_rw [ftTau_eq Φ χ x κ]
    exact ftT_summable_fiber M (ftTd Φ χ x κ) hd
  -- the output coordinate
  have hTan : AnalyticOnNhd ℂ (ftTout χ x κ) (Metric.ball 0 Φ.amplitude) := ftT_series_analytic hamp _ hτ
  have hTcoef : multiTaylorCoefficient (ftTout χ x κ) = ftTau χ x κ := ftT_series_coeff hamp _ hτ
  set Dm : ℕ → ComplexSpace (S.left.count + S.right.count) → ℂ := fun k w => ∑' μ, ftTd Φ χ x κ k μ * fastMonomial w μ with hDm
  have hDman : ∀ k ≤ M, AnalyticOnNhd ℂ (Dm k) (Metric.ball 0 Φ.amplitude) :=
    fun k hk => ftT_series_analytic hamp _ (hd k hk)
  have hTpoly : ∀ Z : ComplexSpace (S.left.count + S.right.count + 1), ‖Z‖ < Φ.amplitude →
      ftTout χ x κ Z = ∑ k ∈ Finset.range (M + 1), Dm k (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last _) ^ k := by
    intro Z hZ
    have hw : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ ≤ Φ.amplitude := (ftT_norm_init_le Z).trans hZ.le
    have hs := hasSum_fiberSeries (ftTd Φ χ x κ) M Z (fun k hk => ftT_series_summable hamp.le _ (hd k hk) hw)
    unfold ftTout
    simp_rw [ftTau_eq Φ χ x κ]
    exact hs.tsum_eq
  have hT0 : ∀ Y : ComplexSpace (S.left.count + S.right.count), ‖Y‖ < Φ.amplitude → ftTout χ x κ (Fin.snoc Y 0) = Dm 0 Y := by
    intro Y hY
    rw [hTpoly _ (ftT_norm_snoc_lt hamp hY (by simpa using hamp)), Finset.sum_range_succ']
    simp [ftT_snoc_init]
  have hTzero : ftTout χ x κ 0 = 0 := by
    unfold ftTout
    rw [ftT_series_at_zero]
    unfold ftTau
    simp only [Pi.zero_apply, if_true]
    exact χ.graph_zero x
  -- a ball on which the output coordinate stays in the state disk
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ > 0, ∀ Z : ComplexSpace (S.left.count + S.right.count + 1), ‖Z‖ < δ → ‖ftTout χ x κ Z‖ < S.stateRadius := by
    have hc := (hTan 0 (Metric.mem_ball_self hamp)).continuousAt
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc S.stateRadius hsr
    refine ⟨δ, hδ, fun Z hZ => ?_⟩
    have := hδ' (by simpa [dist_zero_right] using hZ)
    simpa [hTzero, dist_zero_right] using this
  -- the scaling derivative
  set lam := ftLamOut S x.1 x.2.1 with hlam
  set Λ : ℝ := ∑ i, ‖lam i‖ with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΛi : ∀ i, ‖lam i‖ ≤ Λ := fun i =>
    Finset.single_le_sum (f := fun i => ‖lam i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hρ' : 0 < Φ.amplitude / Real.exp Λ := by positivity
  obtain ⟨hDan, hDcoef⟩ := ftT_coeff_scale_deriv hρ' zero_lt_one hΛ0 hTan lam hΛi (by
    rw [mul_one, mul_div_cancel₀ _ (Real.exp_pos Λ).ne'])
  set ρ₀ := min (Φ.amplitude / Real.exp Λ) δ with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_min hρ' hδ
  have hρ₀a : ρ₀ ≤ Φ.amplitude := (min_le_left _ _).trans (div_le_self hamp.le (Real.one_le_exp hΛ0))
  have hball₀ : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count + 1)) ρ₀ ⊆ Metric.ball 0 Φ.amplitude := Metric.ball_subset_ball hρ₀a
  have hρ₀pr : ρ₀ < S.profileRadius / 2 := by linarith
  -- the field composite
  set Gf : ComplexSpace (S.left.count + S.right.count + 1) → ℂ := fun Z => ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)
    with hGf
  have hGan : AnalyticOnNhd ℂ Gf (Metric.ball 0 ρ₀) := by
    intro Z hZ
    have hZ' : ‖Z‖ < ρ₀ := mem_ball_zero_iff.mp hZ
    have hinit : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius :=
      lt_of_le_of_lt (ftT_norm_init_le Z) (by linarith)
    have hTZ : ‖ftTout χ x κ Z‖ < S.stateRadius := hδT Z (lt_of_lt_of_le hZ' (min_le_right _ _))
    have hG := ftGZ_analytic' S h hη (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)) (by
      refine ⟨?_, ?_⟩
      · rw [ftT_snoc_init]; exact hinit
      · simp only [Set.mem_setOf_eq, Fin.snoc_last]; exact hTZ)
    have hmap : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) : ComplexSpace (S.left.count + S.right.count + 1))) Z := by
      have e : (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
          (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) : ComplexSpace (S.left.count + S.right.count + 1))) =
          fun Z => ftT_snocCLM _ (ftT_initCLM _ Z) + ftTout χ x κ Z • Pi.single (Fin.last _) (1 : ℂ) := by
        funext Z; rw [ftT_snoc_affine, ftT_initCLM_apply]
      rw [e]
      exact (((ftT_snocCLM _).comp (ftT_initCLM _)).analyticAt Z).add
        ((hTan Z (hball₀ hZ)).smul analyticAt_const)
    have hc := AnalyticAt.comp (g := ftGZ S x.2.2) (f := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) : ComplexSpace (S.left.count + S.right.count + 1)))
      hG hmap
    have e : Gf = fun Z : ComplexSpace (S.left.count + S.right.count + 1) => ftGZ S x.2.2
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) : ComplexSpace (S.left.count + S.right.count + 1)) := by
      funext Y; simp only [Gf, ftGZ, ftT_snoc_init, Fin.snoc_last]
    rw [e]; exact hc
  -- the detuning correction as a polynomial in the fiber variable
  set tm : ℕ → ComplexSpace (S.left.count + S.right.count) → ℂ := fun k w => ∑' μ, χ.fiber k μ x * fastMonomial w μ with htm
  set βe : ComplexSpace (S.left.count + S.right.count) → ℂ := fun w => ftBetaE χ x w with hβe
  have hβan : AnalyticOnNhd ℂ βe (Metric.ball 0 Φ.amplitude) := ftT_series_analytic hamp _ hbeta
  have htman : ∀ k, 1 ≤ k → k ≤ M → AnalyticOnNhd ℂ (tm k) (Metric.ball 0 Φ.amplitude) :=
    fun k hk1 hk => ftT_series_analytic hamp _ (hfib k hk1 hk)
  have hDmt : ∀ k, k ≠ 0 → ∀ w, Dm k w = κ ^ k * tm k w := by
    intro k hk w
    simp only [hDm, htm, ftTd, hk, if_false, mul_assoc]
    exact tsum_mul_left
  set Bm : ℕ → ComplexSpace (S.left.count + S.right.count) → ℂ := fun k w => if k = 0 then 0 else κ ^ k * ((x.2.1 * tm k w) - βe w * tm k w)
    with hBm
  have hBman : ∀ k ≤ M, AnalyticOnNhd ℂ (Bm k) (Metric.ball 0 Φ.amplitude) := by
    intro k hk
    by_cases hk0 : k = 0
    · simp only [hBm, hk0, if_true]; exact fun _ _ => analyticAt_const
    · simp only [hBm, hk0, if_false]
      have ht := htman k (Nat.one_le_iff_ne_zero.mpr hk0) hk
      exact fun w hw => analyticAt_const.mul ((analyticAt_const.mul (ht w hw)).sub ((hβan w hw).mul (ht w hw)))
  obtain ⟨hBpan, hBpcoef⟩ := ftT_fiberPoly hamp M Bm hBman
  set Bt : ComplexSpace (S.left.count + S.right.count + 1) → ℂ := fun Z => (x.2.1 - ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) *
      (ftTout χ x κ Z - ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0)) with hBt
  have hBteq : Set.EqOn (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      ∑ k ∈ Finset.range (M + 1), Bm k (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last _) ^ k) Bt
      (Metric.ball 0 Φ.amplitude) := by
    intro Z hZ
    have hZ' : ‖Z‖ < Φ.amplitude := mem_ball_zero_iff.mp hZ
    have hw : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < Φ.amplitude := lt_of_le_of_lt (ftT_norm_init_le Z) hZ'
    simp only [hBt]
    rw [hTpoly Z hZ', hT0 _ hw, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [hBm, Nat.succ_ne_zero, if_false, if_true, pow_zero, mul_one, zero_mul, add_zero,
      add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDmt (k + 1) (Nat.succ_ne_zero k)]
    simp only [hβe]
    ring
  have hBtan : AnalyticOnNhd ℂ Bt (Metric.ball 0 Φ.amplitude) := hBpan.congr Metric.isOpen_ball hBteq
  have hBtcoef : multiTaylorCoefficient Bt (Fin.append μ (fun _ : Fin 1 => m)) =
      if m = 0 then 0 else κ ^ m * (x.2.1 * χ.fiber m μ x - mixedCoefficientProduct (fun ν => χ.beta ν x)
        (fun ν => χ.fiber m ν x) μ) := by
    rw [← multiTaylorCoefficient_congr hamp (fun Z hZ => hBteq (mem_ball_zero_iff.mpr hZ)), hBpcoef, if_pos hm]
    by_cases hm0 : m = 0
    · simp only [hBm, hm0, if_true]; exact ftT_coeff_zero μ
    · rw [if_neg hm0]
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have ht := htman m hm1 hm
      have e : Bm m = fun w => κ ^ m * ((x.2.1 * tm m w) - βe w * tm m w) := by
        funext w; simp only [hBm, hm0, if_false]
      have hA1 : AnalyticOnNhd ℂ (fun w => x.2.1 * tm m w) (Metric.ball 0 Φ.amplitude) :=
        fun w hw => analyticAt_const.mul (ht w hw)
      have hA2 : AnalyticOnNhd ℂ (fun w => βe w * tm m w) (Metric.ball 0 Φ.amplitude) :=
        fun w hw => (hβan w hw).mul (ht w hw)
      have hA3 : AnalyticOnNhd ℂ (fun w => x.2.1 * tm m w - βe w * tm m w) (Metric.ball 0 Φ.amplitude) :=
        fun w hw => (hA1 w hw).sub (hA2 w hw)
      rw [e, multiTaylorCoefficient_const_mul hamp hA3, multiTaylorCoefficient_sub hamp hA1 hA2,
        multiTaylorCoefficient_const_mul hamp ht, ftT_series_coeff hamp _ (hfib m hm1 hm)]
      simp only [hβe, htm, ftBetaE]
      rw [ftT_series_mul_coeff hamp _ _ hbeta (hfib m hm1 hm)]
  -- the scaling coefficient
  have hlamsum : (∑ i, lam i * ((Fin.append μ (fun _ : Fin 1 => m) : Fin (S.left.count + S.right.count + 1) → ℕ) i : ℂ)) =
      (mixedChartImbalance S μ : ℂ) + (-x.1 + x.2.1) * m := by
    rw [Fin.sum_univ_castSucc, ← ftLam_sum S μ]
    simp only [hlam, ftLamOut, Fin.snoc_castSucc, Fin.snoc_last]
    rw [ftT_append_last]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Fin.append μ (fun _ : Fin 1 => m) : Fin (S.left.count + S.right.count + 1) → ℕ) (Fin.castSucc i) = μ i from Fin.append_left μ _ i]
  -- assemble the coefficient of the defect
  have hQ : ftQ S χ x κ = fun Z => (deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0 + x.1 * ftTout χ x κ Z -
      Gf Z) - Bt Z := by
    funext Z; rfl
  have hD₀ : AnalyticOnNhd ℂ (fun Z => deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0) (Metric.ball 0 ρ₀) :=
    hDan.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hT₀ := hTan.mono hball₀
  have hcT₀ : AnalyticOnNhd ℂ (fun Z => x.1 * ftTout χ x κ Z) (Metric.ball 0 ρ₀) :=
    fun Z hZ => analyticAt_const.mul (hT₀ Z hZ)
  have hDT₀ : AnalyticOnNhd ℂ (fun Z => deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0 + x.1 * ftTout χ x κ Z)
      (Metric.ball 0 ρ₀) := fun Z hZ => (hD₀ Z hZ).add (hcT₀ Z hZ)
  have hDTG₀ : AnalyticOnNhd ℂ (fun Z => deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0 + x.1 * ftTout χ x κ Z -
      Gf Z) (Metric.ball 0 ρ₀) := fun Z hZ => (hDT₀ Z hZ).sub (hGan Z hZ)
  rw [hQ, multiTaylorCoefficient_sub hρ₀pos hDTG₀ (hBtan.mono hball₀),
    multiTaylorCoefficient_sub hρ₀pos hDT₀ hGan, multiTaylorCoefficient_add hρ₀pos hD₀ hcT₀,
    multiTaylorCoefficient_const_mul hρ₀pos hT₀, hDcoef, hTcoef, hBtcoef, hlamsum]
  by_cases hm0 : m = 0
  · -- fiber order zero: the graph equation
    subst hm0
    rw [if_pos rfl]
    have hτ0 : ftTau χ x κ (Fin.append μ (fun _ : Fin 1 => 0)) = χ.graph μ x := by
      unfold ftTau; simp only [ftT_append_last, ftT_append_init, if_true]
    have hG0 : multiTaylorCoefficient Gf (Fin.append μ (fun _ : Fin 1 => 0)) =
        ((mixedChartImbalance S μ : ℂ) + x.1) * χ.graph μ x := by
      rw [← ftT_snoc_eq_append, ← ftT_coeff_slice0 hGan Metric.isOpen_ball (Metric.mem_ball_self hρ₀pos),
        ftT_graph_identity h Φ hN hM hx hη μ hμ]
      refine multiTaylorCoefficient_congr hρ₀pos (fun Y hY => ?_) μ
      have hY' : ‖(Fin.snoc Y 0 : ComplexSpace (S.left.count + S.right.count + 1))‖ < ρ₀ := ftT_norm_snoc_lt hρ₀pos hY (by simpa using hρ₀pos)
      simp only [hGf, ftT_snoc_init]
      rw [hT0 Y (lt_of_lt_of_le hY hρ₀a)]
      simp only [hDm, ftTd, if_true]
      rfl
    rw [hτ0, hG0]
    push_cast
    ring
  · -- positive fiber orders: the fiber equations
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [if_neg hm0]
    have hτm : ftTau χ x κ (Fin.append μ (fun _ : Fin 1 => m)) = κ ^ m * χ.fiber m μ x := by
      unfold ftTau; simp only [ftT_append_last, ftT_append_init, hm0, if_false, hm, if_true]
    have hGm : multiTaylorCoefficient Gf (Fin.append μ (fun _ : Fin 1 => m)) =
        κ ^ m * mixedFiberComposition S (mixedChartField S x.2.2) (fun ν => χ.graph ν x)
          (fun k ν => χ.fiber k ν x) m μ := by
      have hcongr : ∀ Z : ComplexSpace (S.left.count + S.right.count + 1), ‖Z‖ < ρ₀ → Gf Z =
          ∑' ν, mixedChartField S x.2.2 ν (ftTout χ x κ Z) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν := by
        intro Z hZ
        exact ftT_field_series S h hη (hδT Z (lt_of_lt_of_le hZ (min_le_right _ _)))
          (lt_of_le_of_lt (ftT_norm_init_le Z) (by linarith))
      rw [multiTaylorCoefficient_congr hρ₀pos hcongr]
      have hR : 0 < min S.profileRadius S.stateRadius := lt_min hpr hsr
      have hρ2 : Φ.amplitude < S.profileRadius / 2 := by linarith
      have hgeom : Summable (fun ν : MixedFastIndex S =>
          S.field.bound * ((S.profileRadius / 2)⁻¹) ^ additiveFastDegree ν * Φ.amplitude ^ additiveFastDegree ν) := by
        have hq0 : 0 ≤ Φ.amplitude / (S.profileRadius / 2) := by positivity
        have hq1 : Φ.amplitude / (S.profileRadius / 2) < 1 := (div_lt_one (by positivity)).2 hρ2
        refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) hq0 hq1).mul_left
          S.field.bound).congr fun ν => ?_
        rw [div_pow, inv_pow, div_eq_mul_inv]; ring
      have hFC := ftT_mixedFiberComposition S hamp hR (mixedChartField S x.2.2)
        (fun ν => (ftT_mixedChartField_analytic S h hη ν).differentiableOn)
        (fun ν => S.field.bound * ((S.profileRadius / 2)⁻¹) ^ additiveFastDegree ν)
        (fun ν v hv => ftT_mixedChartField_bound S h hη (by
          have := Metric.mem_ball.mp hv
          rw [dist_zero_right] at this
          exact lt_of_lt_of_le this (min_le_right _ _)) ν)
        hgeom (fun ν => χ.graph ν x) (fun k ν => if k ≤ M then κ ^ k * χ.fiber k ν x else 0) hτ
        (χ.graph_zero x) m μ
      refine hFC.trans ?_
      have ht : (fun k ν => if k ≤ M then κ ^ k * χ.fiber k ν x else 0) =
          fun k ν => κ ^ k * (if k ≤ M then χ.fiber k ν x else 0) := by
        funext k ν; split_ifs <;> simp
      rw [ht, mixedFiberComposition_fiber_scale, mixedFiberComposition_trunc S _ _ _ hm]
    rw [hτm, hGm]
    have halg := ftOut_coeff_algebra h Φ hN hM hx hm1 hm μ hμ
    have e : ((mixedChartImbalance S μ : ℂ) + (-x.1 + x.2.1) * (m : ℂ)) * (κ ^ m * χ.fiber m μ x) +
        x.1 * (κ ^ m * χ.fiber m μ x) -
        κ ^ m * mixedFiberComposition S (mixedChartField S x.2.2) (fun ν => χ.graph ν x)
          (fun k ν => χ.fiber k ν x) m μ -
        κ ^ m * (x.2.1 * χ.fiber m μ x - mixedCoefficientProduct (fun ν => χ.beta ν x)
          (fun ν => χ.fiber m ν x) μ) =
        κ ^ m * (((mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)) * χ.fiber m μ x -
          mixedFiberComposition S (mixedChartField S x.2.2) (fun ν => χ.graph ν x)
            (fun k ν => χ.fiber k ν x) m μ +
          mixedCoefficientProduct (fun ν => χ.beta ν x) (fun ν => χ.fiber m ν x) μ) := by ring
    rw [e, halg, mul_zero]

end OutputCoeff

/-! ### Library part OA: bounds of the output conjugacy defect -/

private theorem ftT_exp_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [abs_of_nonneg hx0] at h
  have := le_abs_self (Real.exp x - 1)
  linarith

section OutputBounds

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The size of the output coordinate on the closed polydisc of the chart amplitude. -/
private def ftTbound (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) : ℝ :=
  ∑' α, ‖ftTau χ x κ α‖ * Φ.amplitude ^ additiveFastDegree α

/-- The bound of the output conjugacy defect on the polydisc of radius `3/4` of the amplitude. -/
private def ftQbound (S : MixedSpec) (x : MixedChartParameter S) (Tb : ℝ) : ℝ :=
  (24 * (∑ i, ‖ftLamOut S x.1 x.2.1 i‖ + 1) + ‖x.1‖ + 2 * (‖x.2.1‖ + 1 / 4)) * Tb + S.field.bound

private theorem ftTau_summable {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) (κ : ℂ) :
    Summable (fun α => ‖ftTau (Φ.chart Nc M hN hM) x κ α‖ * Φ.amplitude ^ additiveFastDegree α) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hgraph : Summable (fun μ => ‖χ.graph μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul (χ.graph_bound κ x hx)
        (pow_le_pow_left₀ hamp.le (by linarith) _) (by positivity) (χ.majorants_nonnegative κ).1)
      χ.graph_summable
  have hd : ∀ k ≤ M, Summable (fun μ => ‖ftTd Φ χ x κ k μ‖ * Φ.amplitude ^ additiveFastDegree μ) := by
    intro k hk
    by_cases hk0 : k = 0
    · simpa [ftTd, hk0] using hgraph
    · have := (hfib k (Nat.one_le_iff_ne_zero.mpr hk0) hk).mul_left (‖κ‖ ^ k)
      refine this.congr fun μ => ?_
      simp only [ftTd, hk0, if_false, norm_mul, norm_pow]
      ring
  simp_rw [ftTau_eq Φ χ x κ]
  exact ftT_summable_fiber M (ftTd Φ χ x κ) hd

private theorem ftTout_norm_le {x : MixedChartParameter S} (κ : ℂ)
    (hτ : Summable (fun α => ‖ftTau (Φ.chart Nc M hN hM) x κ α‖ * Φ.amplitude ^ additiveFastDegree α))
    {Z : ComplexSpace (S.left.count + S.right.count + 1)} (hZ : ‖Z‖ ≤ Φ.amplitude) :
    ‖ftTout (Φ.chart Nc M hN hM) x κ Z‖ ≤ ftTbound Φ (Φ.chart Nc M hN hM) x κ :=
  ftT_tsum_norm_le Φ.amplitude_positive.le _ hτ hZ

private theorem ftBetaE_norm_lt (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 4 * Φ.amplitude) :
    ‖ftBetaE χ x w‖ < 1 / 4 := by
  have hamp := Φ.amplitude_positive
  have hρ : (0 : ℝ) < 4 * Φ.amplitude := by positivity
  have hb : Summable (fun κ => ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) χ.beta_summable
  calc ‖ftBetaE χ x w‖ ≤ ∑' κ, ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ :=
        ftT_tsum_norm_le hρ.le _ hb hw
    _ ≤ ∑' κ, χ.betaMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ :=
        Summable.tsum_le_tsum (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) hb
          χ.beta_summable
    _ < 1 / 4 := χ.beta_small

private theorem ftBetaE_analytic (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) :
    AnalyticOnNhd ℂ (fun w => ftBetaE χ x w) (Metric.ball 0 (4 * Φ.amplitude)) := by
  have hamp := Φ.amplitude_positive
  have hb : Summable (fun κ => ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) χ.beta_summable
  exact ftT_series_analytic (by positivity) _ hb

include h in
/-- The output conjugacy defect is analytic on a polydisc and bounded on a smaller one. -/
private theorem ftQ_analytic_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) (κ : ℂ)
    (hτ : Summable (fun α => ‖ftTau (Φ.chart Nc M hN hM) x κ α‖ * Φ.amplitude ^ additiveFastDegree α))
    (hT : ftTbound Φ (Φ.chart Nc M hN hM) x κ < S.stateRadius) :
    AnalyticOnNhd ℂ (ftQ S (Φ.chart Nc M hN hM) x κ) (Metric.ball 0 (5 * Φ.amplitude / 6)) ∧
      ∀ Z ∈ Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count + 1)) (3 * Φ.amplitude / 4),
        ‖ftQ S (Φ.chart Nc M hN hM) x κ Z‖ ≤ ftQbound S x (ftTbound Φ (Φ.chart Nc M hN hM) x κ) := by
  set χ := Φ.chart Nc M hN hM with hχ
  set Tb := ftTbound Φ χ x κ with hTb
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hpr := S.profileRadius_positive
  have hTb0 : 0 ≤ Tb := tsum_nonneg fun α => by positivity
  have hTan : AnalyticOnNhd ℂ (ftTout χ x κ) (Metric.ball 0 Φ.amplitude) := ftT_series_analytic hamp _ hτ
  have hTle : ∀ Z : ComplexSpace (S.left.count + S.right.count + 1), ‖Z‖ ≤ Φ.amplitude → ‖ftTout χ x κ Z‖ ≤ Tb :=
    fun Z hZ => ftTout_norm_le Φ hN hM κ hτ hZ
  -- the scaling derivative
  set lam := ftLamOut S x.1 x.2.1 with hlam
  set Λ : ℝ := ∑ i, ‖lam i‖ with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΛi : ∀ i, ‖lam i‖ ≤ Λ := fun i =>
    Finset.single_le_sum (f := fun i => ‖lam i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  set rs : ℝ := 1 / (12 * (Λ + 1)) with hrs
  have hrs0 : 0 < rs := by positivity
  have hΛrs : Λ * rs ≤ 1 / 12 := by
    rw [hrs, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hΛrs0 : 0 ≤ Λ * rs := by positivity
  have hexp : Real.exp (Λ * rs) ≤ 7 / 6 := by
    have := ftT_exp_small hΛrs0 (by linarith); linarith
  obtain ⟨hDan, -⟩ := ftT_coeff_scale_deriv (ρ := Φ.amplitude) (ρ' := 5 * Φ.amplitude / 6) (by positivity) hrs0 hΛ0
    hTan lam hΛi (by nlinarith)
  -- the field composite
  have hGan : AnalyticOnNhd ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)) (Metric.ball 0 Φ.amplitude) := by
    intro Z hZ
    have hZ' : ‖Z‖ < Φ.amplitude := mem_ball_zero_iff.mp hZ
    have hinit : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < S.profileRadius :=
      lt_of_le_of_lt (ftT_norm_init_le Z) (by linarith)
    have hTZ : ‖ftTout χ x κ Z‖ < S.stateRadius := lt_of_le_of_lt (hTle Z hZ'.le) hT
    have hG := ftGZ_analytic' S h hη (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)) (by
      refine ⟨?_, ?_⟩
      · rw [ftT_snoc_init]; exact hinit
      · simp only [Fin.snoc_last]; exact hTZ)
    have hmap : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) :
          ComplexSpace (S.left.count + S.right.count + 1))) Z := by
      have e : (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
          (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) :
            ComplexSpace (S.left.count + S.right.count + 1))) =
          fun Z => ftT_snocCLM _ (ftT_initCLM _ Z) + ftTout χ x κ Z • Pi.single (Fin.last _) (1 : ℂ) := by
        funext Z; rw [ftT_snoc_affine, ftT_initCLM_apply]
      rw [e]
      exact (((ftT_snocCLM _).comp (ftT_initCLM _)).analyticAt Z).add ((hTan Z hZ).smul analyticAt_const)
    have hc := AnalyticAt.comp (g := ftGZ S x.2.2) (f := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) : ComplexSpace (S.left.count + S.right.count + 1)))
      hG hmap
    have e : (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)) =
        fun Z : ComplexSpace (S.left.count + S.right.count + 1) => ftGZ S x.2.2
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) : ComplexSpace (S.left.count + S.right.count + 1)) := by
      funext Y; simp only [ftGZ, ftT_snoc_init, Fin.snoc_last]
    rw [e]; exact hc
  -- the detuning correction
  have hβan := ftBetaE_analytic Φ χ hx
  have hBan : AnalyticOnNhd ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
      (x.2.1 - ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) *
        (ftTout χ x κ Z - ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0))) (Metric.ball 0 Φ.amplitude) := by
    intro Z hZ
    have hZ' : ‖Z‖ < Φ.amplitude := mem_ball_zero_iff.mp hZ
    have hinit : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ < Φ.amplitude :=
      lt_of_le_of_lt (ftT_norm_init_le Z) hZ'
    have h1 : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) Z := by
      have hm : ftT_initCLM _ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) (4 * Φ.amplitude) :=
        mem_ball_zero_iff.mpr (by rw [ftT_initCLM_apply]; linarith)
      have := (hβan _ hm).comp ((ftT_initCLM _).analyticAt Z)
      simpa only [Function.comp_def, ftT_initCLM_apply] using this
    have hs : ‖(Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0 : ComplexSpace (S.left.count + S.right.count + 1))‖ <
        Φ.amplitude := ftT_norm_snoc_lt hamp hinit (by simpa using hamp)
    have h2 : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0)) Z := by
      have e : (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
          (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0 : ComplexSpace (S.left.count + S.right.count + 1))) =
          ⇑((ftT_snocCLM _).comp (ftT_initCLM _)) := by
        funext Z; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ftT_snocCLM_apply,
          ftT_initCLM_apply]
      have hmapA : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
          (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0 : ComplexSpace (S.left.count + S.right.count + 1))) Z := by
        rw [e]; exact ContinuousLinearMap.analyticAt _ _
      exact AnalyticAt.comp (g := ftTout χ x κ) (f := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0 : ComplexSpace (S.left.count + S.right.count + 1)))
        (hTan _ (mem_ball_zero_iff.mpr hs)) hmapA
    exact (analyticAt_const.sub h1).mul ((hTan Z hZ).sub h2)
  have hball : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count + 1)) (5 * Φ.amplitude / 6) ⊆
      Metric.ball 0 Φ.amplitude := Metric.ball_subset_ball (by linarith)
  refine ⟨fun Z hZ => (((hDan Z hZ).add (analyticAt_const.mul (hTan Z (hball hZ)))).sub
    (hGan Z (hball hZ))).sub (hBan Z (hball hZ)), fun Z hZ => ?_⟩
  have hZ' : ‖Z‖ ≤ 3 * Φ.amplitude / 4 := mem_closedBall_zero_iff.mp hZ
  have hZa : ‖Z‖ ≤ Φ.amplitude := by linarith
  have hinit : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ ≤ Φ.amplitude :=
    (ftT_norm_init_le Z).trans hZa
  -- the derivative part, by the Cauchy estimate in the scaling time
  have hD : ‖deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0‖ ≤ 24 * (Λ + 1) * Tb := by
    have hsc : ∀ s ∈ Metric.ball (0 : ℂ) rs, ‖ftT_scale lam s Z‖ ≤ 7 * Φ.amplitude / 8 := by
      intro s hs
      have hs' : ‖s‖ < rs := mem_ball_zero_iff.mp hs
      calc ‖ftT_scale lam s Z‖ ≤ Real.exp (Λ * ‖s‖) * ‖Z‖ := ftT_norm_scale_le lam hΛi Z
        _ ≤ (7 / 6) * (3 * Φ.amplitude / 4) := by
            refine mul_le_mul ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.le hΛ0)).trans hexp) hZ'
              (norm_nonneg _) (by norm_num)
        _ = 7 * Φ.amplitude / 8 := by ring
    have hdiff : DifferentiableOn ℂ (fun s => ftTout χ x κ (ftT_scale lam s Z)) (Metric.ball 0 rs) := by
      intro s hs
      have hmem : ftT_scale lam s Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count + 1)) Φ.amplitude :=
        mem_ball_zero_iff.mpr (lt_of_le_of_lt (hsc s hs) (by linarith))
      have h1 : AnalyticAt ℂ (fun s : ℂ => ftT_scale lam s Z) s :=
        AnalyticAt.comp (g := fun q : ℂ × ComplexSpace (S.left.count + S.right.count + 1) => ftT_scale lam q.1 q.2)
          (f := fun s : ℂ => (s, Z)) (ftT_scale_analytic lam (s, Z)) (analyticAt_id.prod analyticAt_const)
      exact (AnalyticAt.comp (g := ftTout χ x κ) (f := fun s : ℂ => ftT_scale lam s Z) (hTan _ hmem)
        h1).differentiableAt.differentiableWithinAt
    have hb := ftT_deriv_bound hdiff (B := Tb) (fun s hs => hTle _ ((hsc s hs).trans (by linarith)))
      (v := 0) (by simpa using hrs0)
    calc ‖deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0‖ ≤ Tb / ((rs - ‖(0 : ℂ)‖) / 2) := hb
      _ = 24 * (Λ + 1) * Tb := by rw [norm_zero, sub_zero, hrs]; field_simp; ring
  have hTZ := hTle Z hZa
  have hGZ : ‖ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)‖ ≤ S.field.bound :=
    ftG_norm_le h hη (lt_of_le_of_lt hinit (by linarith)) (lt_of_le_of_lt hTZ hT)
  have hβZ : ‖ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))‖ ≤ 1 / 4 :=
    (ftBetaE_norm_lt Φ χ hx (hinit.trans (by linarith))).le
  have hT0Z : ‖ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0)‖ ≤ Tb :=
    hTle _ (ftT_norm_snoc_le hamp.le hinit (by simpa using hamp.le))
  have hBZ : ‖(x.2.1 - ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) *
      (ftTout χ x κ Z - ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0))‖ ≤ (‖x.2.1‖ + 1 / 4) * (2 * Tb) := by
    rw [norm_mul]
    refine mul_le_mul ((norm_sub_le _ _).trans (by linarith)) ((norm_sub_le _ _).trans (by linarith))
      (norm_nonneg _) (by positivity)
  have hcT : ‖x.1 * ftTout χ x κ Z‖ ≤ ‖x.1‖ * Tb := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hTZ (norm_nonneg _)
  show ‖deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0 + x.1 * ftTout χ x κ Z -
      ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) -
      (x.2.1 - ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) *
        (ftTout χ x κ Z - ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0))‖ ≤ _
  unfold ftQbound
  have key : ∀ a b c e : ℂ, ‖a + b - c - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ := by
    intro a b c e
    have t1 := norm_sub_le (a + b - c) e
    have t2 := norm_sub_le (a + b) c
    have t3 := norm_add_le a b
    linarith
  calc _ ≤ ‖deriv (fun s => ftTout χ x κ (ftT_scale lam s Z)) 0‖ + ‖x.1 * ftTout χ x κ Z‖ +
        ‖ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z)‖ +
        ‖(x.2.1 - ftBetaE χ x (fun i => Z (Fin.castAdd 1 i))) *
          (ftTout χ x κ Z - ftTout χ x κ (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) 0))‖ := by
        exact key _ _ _ _
    _ ≤ 24 * (Λ + 1) * Tb + ‖x.1‖ * Tb + S.field.bound + (‖x.2.1‖ + 1 / 4) * (2 * Tb) := by
        gcongr
    _ = _ := by rw [hΛ]; ring

/-- The tail indices of the output conjugacy: left charge at least the cutoff, or fiber order above `M`. -/
private def ftQTail (S : MixedSpec) (Nc M : ℕ) : Set (Fin (S.left.count + S.right.count + 1) → ℕ) :=
  {α | ¬ (mixedChartLeftCharge S (fun i => α (Fin.castAdd 1 i)) < Nc ∧ α (Fin.last _) ≤ M)}

include h in
/-- The output conjugacy defect is bounded by its tail. -/
private theorem ftQ_tail_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) (κ : ℂ)
    (hT : ftTbound Φ (Φ.chart Nc M hN hM) x κ < S.stateRadius)
    {Z : ComplexSpace (S.left.count + S.right.count + 1)} (hZ : ‖Z‖ ≤ Φ.amplitude / 2) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∀ α ∈ ftQTail S Nc M, ‖fastMonomial Z α‖ ≤ ε * (Φ.amplitude / 2) ^ additiveFastDegree α) :
    ‖ftQ S (Φ.chart Nc M hN hM) x κ Z‖ ≤
      ftQbound S x (ftTbound Φ (Φ.chart Nc M hN hM) x κ) * ε *
        ∑' α : Fin (S.left.count + S.right.count + 1) → ℕ, (2 / 3 : ℝ) ^ additiveFastDegree α := by
  classical
  have hamp := Φ.amplitude_positive
  have hτ := ftTau_summable Φ hN hM hx hfib κ
  obtain ⟨hQan, hQb⟩ := ftQ_analytic_bound h Φ hN hM hx hη κ hτ hT
  have hcb : Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count + 1)) (3 * Φ.amplitude / 4) ⊆
      Metric.ball 0 (5 * Φ.amplitude / 6) := Metric.closedBall_subset_ball (by linarith)
  have hr : (0 : ℝ) < 3 * Φ.amplitude / 4 := by positivity
  have hsplit := ftT_taylor_split Metric.isOpen_ball hQan hr hcb hQb (ftQTail S Nc M) Z (by linarith)
  have hzero : (∑' α, (if α ∈ ftQTail S Nc M then 0 else multiTaylorCoefficient (ftQ S (Φ.chart Nc M hN hM) x κ) α) *
      fastMonomial Z α) = 0 := by
    refine (tsum_congr fun α => ?_).trans tsum_zero
    split_ifs with hα
    · exact zero_mul _
    · simp only [ftQTail, Set.mem_setOf_eq, not_not] at hα
      have hc := ftQ_coeff h Φ hN hM hx hη hfib κ (fun i => α (Fin.castAdd 1 i)) hα.1 hα.2
      rw [ftT_append_init_last] at hc
      rw [hc, zero_mul]
  rw [hsplit, hzero, zero_add]
  have hb := (ftT_tail_bound hQan hr hcb hQb (by positivity : (0 : ℝ) ≤ Φ.amplitude / 2) (by linarith)
    (ftQTail S Nc M) Z hε htail).2
  have hq : Φ.amplitude / 2 / (3 * Φ.amplitude / 4) = 2 / 3 := by field_simp; ring
  rw [hq] at hb
  exact hb

end OutputBounds

/-! ### Library part OB: the output coordinate along a segment of the second half -/

private theorem ftLeftIntercept_ge (h : S.damped = true) (j : Fin S.left.count) :
    S.fastLower ≤ ((S.left.intercept j : ℚ) : ℝ) := by
  obtain ⟨hl, _⟩ := S.damped_rates h
  have := S.fast_rates.1 j (hl j).2.2
  simpa [MixedRateList.rate, (hl j).1] using this

private theorem ftRightIntercept_ge (h : S.damped = true) (j : Fin S.right.count) :
    S.fastLower ≤ ((S.right.intercept j : ℚ) : ℝ) := by
  obtain ⟨_, hr⟩ := S.damped_rates h
  have := S.fast_rates.2 j (hr j).2.2
  simpa [MixedRateList.rate, (hr j).1] using this

/-- The left layers along the path decay at the fast rate. -/
private theorem ftW_left_norm_le (h : S.damped = true) (L θ : ℂ) (pt : MixedCoefficientPoint S) (hθ : 0 ≤ θ.re) :
    ‖(fun j => ftW S L θ pt (Fin.castAdd S.right.count j) : ComplexSpace S.left.count)‖ ≤
      ‖fastAmplitudes pt‖ * Real.exp (-(S.fastLower * θ.re)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  simp only [ftW, Fin.append_left, norm_mul, Complex.norm_exp]
  have hamp : ‖pt.1 j‖ ≤ ‖fastAmplitudes pt‖ := by
    have := norm_le_pi_norm (fastAmplitudes pt) (Fin.castAdd S.right.count j)
    simpa [fastAmplitudes] using this
  have he : Real.exp (-((S.left.intercept j : ℚ) : ℂ) * θ).re ≤ Real.exp (-(S.fastLower * θ.re)) := by
    apply Real.exp_le_exp.2
    have : (-((S.left.intercept j : ℚ) : ℂ) * θ).re = -((S.left.intercept j : ℝ) * θ.re) := by
      simp [Complex.mul_re]
    rw [this]
    have := ftLeftIntercept_ge h j
    nlinarith
  exact mul_le_mul hamp he (Real.exp_pos _).le (norm_nonneg _)

private theorem ftW_right_norm_le (h : S.damped = true) (L θ : ℂ) (pt : MixedCoefficientPoint S) (hLθ : 0 ≤ (L - θ).re) :
    ‖(fun j => ftW S L θ pt (Fin.natAdd S.left.count j) : ComplexSpace S.right.count)‖ ≤
      ‖fastAmplitudes pt‖ * Real.exp (-(S.fastLower * (L - θ).re)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  simp only [ftW, Fin.append_right, norm_mul, Complex.norm_exp]
  have hamp : ‖pt.2.1 j‖ ≤ ‖fastAmplitudes pt‖ := by
    have := norm_le_pi_norm (fastAmplitudes pt) (Fin.natAdd S.left.count j)
    simpa [fastAmplitudes] using this
  have he : Real.exp (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)).re ≤
      Real.exp (-(S.fastLower * (L - θ).re)) := by
    apply Real.exp_le_exp.2
    have : (-((S.right.intercept j : ℚ) : ℂ) * (L - θ)).re = -((S.right.intercept j : ℝ) * (L - θ).re) := by
      simp [Complex.mul_re]
    rw [this]
    have := ftRightIntercept_ge h j
    nlinarith
  exact mul_le_mul hamp he (Real.exp_pos _).le (norm_nonneg _)

/-- The layer size along the path that controls the state-Lipschitz constant of the field. -/
private def ftLayerSize (S : MixedSpec) (a : ℝ) (L θ : ℂ) : ℝ :=
  a * (Real.exp (-(S.fastLower * θ.re)) + Real.exp (-(S.fastLower * (L - θ).re)))

/-- The state-Lipschitz bound of the field along the path. -/
private theorem ftG_lip_path (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius / 2) {L θ : ℂ} {pt : MixedCoefficientPoint S}
    (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) {a : ℝ} (ha : 0 < a) (hpt : ‖fastAmplitudes pt‖ ≤ a)
    (haP : 2 * a ≤ S.profileRadius / 2) {v v' : ℂ} (hv : ‖v‖ < S.stateRadius / 2) (hv' : ‖v'‖ < S.stateRadius / 2) :
    ‖ftG S η (ftW S L θ pt) v - ftG S η (ftW S L θ pt) v'‖ ≤
      4 * S.field.bound * ftLayerSize S a L θ / (S.profileRadius * S.stateRadius) * ‖v - v'‖ := by
  set E : ComplexSpace S.left.count := fun j => ftW S L θ pt (Fin.castAdd S.right.count j)
  set H : ComplexSpace S.right.count := fun j => ftW S L θ pt (Fin.natAdd S.left.count j)
  have hw : ftW S L θ pt = Fin.append E H := (ftT_append_split _).symm
  have hr : 0 < ftLayerSize S a L θ := by unfold ftLayerSize; positivity
  have hrp : ftLayerSize S a L θ ≤ S.profileRadius / 2 := by
    unfold ftLayerSize
    have h1 : Real.exp (-(S.fastLower * θ.re)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [S.fastLower_positive])
    have h2 : Real.exp (-(S.fastLower * (L - θ).re)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [S.fastLower_positive])
    nlinarith
  have hE : ‖E‖ ≤ ftLayerSize S a L θ := by
    refine (ftW_left_norm_le h L θ pt hθ).trans ?_
    unfold ftLayerSize
    have := Real.exp_pos (-(S.fastLower * (L - θ).re))
    nlinarith [Real.exp_pos (-(S.fastLower * θ.re))]
  have hH : ‖H‖ ≤ ftLayerSize S a L θ := by
    refine (ftW_right_norm_le h L θ pt hLθ).trans ?_
    unfold ftLayerSize
    have := Real.exp_pos (-(S.fastLower * θ.re))
    nlinarith [Real.exp_pos (-(S.fastLower * (L - θ).re))]
  have hest := (mixedFastField_estimates h hr hrp E H hE hH η hη v v' hv hv').2
  unfold ftG
  rw [hw]
  exact hest

/-- The scaling flow of the joint weights moves the layers along the path and the fiber variable linearly. -/
private theorem ftZp_scale (S : MixedSpec) (L θ c β s : ℂ) (pt : MixedCoefficientPoint S) (u : ℂ) :
    ftT_scale (ftLamOut S c β) s (Fin.snoc (ftW S L θ pt) u : ComplexSpace (S.left.count + S.right.count + 1)) =
      Fin.snoc (ftW S L (θ + s) pt) (Complex.exp ((-c + β) * s) * u) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [ftT_scale, ftLamOut, Fin.snoc_last]
  · simp only [ftT_scale, ftLamOut, Fin.snoc_castSucc]
    rw [ftW_scale' S L θ s pt]
    rfl

section OutputSegment

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The derivative of the output coordinate along the scaling flow. -/
private theorem ftTout_scale_hasDerivAt {x : MixedChartParameter S} (κ : ℂ)
    (hτ : Summable (fun α => ‖ftTau (Φ.chart Nc M hN hM) x κ α‖ * Φ.amplitude ^ additiveFastDegree α))
    (lam : Fin (S.left.count + S.right.count + 1) → ℂ) (Z0 : ComplexSpace (S.left.count + S.right.count + 1))
    {s : ℂ} (hs : ‖ftT_scale lam s Z0‖ < Φ.amplitude) :
    HasDerivAt (fun s' => ftTout (Φ.chart Nc M hN hM) x κ (ftT_scale lam s' Z0))
      (deriv (fun s' => ftTout (Φ.chart Nc M hN hM) x κ (ftT_scale lam s' (ftT_scale lam s Z0))) 0) s := by
  set χ := Φ.chart Nc M hN hM
  have hTan : AnalyticOnNhd ℂ (ftTout χ x κ) (Metric.ball 0 Φ.amplitude) :=
    ftT_series_analytic Φ.amplitude_positive _ hτ
  set Z1 := ftT_scale lam s Z0
  have hG : DifferentiableAt ℂ (fun h => ftTout χ x κ (ftT_scale lam h Z1)) 0 := by
    have h1 : AnalyticAt ℂ (fun h : ℂ => ftT_scale lam h Z1) 0 :=
      AnalyticAt.comp (g := fun q : ℂ × ComplexSpace (S.left.count + S.right.count + 1) => ftT_scale lam q.1 q.2)
        (f := fun h : ℂ => (h, Z1)) (ftT_scale_analytic lam (0, Z1)) (analyticAt_id.prod analyticAt_const)
    have h2 : ftT_scale lam 0 Z1 ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count + 1)) Φ.amplitude := by
      rw [ftT_scale_zero]; exact mem_ball_zero_iff.mpr hs
    exact (AnalyticAt.comp (g := ftTout χ x κ) (f := fun h : ℂ => ftT_scale lam h Z1) (hTan _ h2)
      h1).differentiableAt
  have hd := hG.hasDerivAt
  have hd' : HasDerivAt (fun h => ftTout χ x κ (ftT_scale lam h Z1)) (deriv (fun h => ftTout χ x κ
      (ftT_scale lam h Z1)) 0) (s - s) := by rw [sub_self]; exact hd
  have hc := hd'.comp_sub_const s s
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
  simp only [Z1, ftT_scale_add, sub_add_cancel]

/-- The scaling derivative of the output coordinate in terms of its conjugacy defect. -/
private theorem ftQ_scale_eq (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    (x : MixedChartParameter S) (κ : ℂ) (Z : ComplexSpace (S.left.count + S.right.count + 1))
    (hβ : ftBetaE χ x (fun i => Z (Fin.castAdd 1 i)) = x.2.1) :
    deriv (fun s => ftTout χ x κ (ftT_scale (ftLamOut S x.1 x.2.1) s Z)) 0 =
      -x.1 * ftTout χ x κ Z + ftG S x.2.2 (fun i => Z (Fin.castAdd 1 i)) (ftTout χ x κ Z) + ftQ S χ x κ Z := by
  unfold ftQ
  rw [hβ]
  ring

/-- The constant of the geometric sums of the tail bound. -/
private def ftCgeo (S : MixedSpec) : ℝ := ∑' α : Fin (S.left.count + S.right.count + 1) → ℕ, (2 / 3 : ℝ) ^ additiveFastDegree α

include h in
/-- Along a path point the tail monomials of the joint variable are small. -/
private theorem ftZp_tail {L θ : ℂ} {pt : MixedCoefficientPoint S} (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re) {Lr : ℝ}
    (hLr : Lr ≤ θ.re) (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) {u q : ℂ} {qb : ℝ}
    (hu : 2 * ‖u‖ / Φ.amplitude ≤ qb) (hqb : qb ≤ 1) :
    ∀ α ∈ ftQTail S Nc M, ‖fastMonomial (Fin.snoc (ftW S L θ pt) u : ComplexSpace (S.left.count + S.right.count + 1)) α‖ ≤
      (Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * (Φ.amplitude / 2) ^ additiveFastDegree α := by
  intro α hα
  have hamp := Φ.amplitude_positive
  set μ : MixedFastIndex S := fun i => α (Fin.castAdd 1 i)
  set m := α (Fin.last _)
  have hαe : α = Fin.snoc μ m := by rw [ftT_snoc_eq_append]; exact (ftT_append_init_last α).symm
  have hdeg : additiveFastDegree α = additiveFastDegree μ + m := by rw [hαe, ftT_snoc_eq_append, ftT_degree_append]
  rw [hαe, ftT_fastMonomial_snoc, norm_mul, norm_pow, ← hαe, hdeg, pow_add]
  have hu0 : 0 ≤ qb := le_trans (by positivity) hu
  have hu1 : ‖u‖ ≤ qb * (Φ.amplitude / 2) := by
    rw [div_le_iff₀ hamp] at hu; nlinarith
  have hw : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ (Φ.amplitude / 2) ^ additiveFastDegree μ :=
    ftT_norm_fastMonomial_le (by positivity) _ ((ftW_norm_le h L θ pt hθ hLθ).trans hpt) μ
  have hE0 : 0 ≤ Real.exp (-((Nc : ℝ) * Lr)) := (Real.exp_pos _).le
  simp only [ftQTail, Set.mem_setOf_eq, not_and_or, not_lt] at hα
  rcases hα with hA | hm
  · -- left charge at least the cutoff
    have hw' : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ := by
      refine (ftW_monomial_le_left h L θ pt hθ hLθ μ (Nc := (Nc : ℝ)) (by exact_mod_cast hA)).trans ?_
      have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (pow_le_pow_left₀ (norm_nonneg _) hpt _)
        (by positivity) hE0
    have hu' : ‖u‖ ^ m ≤ (Φ.amplitude / 2) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (hu1.trans (by nlinarith)) _
    calc ‖fastMonomial (ftW S L θ pt) μ‖ * ‖u‖ ^ m ≤
          (Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ) * (Φ.amplitude / 2) ^ m :=
          mul_le_mul hw' hu' (by positivity) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ qb ^ (M + 1) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) := by positivity
          calc Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m
              = Real.exp (-((Nc : ℝ) * Lr)) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) := by
                ring
            _ ≤ Real.exp (-((Nc : ℝ) * Lr)) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) +
                qb ^ (M + 1) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) :=
                le_add_of_nonneg_right this
            _ = _ := by ring
  · -- fiber order above the truncation
    have hqm : qb ^ m ≤ qb ^ (M + 1) := pow_le_pow_of_le_one hu0 hqb (Nat.lt_of_not_le hm)
    have hu' : ‖u‖ ^ m ≤ qb ^ (M + 1) * (Φ.amplitude / 2) ^ m := by
      calc ‖u‖ ^ m ≤ (qb * (Φ.amplitude / 2)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hu1 _
        _ = qb ^ m * (Φ.amplitude / 2) ^ m := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hqm (by positivity)
    calc ‖fastMonomial (ftW S L θ pt) μ‖ * ‖u‖ ^ m ≤
          (Φ.amplitude / 2) ^ additiveFastDegree μ * (qb ^ (M + 1) * (Φ.amplitude / 2) ^ m) :=
          mul_le_mul hw hu' (by positivity) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ Real.exp (-((Nc : ℝ) * Lr)) * ((Φ.amplitude / 2) ^ additiveFastDegree μ *
            (Φ.amplitude / 2) ^ m) := by positivity
          calc (Φ.amplitude / 2) ^ additiveFastDegree μ * (qb ^ (M + 1) * (Φ.amplitude / 2) ^ m)
              = qb ^ (M + 1) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) := by ring
            _ ≤ Real.exp (-((Nc : ℝ) * Lr)) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) +
                qb ^ (M + 1) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) :=
                le_add_of_nonneg_left this
            _ = _ := by ring

end OutputSegment

/-! ### Library part OC: the second-half comparison -/

private theorem ftW_continuous (S : MixedSpec) (L : ℂ) (pt : MixedCoefficientPoint S) :
    Continuous (fun θ => ftW S L θ pt) :=
  continuous_iff_continuousAt.2 fun θ => (ftW_analyticAt S L θ pt).continuousAt

private theorem ftG_continuousOn_path (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {s : Set ℝ}
    {γ : ℝ → ComplexSpace (S.left.count + S.right.count)} {v : ℝ → ℂ} (hγ : ContinuousOn γ s)
    (hv : ContinuousOn v s) (hγb : ∀ τ ∈ s, ‖γ τ‖ < S.profileRadius) (hvb : ∀ τ ∈ s, ‖v τ‖ < S.stateRadius) :
    ContinuousOn (fun τ => ftG S η (γ τ) (v τ)) s := by
  intro τ hτ
  have hG := ftGZ_analytic' S h hη (Fin.snoc (γ τ) (v τ)) (by
    refine ⟨?_, ?_⟩
    · rw [ftT_snoc_init]; exact hγb τ hτ
    · simp only [Fin.snoc_last]; exact hvb τ hτ)
  have hmap : ContinuousWithinAt (fun τ => (Fin.snoc (γ τ) (v τ) :
      ComplexSpace (S.left.count + S.right.count + 1))) s τ := by
    have e : (fun τ => (Fin.snoc (γ τ) (v τ) : ComplexSpace (S.left.count + S.right.count + 1))) =
        fun τ => ftT_snocCLM _ (γ τ) + v τ • Pi.single (Fin.last _) (1 : ℂ) := by
      funext τ; rw [ftT_snoc_affine]
    rw [e]
    exact (((ftT_snocCLM _).continuous.continuousAt).comp_continuousWithinAt (hγ τ hτ)).add
      ((hv τ hτ).smul continuousWithinAt_const)
  have hc := ContinuousAt.comp_continuousWithinAt (g := ftGZ S η)
    (f := fun τ => (Fin.snoc (γ τ) (v τ) : ComplexSpace (S.left.count + S.right.count + 1))) hG.continuousAt hmap
  refine hc.congr (fun σ _ => ?_) ?_
  · simp only [Function.comp_apply, ftGZ, ftT_snoc_init, Fin.snoc_last]
  · simp only [Function.comp_apply, ftGZ, ftT_snoc_init, Fin.snoc_last]

section OutputGronwall

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- On a segment of the second half, the actual solution follows the output coordinate of the linear flow of the
fiber variable, up to the tail of the output conjugacy defect and a Gronwall factor. -/
private theorem ftOut_segment {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ))
    (κ : ℂ) (hT : ftTbound Φ (Φ.chart Nc M hN hM) x κ < S.stateRadius / 2)
    {L : ℂ} {pt : MixedCoefficientPoint S} (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hηpt : pt.2.2.2 = x.2.2)
    {θa θb : ℂ} {ζ : ℝ → ℂ} (hseg : FtSegment S L x.1 pt θa θb ζ) {Lr : ℝ} (hLr : 0 ≤ Lr)
    (hpath : ∀ τ ∈ Icc (0 : ℝ) 1, Lr ≤ (θa + (τ : ℂ) * (θb - θa)).re ∧ 0 ≤ (L - (θa + (τ : ℂ) * (θb - θa))).re)
    (hβe : ∀ θ, ftBetaE (Φ.chart Nc M hN hM) x (ftW S L θ pt) = x.2.1) (hmono : 0 ≤ (x.1 * (θb - θa)).re)
    {u₀ : ℂ} {qb : ℝ} (hu : 2 * (‖u₀‖ * Real.exp (‖x.2.1‖ * ‖θb - θa‖)) / Φ.amplitude ≤ qb) (hqb : qb ≤ 1)
    {Iw : ℝ} (hIw : ∫ τ in (0 : ℝ)..1, ‖θb - θa‖ * (Real.exp (-(S.fastLower * (θa + (τ : ℂ) * (θb - θa)).re)) +
        Real.exp (-(S.fastLower * (L - (θa + (τ : ℂ) * (θb - θa))).re))) ≤ Iw) :
    ‖ζ 1 - ftTout (Φ.chart Nc M hN hM) x κ
        (Fin.snoc (ftW S L θb pt) (Complex.exp ((-x.1 + x.2.1) * (θb - θa)) * u₀))‖ ≤
      (‖ζ 0 - ftTout (Φ.chart Nc M hN hM) x κ (Fin.snoc (ftW S L θa pt) u₀)‖ +
        ‖θb - θa‖ * (ftQbound S x (ftTbound Φ (Φ.chart Nc M hN hM) x κ) *
          (Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * ftCgeo S)) *
      Real.exp (4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) * Iw) := by
  set χ := Φ.chart Nc M hN hM with hχ
  set Δ := θb - θa with hΔ
  set lam := ftLamOut S x.1 x.2.1 with hlam
  set Z0 : ComplexSpace (S.left.count + S.right.count + 1) := Fin.snoc (ftW S L θa pt) u₀ with hZ0
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hpi := Φ.parameter_inside
  have hsi := Φ.state_inside
  have hτs := ftTau_summable Φ hN hM hx hfib κ
  have hη2 : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 := by
    have := hx.2.2.2.1; linarith
  -- the joint path
  set Zp : ℝ → ComplexSpace (S.left.count + S.right.count + 1) := fun τ => ftT_scale lam ((τ : ℂ) * Δ) Z0 with hZp
  set Y : ℝ → ℂ := fun τ => ftTout χ x κ (Zp τ) with hY
  have hZpe : ∀ τ : ℝ, Zp τ = Fin.snoc (ftW S L (θa + (τ : ℂ) * Δ) pt)
      (Complex.exp ((-x.1 + x.2.1) * ((τ : ℂ) * Δ)) * u₀) := fun τ => ftZp_scale S L θa x.1 x.2.1 _ pt u₀
  have hu' : ∀ τ ∈ Icc (0 : ℝ) 1, 2 * ‖Complex.exp ((-x.1 + x.2.1) * ((τ : ℂ) * Δ)) * u₀‖ / Φ.amplitude ≤ qb := by
    intro τ hτ
    refine le_trans ?_ hu
    rw [div_le_div_iff_of_pos_right hamp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have e : (-x.1 + x.2.1) * ((τ : ℂ) * Δ) = (τ : ℂ) * (-(x.1 * Δ) + x.2.1 * Δ) := by ring
    rw [e, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re]
    have h1 : (x.2.1 * Δ).re ≤ ‖x.2.1‖ * ‖Δ‖ := (Complex.re_le_norm _).trans (norm_mul _ _).le
    have h2 : 0 ≤ ‖x.2.1‖ * ‖Δ‖ := by positivity
    nlinarith [hτ.1, hτ.2]
  have hZpn : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Zp τ‖ ≤ Φ.amplitude / 2 := by
    intro τ hτ
    rw [hZpe]
    have hw := (ftW_norm_le h L _ pt (hLr.trans (hpath τ hτ).1) (hpath τ hτ).2).trans hpt
    have hq := hu' τ hτ
    have hqu : ‖Complex.exp ((-x.1 + x.2.1) * ((τ : ℂ) * Δ)) * u₀‖ ≤ Φ.amplitude / 2 := by
      rw [div_le_iff₀ hamp] at hq; nlinarith
    exact ftT_norm_snoc_le (by positivity) hw hqu
  have hYb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Y τ‖ < S.stateRadius / 2 := fun τ hτ =>
    lt_of_le_of_lt (ftTout_norm_le Φ hN hM κ hτs ((hZpn τ hτ).trans (by linarith))) hT
  -- the derivative of the output path
  have hYd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt Y (Δ * (-x.1 * Y τ +
      ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) (Y τ) + ftQ S χ x κ (Zp τ))) τ := by
    intro τ hτ
    have hs : ‖ftT_scale lam ((τ : ℂ) * Δ) Z0‖ < Φ.amplitude := lt_of_le_of_lt (hZpn τ hτ) (by linarith)
    have hF := ftTout_scale_hasDerivAt Φ hN hM κ hτs lam Z0 hs
    have hlin : HasDerivAt (fun z : ℂ => z * Δ) Δ (τ : ℂ) := by simpa using (hasDerivAt_id (τ : ℂ)).mul_const Δ
    have hc := (hF.comp (τ : ℂ) hlin).comp_ofReal
    have hD := ftQ_scale_eq Φ χ x κ (Zp τ) (by rw [hZpe, ftT_snoc_init]; exact hβe _)
    have hinit : (fun i => Zp τ (Fin.castAdd 1 i)) = ftW S L (θa + (τ : ℂ) * Δ) pt := by
      rw [hZpe, ftT_snoc_init]
    rw [hinit] at hD
    have e : deriv (fun s' => ftTout χ x κ (ftT_scale lam s' (ftT_scale lam ((τ : ℂ) * Δ) Z0))) 0 * Δ =
        Δ * (-x.1 * Y τ + ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) (Y τ) + ftQ S χ x κ (Zp τ)) := by
      have hD' : deriv (fun s => ftTout χ x κ (ftT_scale lam s (Zp τ))) 0 =
          -x.1 * Y τ + ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) (Y τ) + ftQ S χ x κ (Zp τ) := hD
      rw [show ftT_scale lam ((τ : ℂ) * Δ) Z0 = Zp τ from rfl, hD']
      ring
    rw [← e]
    exact hc
  have hYc : ContinuousOn Y (Icc 0 1) := fun τ hτ => (hYd τ hτ).continuousAt.continuousWithinAt
  -- the solution
  have hζc : ContinuousOn ζ (Icc 0 1) := fun τ hτ => (hseg τ hτ).2.continuousWithinAt
  have hγc : ContinuousOn (fun τ : ℝ => ftW S L (θa + (τ : ℂ) * Δ) pt) (Icc 0 1) :=
    ((ftW_continuous S L pt).comp (by fun_prop)).continuousOn
  have hγb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ftW S L (θa + (τ : ℂ) * Δ) pt‖ < S.profileRadius := fun τ hτ =>
    lt_of_le_of_lt ((ftW_norm_le h L _ pt (hLr.trans (hpath τ hτ).1) (hpath τ hτ).2).trans hpt) (by linarith)
  -- the Gronwall comparison
  set Kg : ℝ := 4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) with hKg
  have hB0 := S.field.bound_positive.le
  have hpr0 := S.profileRadius_positive
  have hsr0 := S.stateRadius_positive
  have hKg0 : 0 ≤ Kg :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (by positivity)) (by positivity)
  set k : ℝ → ℝ := fun τ => ‖Δ‖ * (4 * S.field.bound * ftLayerSize S (Φ.amplitude / 2) L (θa + (τ : ℂ) * Δ) /
    (S.profileRadius * S.stateRadius)) with hk
  have hGr := norm_sub_le_of_damped_gronwall (y := ζ) (z := Y)
    (F := fun τ => Δ * ftQ S χ x κ (Zp τ))
    (G := fun τ v => Δ * ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) v) (k := k) (a := x.1 * Δ)
    (ε := ‖Δ‖ * (ftQbound S x (ftTbound Φ χ x κ) * (Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * ftCgeo S))
    (Λ := Kg * Iw) hmono
    (fun τ hτ => by
      have hd := (hseg τ hτ).2
      rw [hηpt] at hd
      convert hd using 1
      ring)
    (fun τ hτ => by
      convert (hYd τ hτ).hasDerivWithinAt using 1
      ring)
    (continuousOn_const.mul (ftG_continuousOn_path h hη hγc hζc hγb
      (fun τ hτ => lt_trans (hseg τ hτ).1 (by linarith [S.stateRadius_positive]))))
    (continuousOn_const.mul (ftG_continuousOn_path h hη hγc hYc hγb
      (fun τ hτ => lt_trans (hYb τ hτ) (by linarith [S.stateRadius_positive]))))
    (by
      have hT' : ftTbound Φ χ x κ < S.stateRadius := lt_trans hT (by linarith [S.stateRadius_positive])
      obtain ⟨hQan, -⟩ := ftQ_analytic_bound h Φ hN hM hx hη κ hτs hT'
      refine continuousOn_const.mul fun τ hτ => ?_
      have hZc : Continuous Zp := by
        refine continuous_pi fun i => ?_
        simp only [hZp, ftT_scale]
        fun_prop
      exact (hQan _ (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hZpn τ hτ) (by linarith)))).continuousAt.comp
        hZc.continuousAt |>.continuousWithinAt)
    (fun τ hτ => by
      have hT' : ftTbound Φ χ x κ < S.stateRadius := lt_trans hT (by linarith [S.stateRadius_positive])
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have htail := ftZp_tail h Φ (Nc := Nc) (M := M) (hLr.trans (hpath τ hτ).1) (hpath τ hτ).2 (hpath τ hτ).1 hpt
        (u := Complex.exp ((-x.1 + x.2.1) * ((τ : ℂ) * Δ)) * u₀) (q := 0) (hu' τ hτ) hqb
      rw [← hZpe] at htail
      have hqb0 : 0 ≤ qb := le_trans (by positivity) hu
      exact ftQ_tail_bound h Φ hN hM hx hη hfib κ hT' (hZpn τ hτ)
        (add_nonneg (Real.exp_pos _).le (pow_nonneg hqb0 _)) htail)
    (fun τ hτ => by
      have hl := ftG_lip_path h hη2 (hLr.trans (hpath τ hτ).1) (hpath τ hτ).2 (a := Φ.amplitude / 2) (by positivity)
        hpt (by linarith) (hseg τ hτ).1 (hYb τ hτ)
      rw [← mul_sub, norm_mul]
      calc ‖Δ‖ * ‖ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) (ζ τ) - ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) (Y τ)‖
          ≤ ‖Δ‖ * (4 * S.field.bound * ftLayerSize S (Φ.amplitude / 2) L (θa + (τ : ℂ) * Δ) /
            (S.profileRadius * S.stateRadius) * ‖ζ τ - Y τ‖) := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
        _ = k τ * ‖ζ τ - Y τ‖ := by simp only [hk]; ring)
    (by simp only [hk, ftLayerSize]; fun_prop)
    (fun τ _ => by
      simp only [hk, ftLayerSize]
      exact mul_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (by positivity))
        (by positivity)))
    (by
      have e : (∫ τ in (0 : ℝ)..1, k τ) = Kg * ∫ τ in (0 : ℝ)..1, ‖θb - θa‖ *
          (Real.exp (-(S.fastLower * (θa + (τ : ℂ) * (θb - θa)).re)) +
            Real.exp (-(S.fastLower * (L - (θa + (τ : ℂ) * (θb - θa))).re))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        simp only [hk, hKg, ftLayerSize, hΔ]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hIw hKg0)
  have hY0 : Y 0 = ftTout χ x κ (Fin.snoc (ftW S L θa pt) u₀) := by
    simp only [hY, hZp, Complex.ofReal_zero, zero_mul, ftT_scale_zero, hZ0]
  have hY1 : Y 1 = ftTout χ x κ (Fin.snoc (ftW S L θb pt) (Complex.exp ((-x.1 + x.2.1) * (θb - θa)) * u₀)) := by
    simp only [hY]
    rw [hZpe]
    simp only [Complex.ofReal_one, one_mul, hΔ, add_sub_cancel]
  rw [hY0, hY1] at hGr
  exact hGr

end OutputGronwall

/-! ### Library part OD: evaluation of the detuning substitutions -/

/-- The composite of a state family with a series is analytic on a ball. -/
private theorem ftSub_analytic (S : MixedSpec) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : MixedFastIndex S → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : MixedFastIndex S → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : MixedFastIndex S → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ))
    (hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ → ‖∑' κ, φ κ * fastMonomial w κ‖ < R) :
    AnalyticOnNhd ℂ (fun w : ComplexSpace (S.left.count + S.right.count) =>
      ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) (Metric.ball 0 ρ) := by
  set n := S.left.count + S.right.count
  have hFj := ftT_joint_series_prod hρ hR F hF B hFB hB
  have hφe_an : AnalyticOnNhd ℂ (fun w : ComplexSpace n => ∑' κ, φ κ * fastMonomial w κ) (Metric.ball 0 ρ) :=
    ftT_series_analytic hρ φ hφ
  let ι : ComplexSpace n → ComplexSpace (n + 1) := fun w => Fin.snoc w (∑' κ, φ κ * fastMonomial w κ)
  have hι_an : AnalyticOnNhd ℂ ι (Metric.ball 0 ρ) := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w : ComplexSpace n => (Fin.snoc w (0 : ℂ) : ComplexSpace (n + 1))) w :=
      ((ftT_snocCLM n).analyticAt w).congr (Filter.Eventually.of_forall fun y => ftT_snocCLM_apply n y)
    have h2 : AnalyticAt ℂ (fun w : ComplexSpace n => (∑' κ, φ κ * fastMonomial w κ) •
        (Pi.single (Fin.last n) (1 : ℂ) : ComplexSpace (n + 1))) w :=
      (hφe_an w hw).smul analyticAt_const
    have heq : ι = fun w => (Fin.snoc w (0 : ℂ) : ComplexSpace (n + 1)) +
        (∑' κ, φ κ * fastMonomial w κ) • Pi.single (Fin.last n) (1 : ℂ) := by
      funext w
      exact ftT_snoc_add_last w _
    rw [heq]
    exact h1.add h2
  let Fj : ComplexSpace (n + 1) → ℂ := fun Z =>
    ∑' ν, F ν (Z (Fin.last n)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν
  have hGι : (fun w : ComplexSpace n => ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) =
      Fj ∘ ι := by
    funext w
    simp only [Function.comp_apply, Fj, ι, Fin.snoc_last, ftT_snoc_init]
  rw [hGι]
  intro w hw
  have hmem : ι w ∈ ftT_prodRegion n ρ R := by
    refine ⟨?_, ?_⟩
    · simp only [ι, ftT_snoc_init]; exact mem_ball_zero_iff.mp hw
    · simp only [ι, Fin.snoc_last]; exact hφR w (mem_ball_zero_iff.mp hw)
  exact (hFj (ι w) hmem).comp (hι_an w hw)

/-- A state composition is the coefficient array of the actual composite, which it sums to on a ball. -/
private theorem ftSub_eval (S : MixedSpec) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : MixedFastIndex S → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : MixedFastIndex S → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : MixedFastIndex S → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ))
    (hφ0 : φ 0 = 0)
    (hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ → ‖∑' κ, φ κ * fastMonomial w κ‖ < R)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < ρ) :
    HasSum (fun μ => mixedStateComposition S F φ μ * fastMonomial w μ)
      (∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) * fastMonomial w ν) := by
  have hG_an := ftSub_analytic S hρ hR F hF B hFB hB φ hφ hφR
  have hs := ftT_taylor_of_analytic hG_an hw
  have hc : multiTaylorCoefficient (fun w : ComplexSpace (S.left.count + S.right.count) =>
      ∑' ν, F ν (∑' κ, φ κ * fastMonomial w κ) *
      fastMonomial w ν) = mixedStateComposition S F φ := by
    funext μ
    exact ftT_mixedStateComposition S hρ hR F hF B hFB hB φ hφ hφ0 μ
  rw [hc] at hs
  exact hs

section Substitutions

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

private theorem ftBeta_summable (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 4 * Φ.amplitude) :
    Summable (fun κ => ‖χ.beta κ x‖ * ρ ^ additiveFastDegree κ) :=
  Summable.of_nonneg_of_le (fun κ => by positivity)
    (fun κ => mul_le_mul (χ.beta_bound κ x hx) (pow_le_pow_left₀ hρ0 hρ _) (by positivity)
      (le_trans (norm_nonneg _) (χ.beta_bound κ x hx))) χ.beta_summable

end Substitutions

/-! ### Library part OE: the substituted input coordinate as a function of the state -/

private theorem ftT_coeff_const {n : ℕ} (a : ℂ) (α : Fin n → ℕ) :
    multiTaylorCoefficient (fun _ : ComplexSpace n => a) α = if α = 0 then a else 0 := by
  classical
  have hs : Summable (fun α : Fin n → ℕ => ‖(if α = 0 then a else 0 : ℂ)‖ * (1 : ℝ) ^ additiveFastDegree α) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro α hα
    rw [Finset.mem_singleton] at hα
    simp [hα]
  have h1 := ftT_series_coeff zero_lt_one (fun α => if α = 0 then a else 0) hs
  have h2 : (fun Z : ComplexSpace n => ∑' α, (if α = 0 then a else 0) * fastMonomial Z α) = fun _ => a := by
    funext Z
    rw [tsum_eq_single 0 (fun α hα => by simp [hα])]
    simp [fastMonomial]
  rw [h2] at h1
  rw [h1]

/-- A fiber composition depends only on the germs of the state family at the origin. -/
private theorem mixedFiberComposition_congr_nhds (S : MixedSpec) {F F' : MixedFastIndex S → ℂ → ℂ}
    (hF : ∀ κ, F κ =ᶠ[𝓝 0] F' κ) (φ : MixedFastIndex S → ℂ) (t : ℕ → MixedFastIndex S → ℂ) (m : ℕ)
    (μ : MixedFastIndex S) :
    mixedFiberComposition S F φ t m μ = mixedFiberComposition S F' φ t m μ := by
  have e : ∀ ν : Fin (S.left.count + S.right.count + 1) → ℕ,
      iteratedDeriv (ν (Fin.last _)) (F (fun i => ν (Fin.castAdd 1 i))) 0 =
        iteratedDeriv (ν (Fin.last _)) (F' (fun i => ν (Fin.castAdd 1 i))) 0 :=
    fun ν => (hF _).iteratedDeriv_eq _
  simp only [mixedFiberComposition, mixedStateTaylorPolynomial, e]

section SubstitutedInput

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The substituted input constant. -/
private def ftKsub (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (ν : MixedFastIndex S) : ℂ :=
  mixedStateComposition S (fun κ z => χ.inputConstant κ (x.1, z, x.2.2)) (fun κ => χ.beta κ x) ν

/-- The bound constant of the input constants off the real axis. -/
private def ftCf (S : MixedSpec) : ℝ := S.field.bound * Real.exp (1 / 16)

/-- The geometric constant of ratio `3/4` in the layers. -/
private def ftCg34 (S : MixedSpec) : ℝ := ∑' κ : MixedFastIndex S, (3 / 4 : ℝ) ^ additiveFastDegree κ

private theorem ftT_geom_ratio {m : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (C : ℝ) (α : Fin m → ℕ) :
    C * (a⁻¹) ^ additiveFastDegree α * r ^ additiveFastDegree α = C * (r / a) ^ additiveFastDegree α := by
  rw [div_pow, inv_pow, div_eq_mul_inv]; ring

end SubstitutedInput

/-! ### Library part OF: the joint inverse at the midpoint -/

section Midpoint

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The fiber constant of the meromorphic bounds at fiber order `M` and pole margin one. -/
private def ftKfib (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) (c : ℂ) : ℝ :=
  (Φ.meromorphic_bounds M hM).choose * (1 + ‖c‖ + 1) ^ (Φ.meromorphic_bounds M hM).choose_spec.choose

/-- The coefficients of the output coordinate with substituted fibers. -/
private def ftTauSub (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℂ :=
  if α (Fin.last _) = 0 then χ.graph (fun i => α (Fin.castAdd 1 i)) x
  else if α (Fin.last _) ≤ M then
    κ ^ (α (Fin.last _)) * mixedDetuningSubstitution S (χ.fiber (α (Fin.last _))) χ.beta x (fun i => α (Fin.castAdd 1 i))
  else 0

/-- Its size on the polydisc of radius `5/8` of the amplitude. -/
private def ftTsubBound (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) : ℝ :=
  ∑' α, ‖ftTauSub Φ χ x κ α‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree α

/-- The fiber coefficients of the substituted output coordinate. -/
private def ftTdSub (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (m : ℕ) (μ : MixedFastIndex S) : ℂ :=
  if m = 0 then χ.graph μ x else κ ^ m * mixedDetuningSubstitution S (χ.fiber m) χ.beta x μ

private theorem ftTauSub_eq (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    (x : MixedChartParameter S) (κ : ℂ) (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ftTauSub Φ χ x κ α = if α (Fin.last _) ≤ M then ftTdSub Φ χ x κ (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i))
      else 0 := by
  unfold ftTauSub ftTdSub
  by_cases h0 : α (Fin.last _) = 0
  · simp [h0]
  · simp only [h0, if_false]

end Midpoint

/-! ### Library part OG: the coefficients of the joint inverse defect -/

section MidpointCoeff

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

private theorem ftState_bound (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) {v : ℂ}
    (hv : ‖v‖ < 4 * Φ.stateRadius) (κ : MixedFastIndex S) :
    ‖mixedInputCoordinate χ.inputLog χ.inputConstant x v κ - χ.inputConstant κ x‖ ≤
      4 * Φ.stateRadius * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree κ := by
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  have hae : mixedInputCoordinate χ.inputLog χ.inputConstant x v κ - χ.inputConstant κ x =
      v * ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) κ := by
    simp only [mixedInputCoordinate]; ring
  rw [hae, norm_mul]
  have hI : ‖∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) κ‖ ≤
      Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree κ * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
      exact ftInputUnit_bound χ hamp hx (ftT_ray_mem hv hs') κ
  rw [sub_zero, abs_one, mul_one] at hI
  calc ‖v‖ * ‖∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) κ‖ ≤
      (4 * Φ.stateRadius) * (Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree κ) :=
        mul_le_mul hv.le hI (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The state family of the joint inverse with an explicit state dependence. -/
private def ftFp (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (ν : MixedFastIndex S) (v : ℂ) : ℂ :=
  ftKsub Φ χ x ν + (mixedInputCoordinate χ.inputLog χ.inputConstant x v ν - χ.inputConstant ν x)

private theorem ftCg34_nonneg (S : MixedSpec) : 0 ≤ ftCg34 S := tsum_nonneg fun _ => by positivity

private theorem ftCf_nonneg (S : MixedSpec) : 0 ≤ ftCf S := by
  unfold ftCf; have := S.field.bound_positive; positivity

private theorem ftT_coeff_lastvar {n : ℕ} (κ : ℂ) (μ : Fin n → ℕ) (m : ℕ) :
    multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) => κ * Z (Fin.last n)) (Fin.append μ (fun _ : Fin 1 => m)) =
      if μ = 0 ∧ m = 1 then κ else 0 := by
  classical
  obtain ⟨-, hc⟩ := ftT_fiberPoly zero_lt_one 1 (fun j (_ : ComplexSpace n) => if j = 1 then κ else 0)
    (fun _ _ _ _ => analyticAt_const)
  have e : (fun Z : ComplexSpace (n + 1) => ∑ j ∈ Finset.range (1 + 1),
      (fun j (_ : ComplexSpace n) => if j = 1 then κ else 0) j (fun i => Z (Fin.castAdd 1 i)) * Z (Fin.last n) ^ j) =
      fun Z => κ * Z (Fin.last n) := by
    funext Z; simp [Finset.sum_range_succ]
  rw [e] at hc
  rw [hc μ m, ftT_coeff_const]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · have h1 : ¬ m ≤ 1 := by omega
    have h2 : m ≠ 1 := by omega
    simp [h1, h2]

end MidpointCoeff

/-! ### Library part OH: the joint inverse along the path -/

/-- The geometric constant of ratio `3/8` in the layers. -/
private def ftCg38 (S : MixedSpec) : ℝ := ∑' κ : MixedFastIndex S, (3 / 8 : ℝ) ^ additiveFastDegree κ

/-- The geometric constant of ratio `8/9` in the layers and the fiber variable. -/
private def ftCg89 (S : MixedSpec) : ℝ :=
  ∑' α : Fin (S.left.count + S.right.count + 1) → ℕ, (8 / 9 : ℝ) ^ additiveFastDegree α

/-- The tail indices of the joint inverse: left or right charge at least the cutoff, or fiber order above `M`. -/
private def ftMidTail (S : MixedSpec) (Nc M : ℕ) : Set (Fin (S.left.count + S.right.count + 1) → ℕ) :=
  {α | ¬ (mixedChartLeftCharge S (fun i => α (Fin.castAdd 1 i)) < Nc ∧
    mixedChartRightCharge S (fun i => α (Fin.castAdd 1 i)) < Nc ∧ α (Fin.last _) ≤ M)}

section MidpointPath

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- Along a path point the tail monomials of the joint inverse are small. -/
private theorem ftZmid_tail {L θ : ℂ} {pt : MixedCoefficientPoint S} {Lr : ℝ} (hLr0 : 0 ≤ Lr) (hθ : Lr ≤ θ.re)
    (hLθ : Lr ≤ (L - θ).re) (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) {u : ℂ} {qb : ℝ}
    (hu : 2 * ‖u‖ / Φ.amplitude ≤ qb) (hqb : qb ≤ 1) :
    ∀ α ∈ ftMidTail S Nc M,
      ‖fastMonomial (Fin.snoc (ftW S L θ pt) u : ComplexSpace (S.left.count + S.right.count + 1)) α‖ ≤
        (2 * Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * (Φ.amplitude / 2) ^ additiveFastDegree α := by
  intro α hα
  have hamp := Φ.amplitude_positive
  set μ : MixedFastIndex S := fun i => α (Fin.castAdd 1 i)
  set m := α (Fin.last _)
  have hαe : α = Fin.snoc μ m := by rw [ftT_snoc_eq_append]; exact (ftT_append_init_last α).symm
  have hdeg : additiveFastDegree α = additiveFastDegree μ + m := by rw [hαe, ftT_snoc_eq_append, ftT_degree_append]
  rw [hαe, ftT_fastMonomial_snoc, norm_mul, norm_pow, ← hαe, hdeg, pow_add (Φ.amplitude / 2)]
  have hθ0 : 0 ≤ θ.re := hLr0.trans hθ
  have hLθ0 : 0 ≤ (L - θ).re := hLr0.trans hLθ
  have hu0 : 0 ≤ qb := le_trans (by positivity) hu
  have hu1 : ‖u‖ ≤ qb * (Φ.amplitude / 2) := by
    rw [div_le_iff₀ hamp] at hu; nlinarith
  have hw : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ (Φ.amplitude / 2) ^ additiveFastDegree μ :=
    ftT_norm_fastMonomial_le (by positivity) _ ((ftW_norm_le h L θ pt hθ0 hLθ0).trans hpt) μ
  have hE0 : 0 ≤ Real.exp (-((Nc : ℝ) * Lr)) := (Real.exp_pos _).le
  have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  have hP0 : 0 ≤ (Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m := by positivity
  have hum : ‖u‖ ^ m ≤ (Φ.amplitude / 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) (hu1.trans (by nlinarith)) _
  simp only [ftMidTail, Set.mem_setOf_eq, not_and_or, not_lt, not_le] at hα
  rcases hα with hA | hB | hm
  · have hw' : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ :=
      (ftW_monomial_le_left h L θ pt hθ0 hLθ0 μ (Nc := (Nc : ℝ)) (by exact_mod_cast hA)).trans
        (mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (pow_le_pow_left₀ (norm_nonneg _) hpt _) (by positivity) hE0)
    calc ‖fastMonomial (ftW S L θ pt) μ‖ * ‖u‖ ^ m ≤
          (Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ) * (Φ.amplitude / 2) ^ m :=
          mul_le_mul hw' hum (by positivity) (by positivity)
      _ = Real.exp (-((Nc : ℝ) * Lr)) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hu0 (M + 1)]) hP0
  · have hw' : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ :=
      (ftW_monomial_le_right h L θ pt hθ0 hLθ0 μ (Nc := (Nc : ℝ)) (by exact_mod_cast hB)).trans
        (mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (pow_le_pow_left₀ (norm_nonneg _) hpt _) (by positivity) hE0)
    calc ‖fastMonomial (ftW S L θ pt) μ‖ * ‖u‖ ^ m ≤
          (Real.exp (-((Nc : ℝ) * Lr)) * (Φ.amplitude / 2) ^ additiveFastDegree μ) * (Φ.amplitude / 2) ^ m :=
          mul_le_mul hw' hum (by positivity) (by positivity)
      _ = Real.exp (-((Nc : ℝ) * Lr)) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hu0 (M + 1)]) hP0
  · have hqm : qb ^ m ≤ qb ^ (M + 1) := pow_le_pow_of_le_one hu0 hqb hm
    have hu' : ‖u‖ ^ m ≤ qb ^ (M + 1) * (Φ.amplitude / 2) ^ m := by
      calc ‖u‖ ^ m ≤ (qb * (Φ.amplitude / 2)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hu1 _
        _ = qb ^ m * (Φ.amplitude / 2) ^ m := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hqm (by positivity)
    calc ‖fastMonomial (ftW S L θ pt) μ‖ * ‖u‖ ^ m ≤
          (Φ.amplitude / 2) ^ additiveFastDegree μ * (qb ^ (M + 1) * (Φ.amplitude / 2) ^ m) :=
          mul_le_mul hw hu' (by positivity) (by positivity)
      _ = qb ^ (M + 1) * ((Φ.amplitude / 2) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP0

end MidpointPath

/-! ### Library part OI: the midpoint -/

/-- Near the identity in the state, the input coordinate is injective with a quantitative inverse. -/
private theorem ftPhi_inj {N' M' : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N' M' amp sr pr) (hamp : 0 < amp) (hsr : 0 < sr)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N' M' (4 * pr))
    (hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * amp ^ additiveFastDegree μ))
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < amp) {v1 v2 : ℂ} (hv1 : ‖v1‖ < 4 * sr)
    (hv2 : ‖v2‖ < 4 * sr) : ‖v1 - v2‖ ≤ 8 / 7 * ‖ftPhi χ x w v1 - ftPhi χ x w v2‖ := by
  have hg : ∀ v ∈ Metric.ball (0 : ℂ) (4 * sr),
      HasDerivWithinAt (fun v => ftPhi χ x w v - v) (ftPsi χ x w v - 1) (Metric.ball 0 (4 * sr)) v := by
    intro v hv
    exact ((ftPhi_hasDerivAt_v χ hamp hsr hx hf hw (mem_ball_zero_iff.mp hv)).sub (hasDerivAt_id v)).hasDerivWithinAt
  have hb : ∀ v ∈ Metric.ball (0 : ℂ) (4 * sr), ‖ftPsi χ x w v - 1‖ ≤ 1 / 8 := fun v hv =>
    ftPsi_sub_one χ hamp hx (mem_ball_zero_iff.mp hv) (by linarith)
  have hmv := (convex_ball (0 : ℂ) (4 * sr)).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (mem_ball_zero_iff.mpr hv2) (mem_ball_zero_iff.mpr hv1)
  have e : v1 - v2 = (ftPhi χ x w v1 - ftPhi χ x w v2) - ((ftPhi χ x w v1 - v1) - (ftPhi χ x w v2 - v2)) := by ring
  have h1 : ‖v1 - v2‖ ≤ ‖ftPhi χ x w v1 - ftPhi χ x w v2‖ + 1 / 8 * ‖v1 - v2‖ := by
    calc ‖v1 - v2‖ ≤ ‖ftPhi χ x w v1 - ftPhi χ x w v2‖ + ‖(ftPhi χ x w v1 - v1) - (ftPhi χ x w v2 - v2)‖ := by
          rw [e]; exact norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hmv
  linarith

section MidpointResult

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

private theorem ftTd_summable {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) (κ : ℂ)
    {k : ℕ} (hk : k ≤ M) :
    Summable (fun μ => ‖ftTd Φ (Φ.chart Nc M hN hM) x κ k μ‖ * Φ.amplitude ^ additiveFastDegree μ) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  by_cases hk0 : k = 0
  · simp only [ftTd, hk0, if_true]
    exact Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul (χ.graph_bound κ x hx) (pow_le_pow_left₀ hamp.le (by linarith) _) (by positivity)
        (χ.majorants_nonnegative κ).1) χ.graph_summable
  · have := (hfib k (Nat.one_le_iff_ne_zero.mpr hk0) hk).mul_left (‖κ‖ ^ k)
    refine this.congr fun μ => ?_
    simp only [ftTd, hk0, if_false, norm_mul, norm_pow]
    ring

end MidpointResult

/-! ### Library part OJ: the scalar detuning along the path -/

/-- A nonzero balanced index carries at least one common step of left charge. -/
private theorem ftBalanced_charge_ge (h : S.damped = true) {μ : MixedFastIndex S} (hμ : μ ≠ 0)
    (hbal : mixedChartImbalance S μ = 0) : (fastOmega S : ℝ) ≤ (mixedChartLeftCharge S μ : ℝ) := by
  have hs := (fastDampingSteps_mul_omega S h μ).1
  have h1 := one_le_fastDampingSteps_of_balanced S h μ hμ hbal hs
  have hω := fastOmega_pos S
  have hq : (fastOmega S : ℚ) ≤ mixedChartLeftCharge S μ := by
    rw [← hs]
    have : (1 : ℚ) ≤ (fastDampingSteps S false μ : ℚ) := by exact_mod_cast h1
    have hω' : (0 : ℚ) < fastOmega S := by exact_mod_cast hω
    nlinarith
  exact_mod_cast hq

section BetaPath

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- The balanced detuning along the path is exponentially small in the primary clock. -/
private theorem ftBeta_path_small {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {L θ : ℂ} {pt : MixedCoefficientPoint S} (hθ : 0 ≤ θ.re) (hLθ : 0 ≤ (L - θ).re)
    (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) :
    ‖ftBetaE (Φ.chart Nc M hN hM) x (ftW S L θ pt)‖ ≤ 1 / 4 * Real.exp (-((fastOmega S : ℝ) * L.re)) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hL : 0 ≤ L.re := by have := Complex.sub_re L θ; linarith
  set E := Real.exp (-((fastOmega S : ℝ) * L.re)) with hE
  have hterm : ∀ μ, ‖χ.beta μ x * fastMonomial (ftW S L θ pt) μ‖ ≤
      χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ * E := by
    intro μ
    rw [norm_mul]
    by_cases hb : χ.beta μ x = 0
    · rw [hb, norm_zero, zero_mul]
      have := le_trans (norm_nonneg _) (χ.beta_bound μ x hx)
      positivity
    · have hbal : mixedChartImbalance S μ = 0 := by
        by_contra hne; exact hb (χ.beta_support μ x (Or.inl hne))
      have hμ0 : μ ≠ 0 := by
        intro hz; exact hb (χ.beta_support μ x (Or.inr (Or.inr hz)))
      have hAB : (mixedChartRightCharge S μ : ℝ) = (mixedChartLeftCharge S μ : ℝ) := by
        have : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
          have := hbal; unfold mixedChartImbalance at this; linarith
        exact_mod_cast this
      have hA := ftBalanced_charge_ge h hμ0 hbal
      have hmon : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ ‖fastAmplitudes pt‖ ^ additiveFastDegree μ * E := by
        rw [ftW_monomial_norm, hAB]
        refine mul_le_mul (ftT_norm_fastMonomial_le (norm_nonneg _) _ le_rfl μ) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (by positivity)
        have : (-(mixedChartLeftCharge S μ : ℝ) * θ.re - (mixedChartLeftCharge S μ : ℝ) * (L - θ).re) =
            -((mixedChartLeftCharge S μ : ℝ) * L.re) := by rw [Complex.sub_re]; ring
        rw [this]
        nlinarith
      calc ‖χ.beta μ x‖ * ‖fastMonomial (ftW S L θ pt) μ‖ ≤
          χ.betaMajorant μ * (‖fastAmplitudes pt‖ ^ additiveFastDegree μ * E) :=
            mul_le_mul (χ.beta_bound μ x hx) hmon (norm_nonneg _) (le_trans (norm_nonneg _) (χ.beta_bound μ x hx))
        _ ≤ χ.betaMajorant μ * ((4 * Φ.amplitude) ^ additiveFastDegree μ * E) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (Real.exp_pos _).le)
              (le_trans (norm_nonneg _) (χ.beta_bound μ x hx))
        _ = _ := by ring
  have hsum : Summable (fun μ => χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ * E) :=
    χ.beta_summable.mul_right E
  have hs : Summable (fun μ => ‖χ.beta μ x * fastMonomial (ftW S L θ pt) μ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  unfold ftBetaE
  calc _ ≤ ∑' μ, ‖χ.beta μ x * fastMonomial (ftW S L θ pt) μ‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' μ, χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ * E :=
        Summable.tsum_le_tsum hterm hs hsum
    _ = (∑' μ, χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ) * E := tsum_mul_right
    _ ≤ 1 / 4 * E := mul_le_mul_of_nonneg_right χ.beta_small.le (Real.exp_pos _).le

end BetaPath

/-! ### Library part OK: the transition along a three-sided path in fast time -/

private theorem ftT_norm_exp_lin_le (c β Δ : ℂ) (hmono : 0 ≤ (c * Δ).re) :
    ‖Complex.exp ((-c + β) * Δ)‖ ≤ Real.exp (‖β‖ * ‖Δ‖) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have e : ((-c + β) * Δ).re = -(c * Δ).re + (β * Δ).re := by
    rw [show (-c + β) * Δ = -(c * Δ) + β * Δ by ring, Complex.add_re, Complex.neg_re]
  rw [e]
  have h1 : (β * Δ).re ≤ ‖β‖ * ‖Δ‖ := (Complex.re_le_norm _).trans (norm_mul _ _).le
  linarith

section CorePath

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

end CorePath

/-! ### Library part OL: the charge terms of the presentations along the path -/

/-- The damping argument `D = e^{-ω L}`. -/
private def ftDamp (S : MixedSpec) (L : ℂ) : ℂ := Complex.exp (-(((fastOmega S : ℝ) : ℂ) * L))

private theorem ftDamp_pow_left (h : S.damped = true) (L : ℂ) (μ : MixedFastIndex S) :
    ftDamp S L ^ fastDampingSteps S false μ = Complex.exp (-(mixedChartLeftCharge S μ : ℂ) * L) := by
  unfold ftDamp
  rw [← Complex.exp_nat_mul]
  congr 1
  have hs := (fastDampingSteps_mul_omega S h μ).1
  have hc : ((mixedChartLeftCharge S μ : ℚ) : ℂ) =
      ((fastDampingSteps S false μ : ℕ) : ℂ) * (((fastOmega S : ℝ) : ℂ)) := by
    rw [← hs]; push_cast; ring
  rw [hc]; ring

private theorem ftDamp_pow_right (h : S.damped = true) (L : ℂ) (μ : MixedFastIndex S) :
    ftDamp S L ^ fastDampingSteps S true μ = Complex.exp (-(mixedChartRightCharge S μ : ℂ) * L) := by
  unfold ftDamp
  rw [← Complex.exp_nat_mul]
  congr 1
  have hs := (fastDampingSteps_mul_omega S h μ).2
  have hc : ((mixedChartRightCharge S μ : ℚ) : ℂ) =
      ((fastDampingSteps S true μ : ℕ) : ℂ) * (((fastOmega S : ℝ) : ℂ)) := by
    rw [← hs]; push_cast; ring
  rw [hc]; ring

/-- At the output the layer evaluation with `D = e^{-ωL}` is the series at the output layers. -/
private theorem ftLayerEval_out (h : S.damped = true) (f : MixedFastIndex S → ℂ) (L : ℂ) (pt : MixedCoefficientPoint S) :
    fastLayerEval S false f (fastAmplitudes pt) (ftDamp S L) = ∑' μ, f μ * fastMonomial (ftW S L L pt) μ := by
  unfold fastLayerEval
  congr 1
  funext μ
  rw [ftDamp_pow_left h, ftW_monomial, sub_self, mul_zero, sub_zero, mul_assoc]

/-- At the input the layer evaluation with `D = e^{-ωL}` is the series at the input layers. -/
private theorem ftLayerEval_in (h : S.damped = true) (f : MixedFastIndex S → ℂ) (L : ℂ) (pt : MixedCoefficientPoint S) :
    fastLayerEval S true f (fastAmplitudes pt) (ftDamp S L) = ∑' μ, f μ * fastMonomial (ftW S L 0 pt) μ := by
  unfold fastLayerEval
  congr 1
  funext μ
  rw [ftDamp_pow_right h, ftW_monomial, mul_zero, sub_zero, zero_sub, mul_assoc]
  congr 2
  ring

/-- `D β̃(D)` is the balanced series at the input layers. -/
private theorem ftBetaQuotient_path (h : S.damped = true) (f : MixedFastIndex S → ℂ)
    (hf : ∀ μ, f μ ≠ 0 → μ ≠ 0 ∧ mixedChartImbalance S μ = 0) (L : ℂ) (pt : MixedCoefficientPoint S) :
    ftDamp S L * fastBetaQuotient S f (fastAmplitudes pt) (ftDamp S L) =
      ∑' μ, f μ * fastMonomial (ftW S L 0 pt) μ := by
  unfold fastBetaQuotient
  rw [← tsum_mul_left]
  congr 1
  funext μ
  by_cases hfμ : f μ = 0
  · simp [hfμ]
  obtain ⟨hμ0, hbal⟩ := hf μ hfμ
  have hs := (fastDampingSteps_mul_omega S h μ).1
  have h1 := one_le_fastDampingSteps_of_balanced S h μ hμ0 hbal hs
  have hpow : ftDamp S L * ftDamp S L ^ (fastDampingSteps S false μ - 1) = ftDamp S L ^ fastDampingSteps S false μ := by
    rw [← pow_succ']; congr 1; omega
  have hAB : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
    unfold mixedChartImbalance at hbal; linarith
  calc ftDamp S L * (f μ * fastMonomial (fastAmplitudes pt) μ * ftDamp S L ^ (fastDampingSteps S false μ - 1)) =
      f μ * fastMonomial (fastAmplitudes pt) μ * (ftDamp S L * ftDamp S L ^ (fastDampingSteps S false μ - 1)) := by ring
    _ = _ := by
      rw [hpow, ftDamp_pow_left h, ftW_monomial, mul_zero, zero_sub, sub_zero, mul_assoc, hAB]
      congr 2
      ring

/-- A chart domain of a fiber order contains the domains of the larger fiber orders. -/
private theorem ftDomain_mono {Nc M M' : ℕ} {pr : ℝ} (hMM : M' ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M pr) : x ∈ mixedFastChartDomain S Nc M' pr := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  exact ⟨h1, h2, h3, h4, fun μ l hl hlM => h5 μ l hl (hlM.trans hMM), fun μ l hl hlM => h6 μ l hl (hlM.trans hMM)⟩

section ChargeTerms

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- Charts of the same cutoff and of different fiber orders agree as coefficient families. -/
private theorem ftChart_agree {M' : ℕ} (hM' : 1 ≤ M') (hMM : M' ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) :
    (∀ μ, (Φ.chart Nc M' hN hM').graph μ x = (Φ.chart Nc M hN hM).graph μ x) ∧
    (∀ μ, (Φ.chart Nc M' hN hM').beta μ x = (Φ.chart Nc M hN hM).beta μ x) ∧
    (∀ μ, (Φ.chart Nc M' hN hM').inputConstant μ x = (Φ.chart Nc M hN hM).inputConstant μ x) ∧
    (∀ μ v, ‖v‖ < 4 * Φ.stateRadius →
      (Φ.chart Nc M' hN hM').inputLog μ (x, v) = (Φ.chart Nc M hN hM).inputLog μ (x, v)) ∧
    (∀ m, 1 ≤ m → m ≤ M' → ∀ μ, (Φ.chart Nc M' hN hM').fiber m μ x = (Φ.chart Nc M hN hM).fiber m μ x) := by
  have hx' := ftDomain_mono hMM hx
  have hsr := Φ.state_positive
  have hc := fun μ v (hv : ‖v‖ < 4 * Φ.stateRadius) =>
    Φ.compatible Nc M hN hM Nc M' hN hM' le_rfl hMM μ x v hx hx' hv
  refine ⟨fun μ => ?_, fun μ => ?_, fun μ => ?_, fun μ v hv => ?_, fun m hm1 hmM μ => ?_⟩
  · by_cases hA : mixedChartLeftCharge S μ < Nc
    · exact (hc μ 0 (by simpa using (by positivity : (0 : ℝ) < 4 * Φ.stateRadius))).1 hA
    · rw [(Φ.chart Nc M' hN hM').graph_support μ x hA, (Φ.chart Nc M hN hM).graph_support μ x hA]
  · by_cases hA : mixedChartLeftCharge S μ < Nc
    · by_cases hB : mixedChartRightCharge S μ < Nc
      · exact (hc μ 0 (by simpa using (by positivity : (0 : ℝ) < 4 * Φ.stateRadius))).2.2.1 hA hB
      · have himb : mixedChartImbalance S μ ≠ 0 := by
          intro h0; apply hB; unfold mixedChartImbalance at h0
          have : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by linarith
          rw [this]; exact hA
        rw [(Φ.chart Nc M' hN hM').beta_support μ x (Or.inl himb),
          (Φ.chart Nc M hN hM).beta_support μ x (Or.inl himb)]
    · rw [(Φ.chart Nc M' hN hM').beta_support μ x (Or.inr (Or.inl hA)),
        (Φ.chart Nc M hN hM).beta_support μ x (Or.inr (Or.inl hA))]
  · by_cases hB : mixedChartRightCharge S μ < Nc
    · exact ((hc μ 0 (by simpa using (by positivity : (0 : ℝ) < 4 * Φ.stateRadius))).2.1 hB).2
    · rw [(Φ.chart Nc M' hN hM').constant_support μ x hB, (Φ.chart Nc M hN hM).constant_support μ x hB]
  · by_cases hB : mixedChartRightCharge S μ < Nc
    · exact ((hc μ v hv).2.1 hB).1
    · rw [(Φ.chart Nc M' hN hM').input_support μ x v hB, (Φ.chart Nc M hN hM).input_support μ x v hB]
  · by_cases hA : mixedChartLeftCharge S μ < Nc
    · exact (hc μ 0 (by simpa using (by positivity : (0 : ℝ) < 4 * Φ.stateRadius))).2.2.2 m hm1 hmM hA
    · rw [(Φ.chart Nc M' hN hM').fiber_support m μ x hA, (Φ.chart Nc M hN hM).fiber_support m μ x hA]

/-- Charts of the same cutoff have the same input coordinate. -/
private theorem ftChart_agree_phi {M' : ℕ} (hM' : 1 ≤ M') (hMM : M' ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) {v : ℂ} (hv : ‖v‖ < 4 * Φ.stateRadius)
    (w : ComplexSpace (S.left.count + S.right.count)) :
    ftPhi (Φ.chart Nc M' hN hM') x w v = ftPhi (Φ.chart Nc M hN hM) x w v := by
  obtain ⟨-, -, hf, hl, -⟩ := ftChart_agree Φ hN hM hM' hMM hx
  unfold ftPhi
  congr 1
  funext μ
  congr 1
  unfold mixedInputCoordinate
  rw [hf μ]
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  unfold mixedInputUnit
  congr 1
  funext κ
  exact hl κ _ (ftT_ray_mem hv hs)

/-- The value of the charge-`j` term of the cutoff-`Nc` charts at the clocks `c`, `L`. -/
private def ftChargeAt (Nc : ℕ) (hN : 1 ≤ Nc) (j : ℕ) (c L : ℂ) (pt : MixedCoefficientPoint S) : ℂ :=
  fastChargeTerm S (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN (le_max_right _ _)).graph
    (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN (le_max_right _ _)).beta
    ((Φ.chart Nc (fastFiberOrder (j : ℝ)) hN (le_max_right _ _)).fiber j)
    (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN (le_max_right _ _)).inputLog
    (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN (le_max_right _ _)).inputConstant j c (ftDamp S L)
    (L * ftDamp S L) (Complex.exp (-((j : ℂ) * (c * L)))) pt

private theorem ftFiberOrder_nat {j : ℕ} (hj : 1 ≤ j) : fastFiberOrder (j : ℝ) = j := by
  unfold fastFiberOrder
  rw [Nat.ceil_natCast]
  exact max_eq_left hj

/-- The balanced series of the cutoff charts at the zero scalar is constant along the path. -/
private theorem ftBetaE_path_const {M' : ℕ} (χ : MixedFastChart S Nc M' Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    (x : MixedChartParameter S) (L θ θ' : ℂ) (pt : MixedCoefficientPoint S) :
    ftBetaE χ x (ftW S L θ pt) = ftBetaE χ x (ftW S L θ' pt) := by
  unfold ftBetaE
  congr 1
  funext μ
  by_cases hb : χ.beta μ x = 0
  · simp [hb]
  · have hbal : mixedChartImbalance S μ = 0 := by
      by_contra hne; exact hb (χ.beta_support μ x (Or.inl hne))
    rw [ftW_monomial_balanced L θ θ' pt μ hbal]

end ChargeTerms

/-! ### Library part OM: the output coordinate as the sum of the charge terms; sizes in the fiber scale -/

/-- The weighted norm sum of a polynomial in the last variable splits by fiber order. -/
private theorem ftT_tsum_fiber_eq {n : ℕ} {ρ : ℝ} (M : ℕ) (d : ℕ → (Fin n → ℕ) → ℂ)
    (hd : ∀ m ≤ M, Summable (fun μ => ‖d m μ‖ * ρ ^ additiveFastDegree μ)) :
    ∑' α : Fin (n + 1) → ℕ,
      ‖if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0‖ *
        ρ ^ additiveFastDegree α =
      ∑ m ∈ Finset.range (M + 1), (∑' μ, ‖d m μ‖ * ρ ^ additiveFastDegree μ) * ρ ^ m := by
  have hsplit : (fun α : Fin (n + 1) → ℕ =>
      ‖if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0‖ *
        ρ ^ additiveFastDegree α) = fun α => ∑ m ∈ Finset.range (M + 1),
      if α (Fin.last n) = m then ‖d m (fun i => α (Fin.castAdd 1 i))‖ * ρ ^ additiveFastDegree α else 0 := by
    funext α
    rw [Finset.sum_ite_eq]
    by_cases hα : α (Fin.last n) ≤ M
    · rw [if_pos hα, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hα))]
    · rw [if_neg hα, if_neg (fun h => hα (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))), norm_zero, zero_mul]
  have hsupp : ∀ m, Function.support (fun α : Fin (n + 1) → ℕ =>
      if α (Fin.last n) = m then ‖d m (fun i => α (Fin.castAdd 1 i))‖ * ρ ^ additiveFastDegree α else 0) ⊆
      Set.range (fun μ : Fin n → ℕ => (Fin.append μ (fun _ : Fin 1 => m) : Fin (n + 1) → ℕ)) := by
    intro m α hα
    rw [Function.mem_support] at hα
    have hαm : α (Fin.last n) = m := by
      by_contra hne; exact hα (if_neg hne)
    refine ⟨fun i => α (Fin.castAdd 1 i), ?_⟩
    simp only
    rw [← hαm]
    exact ftT_append_init_last α
  have hpiece : ∀ m, (fun μ : Fin n → ℕ =>
      (fun α : Fin (n + 1) → ℕ =>
        if α (Fin.last n) = m then ‖d m (fun i => α (Fin.castAdd 1 i))‖ * ρ ^ additiveFastDegree α else 0)
        (Fin.append μ (fun _ : Fin 1 => m))) = fun μ => ‖d m μ‖ * ρ ^ additiveFastDegree μ * ρ ^ m := by
    intro m
    funext μ
    simp only [ftT_append_last, ftT_append_init, if_true, ftT_degree_append, pow_add]
    ring
  have hsum : ∀ m ∈ Finset.range (M + 1), Summable (fun α : Fin (n + 1) → ℕ =>
      if α (Fin.last n) = m then ‖d m (fun i => α (Fin.castAdd 1 i))‖ * ρ ^ additiveFastDegree α else 0) := by
    intro m hm
    have hm' : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine ((ftT_append_injective (n := n) m).summable_iff ?_).mp ?_
    · intro α hα
      by_contra hne
      exact hα (hsupp m (Function.mem_support.mpr hne))
    · rw [Function.comp_def, hpiece m]
      exact (hd m hm').mul_right _
  rw [hsplit, Summable.tsum_finsetSum hsum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← (ftT_append_injective (n := n) m).tsum_eq (hsupp m), hpiece m, tsum_mul_right]

section OutputCharges

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

end OutputCharges

/-! ### Library part ON: the sizes of the output coordinates in the fiber scale -/

/-- The geometric constant of ratio `5/6` in the layers. -/
private def ftCg56 (S : MixedSpec) : ℝ := ∑' μ : MixedFastIndex S, (5 / 6 : ℝ) ^ additiveFastDegree μ

private theorem ftCg56_nonneg (S : MixedSpec) : 0 ≤ ftCg56 S := tsum_nonneg fun _ => by positivity

section CoreSizes

variable (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

private theorem ftGraph_tsum_le (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 4 * Φ.amplitude) :
    Summable (fun μ => ‖χ.graph μ x‖ * ρ ^ additiveFastDegree μ) ∧
      ∑' μ, ‖χ.graph μ x‖ * ρ ^ additiveFastDegree μ ≤ Φ.stateRadius / 16 := by
  have hle : ∀ μ, ‖χ.graph μ x‖ * ρ ^ additiveFastDegree μ ≤
      χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := fun μ =>
    mul_le_mul (χ.graph_bound μ x hx) (pow_le_pow_left₀ hρ0 hρ _) (by positivity) (χ.majorants_nonnegative μ).1
  have hs : Summable (fun μ => ‖χ.graph μ x‖ * ρ ^ additiveFastDegree μ) :=
    Summable.of_nonneg_of_le (fun μ => by positivity) hle χ.graph_summable
  exact ⟨hs, ((Summable.tsum_le_tsum hle hs χ.graph_summable)).trans χ.graph_small.le⟩

private theorem ftT_pow_le_of_le_one {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (k : ℕ) : a ^ (k + 1) ≤ t :=
  (pow_le_pow_left₀ ha hat _).trans (pow_le_of_le_one (ha.trans hat) ht (Nat.succ_ne_zero k))

end CoreSizes

/-! ### Library part OO: the transition with explicit constants along a symmetric three-sided path -/

private theorem ftPow_le_exp {P R : ℝ} (hP : 0 < P) (k : ℕ) (hR : (k : ℝ) * Real.log P ≤ R) : P ^ k ≤ Real.exp R := by
  calc P ^ k = Real.exp (Real.log P) ^ k := by rw [Real.exp_log hP]
    _ = Real.exp (k * Real.log P) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp R := Real.exp_le_exp.2 hR

private theorem ftRe_affine (a d : ℂ) (τ : ℝ) : (a + (τ : ℂ) * d).re = a.re + τ * d.re := by
  simp [Complex.add_re, Complex.mul_re]

/-- The shape of the error of the three-sided path, bounded by one factor times the two small quantities. -/
private theorem ftRHS_le {e0 e1 x1 Hb E Q C1 d1 Qb C2 G1 d2 G2 a H D Qm g : ℝ}
    (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hHb0 : 0 ≤ Hb) (hQb0 : 0 ≤ Qb) (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (he00 : 0 ≤ e0) (he10 : 0 ≤ e1) (hx10 : 0 ≤ x1) (ha : 0 ≤ a)
    (he0 : e0 ≤ a * E) (he1 : e1 ≤ a * E) (hx1 : x1 ≤ 2) (hHb : Hb ≤ H) (hd1' : d1 ≤ D) (hd2' : d2 ≤ D)
    (hQb : Qb ≤ Qm) (hG1' : G1 ≤ g) (hG2' : G2 ≤ g) :
    ((8 / 7 * (e1 + x1 * e0 + Hb * (2 * E + Q) * C1) + d1 * (Qb * (E + Q) * C2)) * G1 +
        d2 * (Qb * (E + Q) * C2)) * G2 ≤
      ((8 / 7 * (3 * a + 2 * H * C1) + D * Qm * C2) * g + D * Qm * C2) * g * (E + Q) := by
  have hEQ : 0 ≤ E + Q := by linarith
  have hD : 0 ≤ D := hd1.trans hd1'
  have hQm : 0 ≤ Qm := hQb0.trans hQb
  have hH : 0 ≤ H := hHb0.trans hHb
  have hg : 0 ≤ g := hG1.trans hG1'
  have h1 : x1 * e0 ≤ 2 * (a * E) := mul_le_mul hx1 he0 he00 (by norm_num)
  have h2 : Hb * (2 * E + Q) * C1 ≤ H * (2 * (E + Q)) * C1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hHb (by linarith) (by linarith) hH) hC1
  have h3 : d1 * (Qb * (E + Q) * C2) ≤ D * (Qm * (E + Q) * C2) :=
    mul_le_mul hd1' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQb hEQ) hC2) (by positivity) hD
  have h4 : d2 * (Qb * (E + Q) * C2) ≤ D * (Qm * (E + Q) * C2) :=
    mul_le_mul hd2' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQb hEQ) hC2) (by positivity) hD
  have hin : 8 / 7 * (e1 + x1 * e0 + Hb * (2 * E + Q) * C1) + d1 * (Qb * (E + Q) * C2) ≤
      8 / 7 * (a * E + 2 * (a * E) + H * (2 * (E + Q)) * C1) + D * (Qm * (E + Q) * C2) := by
    have := add_le_add (add_le_add he1 h1) h2
    nlinarith
  have hin0 : 0 ≤ 8 / 7 * (e1 + x1 * e0 + Hb * (2 * E + Q) * C1) + d1 * (Qb * (E + Q) * C2) := by positivity
  have hmid : (8 / 7 * (e1 + x1 * e0 + Hb * (2 * E + Q) * C1) + d1 * (Qb * (E + Q) * C2)) * G1 +
        d2 * (Qb * (E + Q) * C2) ≤
      (8 / 7 * (a * E + 2 * (a * E) + H * (2 * (E + Q)) * C1) + D * (Qm * (E + Q) * C2)) * g +
        D * (Qm * (E + Q) * C2) :=
    add_le_add (mul_le_mul hin hG1' hG1 (hin0.trans hin)) h4
  have hmid0 : 0 ≤ (8 / 7 * (e1 + x1 * e0 + Hb * (2 * E + Q) * C1) + d1 * (Qb * (E + Q) * C2)) * G1 +
      d2 * (Qb * (E + Q) * C2) := by positivity
  calc _ ≤ ((8 / 7 * (a * E + 2 * (a * E) + H * (2 * (E + Q)) * C1) + D * (Qm * (E + Q) * C2)) * g +
        D * (Qm * (E + Q) * C2)) * g := mul_le_mul hmid hG2' hG2 (hmid0.trans hmid)
    _ ≤ ((8 / 7 * (3 * a + 2 * H * C1) + D * Qm * C2) * (E + Q) * g + D * (Qm * (E + Q) * C2)) * g := by
        have hX : 8 / 7 * (a * E + 2 * (a * E) + H * (2 * (E + Q)) * C1) + D * (Qm * (E + Q) * C2) ≤
            (8 / 7 * (3 * a + 2 * H * C1) + D * Qm * C2) * (E + Q) := by nlinarith [mul_nonneg ha hQ]
        gcongr
    _ = _ := by ring

/-! ### Library part OP: the explicit core -/

section CoreExplicit

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S)

private theorem ftExp_small_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 3 / 512) : Real.exp y ≤ 65 / 64 := by
  have := ftT_exp_small hy0 (by linarith)
  linarith

private theorem ftLog_two_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2) ≤ 2 := by have := ftT_exp_small (x := 1 / 2) (by norm_num) (by norm_num); linarith
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private theorem ftLog_ge_half {P : ℝ} (hP : 2 ≤ P) : (1 / 2 : ℝ) ≤ Real.log P :=
  ftLog_two_half.trans (Real.log_le_log (by norm_num) hP)

/-- The real parts along a symmetric three-sided path. -/
private theorem ftSym_path {L θ₁ : ℂ} (hθ0 : 0 ≤ θ₁.re) (hθ1 : θ₁.re ≤ L.re / 4) :
    (∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (0 + (τ : ℂ) * (θ₁ - 0)).re ∧ 3 * L.re / 8 ≤ (L - (0 + (τ : ℂ) * (θ₁ - 0))).re) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (θ₁ + (τ : ℂ) * (L - θ₁ - θ₁)).re ∧
      0 ≤ (L - (θ₁ + (τ : ℂ) * (L - θ₁ - θ₁))).re) ∧
    (∀ τ ∈ Icc (0 : ℝ) (1 / 2), 3 * L.re / 8 ≤ (L - (θ₁ + (τ : ℂ) * (L - θ₁ - θ₁))).re) ∧
    (∀ τ ∈ Icc (1 / 2 : ℝ) 1, 3 * L.re / 8 ≤ (θ₁ + (τ : ℂ) * (L - θ₁ - θ₁)).re) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, 3 * L.re / 8 ≤ (L - θ₁ + (τ : ℂ) * (L - (L - θ₁))).re ∧
      0 ≤ (L - (L - θ₁ + (τ : ℂ) * (L - (L - θ₁)))).re) := by
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩ <;>
    simp only [ftRe_affine, Complex.sub_re, Complex.zero_re, sub_zero, zero_add, Complex.re_ofReal_mul] <;>
    obtain ⟨h1, h2⟩ := hτ
  · exact ⟨mul_nonneg h1 hθ0, by nlinarith⟩
  · constructor <;> nlinarith
  · nlinarith
  · nlinarith
  · constructor <;> nlinarith

/-- The integrated layer size along the second half of the middle side of a symmetric path. -/
private theorem ftSym_mid_integral {f : ℝ} (hf : 0 < f) {L θ₁ : ℂ} (hθ0 : 0 ≤ θ₁.re) (hθ1 : θ₁.re ≤ L.re / 4)
    (hd1 : ‖(L - θ₁ - θ₁) / 2‖ ≤ 2 * ‖L‖) (hLf : ‖L‖ * Real.exp (-(f * L.re / 2)) ≤ 1)
    (hI : ‖L‖ * Real.exp (-(f * θ₁.re)) ≤ 1) :
    ∫ τ in (0 : ℝ)..1, ‖(L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁))‖ *
      (Real.exp (-(f * ((θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)) +
          (τ : ℂ) * ((L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)))).re)) +
        Real.exp (-(f * (L - ((θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)) +
          (τ : ℂ) * ((L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁))))).re))) ≤ 4 := by
  refine (Real.le_norm_self _).trans ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) fun τ hτ => ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hτ
  obtain ⟨hτ1, hτ2⟩ := hτ
  have hd : ‖(L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁))‖ ≤ 2 * ‖L‖ := by
    have e : (L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)) = (L - θ₁ - θ₁) / 2 := by push_cast; ring
    rw [e]; exact hd1
  have hre1 : L.re / 2 ≤ ((θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)) +
      (τ : ℂ) * ((L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)))).re := by
    simp only [ftRe_affine, Complex.sub_re, Complex.re_ofReal_mul]; nlinarith
  have hre2 : θ₁.re ≤ (L - ((θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁)) +
      (τ : ℂ) * ((L - θ₁) - (θ₁ + ((1 / 2 : ℝ) : ℂ) * ((L - θ₁) - θ₁))))).re := by
    simp only [ftRe_affine, Complex.sub_re, Complex.re_ofReal_mul]; nlinarith
  have he1 := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hre1 hf.le))
  have he2 := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hre2 hf.le))
  rw [Real.norm_of_nonneg (by positivity)]
  have e3 : f * (L.re / 2) = f * L.re / 2 := by ring
  rw [e3] at he1
  calc _ ≤ 2 * ‖L‖ * (Real.exp (-(f * L.re / 2)) + Real.exp (-(f * θ₁.re))) :=
        mul_le_mul hd (add_le_add he1 he2) (by positivity) (by positivity)
    _ = 2 * (‖L‖ * Real.exp (-(f * L.re / 2))) + 2 * (‖L‖ * Real.exp (-(f * θ₁.re))) := by ring
    _ ≤ 4 := by linarith

end CoreExplicit

/-! ### Library part OQ: the straight path in fast time -/

/-- A real-time solution of the damped equation is a solution in fast time along the straight segment `0 → L`. -/
private theorem ftSegment_of_real_time (h : S.damped = true) {L W : ℂ} (hL : L ≠ 0) {pt : MixedCoefficientPoint S}
    {z : ℝ → ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt z (mixedFastField S L W t (z t) pt) (Icc 0 1) t) :
    FtSegment S L (W / L) pt 0 L z := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := hz τ hτ
  refine ⟨h1, ?_⟩
  have e : (L - 0) * (-(W / L) * z τ + ftG S pt.2.2.2 (ftW S L (0 + (τ : ℂ) * (L - 0)) pt) (z τ)) =
      mixedFastField S L W τ (z τ) pt := by
    unfold mixedFastField ftG
    rw [ftW_profiles S h L W (τ : ℂ) pt]
    have e2 : (0 : ℂ) + (τ : ℂ) * (L - 0) = L * τ := by ring
    rw [e2]
    field_simp
    ring
  rw [e]; exact h2

/-- The straight segment split at a quarter and three quarters. -/
private theorem ftStraight_split {L c : ℂ} {pt : MixedCoefficientPoint S} {z : ℝ → ℂ} (hz : FtSegment S L c pt 0 L z) :
    ∃ ζ₀ ζ₁ ζ₂ : ℝ → ℂ, FtSegment S L c pt 0 (L / 4) ζ₀ ∧ FtSegment S L c pt (L / 4) (L - L / 4) ζ₁ ∧
      FtSegment S L c pt (L - L / 4) L ζ₂ ∧ ζ₀ 0 = z 0 ∧ ζ₁ 0 = ζ₀ 1 ∧ ζ₂ 0 = ζ₁ 1 ∧ ζ₂ 1 = z 1 := by
  have h0 := ftSegment_restrict_left hz (τ₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
  have hr := ftSegment_restrict_right hz (τ₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
  have h1 := ftSegment_restrict_left hr (τ₀ := 2 / 3) ⟨by norm_num, by norm_num⟩
  have h2 := ftSegment_restrict_right hz (τ₀ := 3 / 4) ⟨by norm_num, by norm_num⟩
  have e1 : (0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * (L - 0) = L / 4 := by push_cast; ring
  have e2 : L / 4 + ((2 / 3 : ℝ) : ℂ) * (L - L / 4) = L - L / 4 := by push_cast; ring
  have e3 : (0 : ℂ) + ((3 / 4 : ℝ) : ℂ) * (L - 0) = L - L / 4 := by push_cast; ring
  rw [e1] at h0 h1
  rw [e2] at h1
  rw [e3] at h2
  refine ⟨_, _, _, h0, h1, h2, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Library part PA: pole margins, the right shift of the layers and scaled substitutions -/

/-- Detunings below half the imaginary margin keep a pole margin of half the imaginary margin. -/
private theorem ftPoleMargin_of_margin {M : ℕ} {c z : ℂ} {m : ℝ} (η : ComplexSpace S.ordinaryDimension) (hm : m ≤ |c.im|)
    (hz : ‖z‖ < m / 2) : mixedChartPoleMargin S M (c, z, η) (m / 2) := by
  intro μ l hl _
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by
    have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
    exact_mod_cast this
  have hzi : |z.im| < m / 2 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  have him : ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)).im = (l : ℝ) * (c.im - z.im) := by
    simp [Complex.add_im, Complex.mul_im]
  have hcz : m / 2 ≤ |c.im - z.im| := by
    have := abs_sub_abs_le_abs_sub c.im z.im
    linarith
  calc m / 2 ≤ |(l : ℝ)| * |c.im - z.im| := by nlinarith [abs_nonneg (l : ℝ), abs_nonneg (c.im - z.im)]
    _ = |((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)).im| := by rw [him, abs_mul]
    _ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)‖ := Complex.abs_im_le_norm _

private theorem ftDomain_of_margin {Nc M : ℕ} {pr m : ℝ} {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M pr) (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {z : ℂ}
    (hz : ‖z‖ < m / 2) : (x.1, z, x.2.2) ∈ mixedFastChartDomain S Nc M pr := by
  obtain ⟨h1, h2, _, h4, _, h6⟩ := hx
  refine ⟨h1, h2, by show ‖z‖ < 1; linarith, h4, ?_, h6⟩
  intro μ l hl hlM
  have := ftPoleMargin_of_margin (S := S) (M := M) x.2.2 hm hz μ l hl hlM
  intro h0
  rw [h0, norm_zero] at this
  linarith

/-- A state composition depends only on the germs of the state family at the origin. -/
private theorem mixedStateComposition_congr_nhds (S : MixedSpec) {F F' : MixedFastIndex S → ℂ → ℂ}
    (hF : ∀ κ, F κ =ᶠ[𝓝 0] F' κ) (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) :
    mixedStateComposition S F φ μ = mixedStateComposition S F' φ μ := by
  have e : ∀ ν : Fin (S.left.count + S.right.count + 1) → ℕ,
      iteratedDeriv (ν (Fin.last _)) (F (fun i => ν (Fin.castAdd 1 i))) 0 =
        iteratedDeriv (ν (Fin.last _)) (F' (fun i => ν (Fin.castAdd 1 i))) 0 :=
    fun ν => (hF _).iteratedDeriv_eq _
  simp only [mixedStateComposition, mixedStateTaylorPolynomial, e]

private theorem ftT_fastMonomial_mul {n : ℕ} (d w : ComplexSpace n) (ν : Fin n → ℕ) :
    fastMonomial (fun i => d i * w i) ν = fastMonomial d ν * fastMonomial w ν := by
  unfold fastMonomial
  rw [← Finset.prod_mul_distrib]
  simp [mul_pow]

/-- The amplitude-one coefficient point. -/
private def ftOnePt (S : MixedSpec) : MixedCoefficientPoint S := (fun _ => 1, fun _ => 1, 0, 0)

/-- The right shift of the layers by `s`: the right layers are multiplied by `e^{-b_j s}`, the left ones are kept. -/
private def ftDs (S : MixedSpec) (s : ℝ) : ComplexSpace (S.left.count + S.right.count) := ftW S (s : ℂ) 0 (ftOnePt S)

private theorem ftDs_monomial (S : MixedSpec) (s : ℝ) (ν : MixedFastIndex S) :
    fastMonomial (ftDs S s) ν = Complex.exp (-(mixedChartRightCharge S ν : ℂ) * (s : ℂ)) := by
  unfold ftDs
  rw [ftW_monomial]
  have h0 : fastAmplitudes (ftOnePt S) = fun _ => (1 : ℂ) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fastAmplitudes, ftOnePt]
  have h1 : fastMonomial (fastAmplitudes (ftOnePt S)) ν = 1 := by
    rw [h0]; simp [fastMonomial]
  rw [h1, one_mul]
  congr 1
  ring

private theorem ftDs_norm (S : MixedSpec) (s : ℝ) (ν : MixedFastIndex S) :
    ‖fastMonomial (ftDs S s) ν‖ = Real.exp (-((mixedChartRightCharge S ν : ℝ) * s)) := by
  rw [ftDs_monomial, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private theorem ftDs_le_one (h : S.damped = true) {s : ℝ} (hs : 0 ≤ s) (ν : MixedFastIndex S) :
    ‖fastMonomial (ftDs S s) ν‖ ≤ 1 := by
  rw [ftDs_norm]
  have hB : (0 : ℝ) ≤ (mixedChartRightCharge S ν : ℝ) := by exact_mod_cast (ftCharge_nonneg h ν).2
  exact Real.exp_le_one_iff.2 (by nlinarith)

private theorem ftDs_balanced (h : S.damped = true) {s : ℝ} (hs : 0 ≤ s) {ν : MixedFastIndex S} (hν : ν ≠ 0)
    (hbal : mixedChartImbalance S ν = 0) :
    ‖fastMonomial (ftDs S s) ν‖ ≤ Real.exp (-((fastOmega S : ℝ) * s)) := by
  rw [ftDs_norm]
  have hA := ftBalanced_charge_ge h hν hbal
  have hRL : (mixedChartRightCharge S ν : ℝ) = (mixedChartLeftCharge S ν : ℝ) := by
    have : mixedChartRightCharge S ν = mixedChartLeftCharge S ν := by
      unfold mixedChartImbalance at hbal; linarith
    exact_mod_cast this
  apply Real.exp_le_exp.2
  rw [hRL]
  nlinarith

/-- The path layers are the right shift of the path layers of the shortened passage. -/
private theorem ftW_shift (S : MixedSpec) (L θ : ℂ) (pt : MixedCoefficientPoint S) (s : ℝ) :
    ftW S L θ pt = fun i => ftDs S s i * ftW S (L - s) θ pt i := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [ftDs, ftW, ftOnePt]
  · simp only [ftDs, ftW, ftOnePt, Fin.append_right, one_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring

section Margin

variable (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The fiber constant of the meromorphic bounds at fiber order `M` and pole margin `m / 2`. -/
private def ftKfibM (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) (c : ℂ) (m : ℝ) : ℝ :=
  (Φ.meromorphic_bounds M hM).choose * (1 + ‖c‖ + (m / 2)⁻¹) ^ (Φ.meromorphic_bounds M hM).choose_spec.choose

private theorem ftKfibM_nonneg (c : ℂ) {m : ℝ} (hm : 0 < m) : 0 ≤ ftKfibM Φ M hM c m := by
  unfold ftKfibM
  have := (Φ.meromorphic_bounds M hM).choose_spec.choose_spec.1
  have : 0 < (m / 2)⁻¹ := by positivity
  positivity

/-- The fibers near the scalar detuning, with a margin: analytic in the detuning and summable with the fiber constant. -/
private theorem ftFiberSub_dataM {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    (∀ ν, DifferentiableOn ℂ (fun z => (Φ.chart Nc M hN hM).fiber k ν (x.1, z, x.2.2)) (Metric.ball 0 (m / 2))) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (m / 2),
      Summable (fun ν => ‖(Φ.chart Nc M hN hM).fiber k ν (x.1, z, x.2.2)‖ * Φ.amplitude ^ additiveFastDegree ν) ∧
      ∑' ν, ‖(Φ.chart Nc M hN hM).fiber k ν (x.1, z, x.2.2)‖ * Φ.amplitude ^ additiveFastDegree ν ≤
        ftKfibM Φ M hM x.1 m) ∧
    ∀ ν, ∀ z ∈ Metric.ball (0 : ℂ) (m / 2),
      ‖(Φ.chart Nc M hN hM).fiber k ν (x.1, z, x.2.2)‖ ≤
        ftKfibM Φ M hM x.1 m * (Φ.amplitude⁻¹) ^ additiveFastDegree ν := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hdom : ∀ z ∈ Metric.ball (0 : ℂ) (m / 2),
      (x.1, z, x.2.2) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    fun z hz => ftDomain_of_margin hx hm0 hm1 hm (mem_ball_zero_iff.mp hz)
  have hspec := (Φ.meromorphic_bounds M hM).choose_spec.choose_spec.2
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) (m / 2),
      Summable (fun ν => ‖χ.fiber k ν (x.1, z, x.2.2)‖ * Φ.amplitude ^ additiveFastDegree ν) ∧
      ∑' ν, ‖χ.fiber k ν (x.1, z, x.2.2)‖ * Φ.amplitude ^ additiveFastDegree ν ≤ ftKfibM Φ M hM x.1 m := by
    intro z hz
    obtain ⟨-, -, hfb⟩ := hspec Nc hN (x.1, z, x.2.2) (m / 2) (hdom z hz) (by positivity) (by linarith)
      (ftPoleMargin_of_margin x.2.2 hm (mem_ball_zero_iff.mp hz))
    obtain ⟨hs, hle⟩ := hfb k hk1 hkM
    refine ⟨hs, ?_⟩
    unfold ftKfibM
    simpa using hle
  refine ⟨fun ν z hz => ?_, hsum, fun ν z hz => ?_⟩
  · have ha := χ.fiber_analytic k hk1 hkM ν (x.1, z, x.2.2) (hdom z hz)
    have hl : AnalyticAt ℂ (fun z : ℂ => ((x.1, z, x.2.2) : MixedChartParameter S)) z :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    exact (AnalyticAt.comp (g := χ.fiber k ν) (f := fun z : ℂ => ((x.1, z, x.2.2) : MixedChartParameter S))
      ha hl).differentiableAt.differentiableWithinAt
  · obtain ⟨hs, hle⟩ := hsum z hz
    have h1 := hs.le_tsum ν (fun j _ => by positivity)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h1.trans hle

/-- The input constants near the scalar detuning, with a margin. -/
private theorem ftInputConstantSub_dataM (h : S.damped = true) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) :
    (∀ ν, DifferentiableOn ℂ (fun z => (Φ.chart Nc M hN hM).inputConstant ν (x.1, z, x.2.2))
      (Metric.ball 0 (m / 2))) ∧
    ∀ ν, ∀ z ∈ Metric.ball (0 : ℂ) (m / 2), ‖(Φ.chart Nc M hN hM).inputConstant ν (x.1, z, x.2.2)‖ ≤
      2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hdom : ∀ z ∈ Metric.ball (0 : ℂ) (m / 2),
      (x.1, z, x.2.2) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    fun z hz => ftDomain_of_margin hx hm0 hm1 hm (mem_ball_zero_iff.mp hz)
  refine ⟨fun ν z hz => ?_, fun ν z hz => ?_⟩
  · have ha := χ.constant_analytic ν (x.1, z, x.2.2) (hdom z hz)
    have hl : AnalyticAt ℂ (fun z : ℂ => ((x.1, z, x.2.2) : MixedChartParameter S)) z :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    exact (AnalyticAt.comp (g := χ.inputConstant ν) (f := fun z : ℂ => ((x.1, z, x.2.2) : MixedChartParameter S))
      ha hl).differentiableAt.differentiableWithinAt
  · have hz' := mem_ball_zero_iff.mp hz
    have hIm' : 0 < |(x.1, z, x.2.2).1.im| := by simp only; linarith
    have hβ' : 2 * ‖(x.1, z, x.2.2).2.1‖ ≤ |(x.1, z, x.2.2).1.im| := by simp only; linarith
    have h2 := ftInputConstant_bound h Φ hN hM (hdom z hz) hη hIm' hβ' ν
    have h3 : 2 / |x.1.im| ≤ 2 / m := div_le_div_of_nonneg_left (by norm_num) hm0 hm
    have hg : 0 ≤ S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν := by
      have := S.field.bound_positive; positivity
    calc _ ≤ _ := h2
      _ ≤ 2 / m * (S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν) :=
          mul_le_mul_of_nonneg_right h3 hg
      _ = _ := by unfold ftCf; ring

/-- The balanced detuning series with right-shifted coefficients is small. -/
private theorem ftBetaD_norm_le (h : S.damped = true) (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius)) {s : ℝ} (hs : 0 ≤ s)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 4 * Φ.amplitude) :
    ‖∑' κ, (fastMonomial (ftDs S s) κ * χ.beta κ x) * fastMonomial w κ‖ ≤
      Real.exp (-((fastOmega S : ℝ) * s)) / 4 := by
  have hamp := Φ.amplitude_positive
  have hρ : (0 : ℝ) < 4 * Φ.amplitude := by positivity
  have hb : Summable (fun κ => ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) χ.beta_summable
  set e : ℝ := Real.exp (-((fastOmega S : ℝ) * s)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hterm : ∀ κ, ‖(fastMonomial (ftDs S s) κ * χ.beta κ x) * fastMonomial w κ‖ ≤
      e * (‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) := by
    intro κ
    by_cases hβ0 : χ.beta κ x = 0
    · simp [hβ0]
    · have hbal : mixedChartImbalance S κ = 0 := by
        by_contra hne; exact hβ0 (χ.beta_support κ x (Or.inl hne))
      have hκ0 : κ ≠ 0 := by
        intro h0; exact hβ0 (χ.beta_support κ x (Or.inr (Or.inr h0)))
      have hd := ftDs_balanced h hs hκ0 hbal
      have hwκ := ftT_norm_fastMonomial_le hρ.le w hw κ
      rw [norm_mul, norm_mul]
      calc ‖fastMonomial (ftDs S s) κ‖ * ‖χ.beta κ x‖ * ‖fastMonomial w κ‖ ≤
          e * ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ := by gcongr
        _ = _ := by ring
  have hs1 : Summable (fun κ => e * (‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ)) := hb.mul_left e
  calc _ ≤ ∑' κ, ‖(fastMonomial (ftDs S s) κ * χ.beta κ x) * fastMonomial w κ‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs1)
    _ ≤ ∑' κ, e * (‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs1) hs1
    _ = e * ∑' κ, ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ := tsum_mul_left
    _ ≤ e * (1 / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ he0
        calc _ ≤ ∑' κ, χ.betaMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ :=
              Summable.tsum_le_tsum (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) hb
                χ.beta_summable
          _ ≤ 1 / 4 := χ.beta_small.le
    _ = _ := by ring

end Margin

/-- Evaluation of a state composition with layer-scaled data. -/
private theorem ftSubScaled_eval (S : MixedSpec) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (F : MixedFastIndex S → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : MixedFastIndex S → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : MixedFastIndex S → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ)) (hφ0 : φ 0 = 0)
    (d : ComplexSpace (S.left.count + S.right.count)) (hd : ∀ ν, ‖fastMonomial d ν‖ ≤ 1)
    (hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial d κ * φ κ) * fastMonomial w κ‖ < R)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ < ρ) :
    HasSum (fun μ => fastMonomial d μ * mixedStateComposition S F φ μ * fastMonomial w μ)
      (∑' ν, fastMonomial d ν * F ν (∑' κ, (fastMonomial d κ * φ κ) * fastMonomial w κ) * fastMonomial w ν) := by
  have hFd : ∀ ν, DifferentiableOn ℂ (fun z => fastMonomial d ν * F ν z) (Metric.ball 0 R) :=
    fun ν => (hF ν).const_mul _
  have hFdB : ∀ ν, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖fastMonomial d ν * F ν v‖ ≤ B ν := fun ν v hv => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hd ν)).trans (hFB ν v hv)
  have hφd : Summable (fun κ => ‖fastMonomial d κ * φ κ‖ * ρ ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun κ => mul_le_mul_of_nonneg_right (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hd κ)) (by positivity)) hφ
  have hφd0 : fastMonomial d 0 * φ 0 = 0 := by rw [hφ0, mul_zero]
  have hs := ftSub_eval S hρ hR (fun ν z => fastMonomial d ν * F ν z) hFd B hFdB hB
    (fun κ => fastMonomial d κ * φ κ) hφd hφd0 hφR hw
  have e : ∀ μ, mixedStateComposition S (fun ν z => fastMonomial d ν * F ν z) (fun κ => fastMonomial d κ * φ κ) μ =
      fastMonomial d μ * mixedStateComposition S F φ μ := fun μ => mixedStateComposition_layer_scale S F φ d μ
  simp only [e] at hs
  exact hs

/-- The Cauchy bound of a state composition with layer-scaled data. -/
private theorem ftSubScaled_coeff_le (S : MixedSpec) {ρ R r : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hr : 0 < r) (hrρ : r < ρ)
    (F : MixedFastIndex S → ℂ → ℂ) (hF : ∀ μ, DifferentiableOn ℂ (F μ) (Metric.ball 0 R))
    (B : MixedFastIndex S → ℝ) (hFB : ∀ μ, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖F μ v‖ ≤ B μ)
    (hB : Summable (fun μ => B μ * ρ ^ additiveFastDegree μ))
    (φ : MixedFastIndex S → ℂ) (hφ : Summable (fun μ => ‖φ μ‖ * ρ ^ additiveFastDegree μ)) (hφ0 : φ 0 = 0)
    (d : ComplexSpace (S.left.count + S.right.count)) (hd : ∀ ν, ‖fastMonomial d ν‖ ≤ 1)
    (hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial d κ * φ κ) * fastMonomial w κ‖ < R) (μ : MixedFastIndex S) :
    ‖fastMonomial d μ * mixedStateComposition S F φ μ‖ ≤
      (∑' ν, B ν * r ^ additiveFastDegree ν) * (r⁻¹) ^ additiveFastDegree μ := by
  have hFd : ∀ ν, DifferentiableOn ℂ (fun z => fastMonomial d ν * F ν z) (Metric.ball 0 R) :=
    fun ν => (hF ν).const_mul _
  have hFdB : ∀ ν, ∀ v ∈ Metric.ball (0 : ℂ) R, ‖fastMonomial d ν * F ν v‖ ≤ B ν := fun ν v hv => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hd ν)).trans (hFB ν v hv)
  have hφd : Summable (fun κ => ‖fastMonomial d κ * φ κ‖ * ρ ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun κ => mul_le_mul_of_nonneg_right (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hd κ)) (by positivity)) hφ
  have hφd0 : fastMonomial d 0 * φ 0 = 0 := by rw [hφ0, mul_zero]
  have han := ftSub_analytic S hρ hR (fun ν z => fastMonomial d ν * F ν z) hFd B hFdB hB
    (fun κ => fastMonomial d κ * φ κ) hφd hφR
  have hcoef := ftT_mixedStateComposition S hρ hR (fun ν z => fastMonomial d ν * F ν z) hFd B hFdB hB
    (fun κ => fastMonomial d κ * φ κ) hφd hφd0 μ
  rw [← mixedStateComposition_layer_scale S F φ d μ, ← hcoef]
  have hB0 : ∀ ν, 0 ≤ B ν := fun ν => (norm_nonneg _).trans (hFB ν 0 (Metric.mem_ball_self hR))
  have hBr : Summable (fun ν => B ν * r ^ additiveFastDegree ν) :=
    Summable.of_nonneg_of_le (fun ν => mul_nonneg (hB0 ν) (by positivity))
      (fun ν => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrρ.le _) (hB0 ν)) hB
  refine ftT_coeff_norm_le han hr (Metric.closedBall_subset_ball hrρ) (fun X hX => ?_) μ
  have hX' : ‖X‖ ≤ r := mem_closedBall_zero_iff.mp hX
  have hzR : ∑' κ, (fastMonomial d κ * φ κ) * fastMonomial X κ ∈ Metric.ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr (hφR X (by linarith))
  have hterm : ∀ ν, ‖fastMonomial d ν * F ν (∑' κ, (fastMonomial d κ * φ κ) * fastMonomial X κ) *
      fastMonomial X ν‖ ≤ B ν * r ^ additiveFastDegree ν := fun ν => by
    rw [norm_mul]
    exact mul_le_mul (hFdB ν _ hzR) (ftT_norm_fastMonomial_le hr.le X hX' ν) (norm_nonneg _) (hB0 ν)
  calc _ ≤ ∑' ν, ‖fastMonomial d ν * F ν (∑' κ, (fastMonomial d κ * φ κ) * fastMonomial X κ) *
        fastMonomial X ν‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hBr)
    _ ≤ _ := Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hBr) hBr

/-! ### Library part PB: the joint inverse at the midpoint in right-shifted layers, with a margin -/

/-- The coefficient constant of the joint inverse family with margin `m`. -/
private def ftCPM (S : MixedSpec) (sr m : ℝ) : ℝ := 2 / m * ftCf S * ftCg34 S + 4 * sr * Real.exp (1 / 16)

/-- The bound of the joint inverse defect with margin `m` on the polydisc of radius `9/16` of the amplitude. -/
private def ftHboundM (S : MixedSpec) (Φ : MixedFastChartLibrary S) (κ : ℂ) (m : ℝ) : ℝ :=
  ftCPM S Φ.stateRadius m * ftCg38 S + ‖κ‖ * (9 * Φ.amplitude / 16)

private theorem ftCPM_nonneg (S : MixedSpec) {sr m : ℝ} (hsr : 0 ≤ sr) (hm : 0 < m) : 0 ≤ ftCPM S sr m := by
  unfold ftCPM; have := ftCf_nonneg S; have := ftCg34_nonneg S; positivity

section MidpointD

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The coefficients of the output coordinate with substituted fibers, layer-scaled by `d`. -/
private def ftTauSubD (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (d : ComplexSpace (S.left.count + S.right.count)) (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℂ :=
  fastMonomial d (fun i => α (Fin.castAdd 1 i)) * ftTauSub Φ χ x κ α

/-- The layer-scaled output coordinate with substituted fibers. -/
private def ftToutSubD (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (d : ComplexSpace (S.left.count + S.right.count)) (Z : ComplexSpace (S.left.count + S.right.count + 1)) : ℂ :=
  ∑' α, ftTauSubD Φ χ x κ d α * fastMonomial Z α

/-- Its size on the polydisc of radius `5/8` of the amplitude. -/
private def ftTsubBoundD (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (d : ComplexSpace (S.left.count + S.right.count)) : ℝ :=
  ∑' α, ‖ftTauSubD Φ χ x κ d α‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree α

/-- The layer-scaled state family of the joint inverse. -/
private def ftFpD (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (d : ComplexSpace (S.left.count + S.right.count)) (ν : MixedFastIndex S) (v : ℂ) : ℂ :=
  fastMonomial d ν * ftFp Φ χ x ν v

/-- The layer-scaled defect of the joint inverse. -/
private def ftHmidD (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (d : ComplexSpace (S.left.count + S.right.count)) (Z : ComplexSpace (S.left.count + S.right.count + 1)) : ℂ :=
  (∑' ν, ftFpD Φ χ x d ν (ftToutSubD Φ χ x κ d Z) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν) -
    κ * Z (Fin.last _)

/-- The layer-scaled fiber coefficients of the substituted output coordinate. -/
private def ftTdSubD (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius) (x : MixedChartParameter S)
    (κ : ℂ) (d : ComplexSpace (S.left.count + S.right.count)) (m : ℕ) (μ : MixedFastIndex S) : ℂ :=
  fastMonomial d μ * ftTdSub Φ χ x κ m μ

private theorem ftTauSubD_eq (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    (x : MixedChartParameter S) (κ : ℂ) (d : ComplexSpace (S.left.count + S.right.count))
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ftTauSubD Φ χ x κ d α =
      if α (Fin.last _) ≤ M then ftTdSubD Φ χ x κ d (α (Fin.last _)) (fun i => α (Fin.castAdd 1 i)) else 0 := by
  unfold ftTauSubD ftTdSubD
  rw [ftTauSub_eq Φ χ x κ]
  split_ifs <;> simp

include h in
/-- The substituted fibers in right-shifted layers: Cauchy bound with a margin. -/
private theorem ftFsD_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) (ν : MixedFastIndex S) :
    ‖fastMonomial (ftDs S s) ν * mixedDetuningSubstitution S ((Φ.chart Nc M hN hM).fiber k)
        (Φ.chart Nc M hN hM).beta x ν‖ ≤
      ftKfibM Φ M hM x.1 m * ftCg34 S * ((3 * Φ.amplitude / 4)⁻¹) ^ additiveFastDegree ν := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hK := ftKfibM_nonneg Φ hM x.1 hm0
  obtain ⟨hdiff, -, hper⟩ := ftFiberSub_dataM Φ hN hM hx hm0 hm1 hm hk1 hkM
  set ρ : ℝ := 7 * Φ.amplitude / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hB : Summable (fun ν : MixedFastIndex S =>
      ftKfibM Φ M hM x.1 m * (Φ.amplitude⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by positivity : (0 : ℝ) ≤ 7 / 8)
      (by norm_num)).mul_left (ftKfibM Φ M hM x.1 m)).congr fun ν => ?_
    rw [ftT_geom_ratio hamp hρ0.le]
    congr 2
    rw [hρ]; field_simp
  have hφ := ftBeta_summable Φ χ hx hρ0.le (by linarith)
  have hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial (ftDs S s) κ * χ.beta κ x) * fastMonomial w κ‖ < m / 2 := by
    intro w hw
    have := ftBetaD_norm_le Φ h χ hx hs (w := w) (by linarith)
    linarith
  have hc := ftSubScaled_coeff_le S hρ0 (by positivity : (0 : ℝ) < m / 2) (by positivity : (0 : ℝ) < 3 * Φ.amplitude / 4)
    (by linarith) (fun ν z => χ.fiber k ν (x.1, z, x.2.2)) hdiff _ hper hB (fun κ => χ.beta κ x) hφ
    (χ.beta_support 0 x (Or.inr (Or.inr rfl))) (ftDs S s) (ftDs_le_one h hs) hφR ν
  have hsum : (∑' ν : MixedFastIndex S, ftKfibM Φ M hM x.1 m * (Φ.amplitude⁻¹) ^ additiveFastDegree ν *
      (3 * Φ.amplitude / 4) ^ additiveFastDegree ν) = ftKfibM Φ M hM x.1 m * ftCg34 S := by
    unfold ftCg34
    rw [← tsum_mul_left]
    refine tsum_congr fun ν => ?_
    rw [ftT_geom_ratio hamp (by positivity)]
    congr 2
    field_simp
  rw [hsum] at hc
  exact hc

include h in
/-- The substituted input constants in right-shifted layers: Cauchy bound with a margin. -/
private theorem ftKsubD_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (ν : MixedFastIndex S) :
    ‖fastMonomial (ftDs S s) ν * ftKsub Φ (Φ.chart Nc M hN hM) x ν‖ ≤
      2 / m * ftCf S * ftCg34 S * ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hCf := ftCf_nonneg S
  obtain ⟨hdiff, hbd⟩ := ftInputConstantSub_dataM Φ hN hM h hx hη hm0 hm1 hm
  set ρ : ℝ := 7 * Φ.amplitude / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hB : Summable (fun ν : MixedFastIndex S =>
      2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by positivity : (0 : ℝ) ≤ 7 / 8)
      (by norm_num)).mul_left (2 / m * ftCf S)).congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) hρ0.le]
    congr 2
    rw [hρ]; field_simp; ring
  have hφ := ftBeta_summable Φ χ hx hρ0.le (by linarith)
  have hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial (ftDs S s) κ * χ.beta κ x) * fastMonomial w κ‖ < m / 2 := by
    intro w hw
    have := ftBetaD_norm_le Φ h χ hx hs (w := w) (by linarith)
    linarith
  have hc := ftSubScaled_coeff_le S hρ0 (by positivity : (0 : ℝ) < m / 2) (by positivity : (0 : ℝ) < 3 * Φ.amplitude / 2)
    (by linarith) (fun ν z => χ.inputConstant ν (x.1, z, x.2.2)) hdiff _ hbd hB (fun κ => χ.beta κ x) hφ
    (χ.beta_support 0 x (Or.inr (Or.inr rfl))) (ftDs S s) (ftDs_le_one h hs) hφR ν
  have hsum : (∑' ν : MixedFastIndex S, 2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν *
      (3 * Φ.amplitude / 2) ^ additiveFastDegree ν) = 2 / m * ftCf S * ftCg34 S := by
    unfold ftCg34
    rw [← tsum_mul_left]
    refine tsum_congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) (by positivity)]
    congr 2
    field_simp; ring
  rw [hsum] at hc
  exact hc

/-- With a margin, the substituted input coordinate is the substituted input constant plus the state part (a formal
identity: the state part does not depend on the detuning). -/
private theorem ftPs_eq_Fp {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {v : ℂ} (hv : ‖v‖ < 4 * Φ.stateRadius)
    (ν : MixedFastIndex S) :
    mixedInputDetuningSubstitution S (Φ.chart Nc M hN hM).inputLog (Φ.chart Nc M hN hM).inputConstant
        (Φ.chart Nc M hN hM).beta x v ν = ftFp Φ (Φ.chart Nc M hN hM) x ν v := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hdom : ∀ z ∈ Metric.ball (0 : ℂ) (m / 2),
      (x.1, z, x.2.2) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    fun z hz => ftDomain_of_margin hx hm0 hm1 hm (mem_ball_zero_iff.mp hz)
  have hloc : ∀ κ, (fun z => mixedInputCoordinate χ.inputLog χ.inputConstant (x.1, z, x.2.2) v κ) =ᶠ[𝓝 0]
      (fun z => χ.inputConstant κ (x.1, z, x.2.2) +
        (mixedInputCoordinate χ.inputLog χ.inputConstant x v κ - χ.inputConstant κ x)) := by
    intro κ
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < m / 2))] with z hz
    have hu : (∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog (x.1, z, x.2.2) (v * (s : ℂ)) κ) =
        ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) κ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      unfold mixedInputUnit
      congr 1
      funext ι
      exact ((χ.scalar_independent ι x.1 z x.2.1 x.2.2 (v * (s : ℂ)) (hdom z hz) hx (ftT_ray_mem hv hs)).2.1)
    unfold mixedInputCoordinate
    rw [hu]
    ring
  have h1 := mixedStateComposition_congr_nhds S
    (F := fun κ z => mixedInputCoordinate χ.inputLog χ.inputConstant (x.1, z, x.2.2) v κ)
    (F' := fun κ z => χ.inputConstant κ (x.1, z, x.2.2) +
      (mixedInputCoordinate χ.inputLog χ.inputConstant x v κ - χ.inputConstant κ x)) hloc (fun κ => χ.beta κ x) ν
  have h2 := mixedStateComposition_add_const S (fun κ z => χ.inputConstant κ (x.1, z, x.2.2))
    (fun κ => mixedInputCoordinate χ.inputLog χ.inputConstant x v κ - χ.inputConstant κ x) (fun κ => χ.beta κ x) ν
  unfold mixedInputDetuningSubstitution
  rw [h1, h2]
  rfl

include h in
/-- The layer-scaled joint inverse family: analytic in the state, with a bound. -/
private theorem ftFpD_data {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) :
    (∀ ν, DifferentiableOn ℂ (ftFpD Φ (Φ.chart Nc M hN hM) x (ftDs S s) ν) (Metric.ball 0 (4 * Φ.stateRadius))) ∧
    (∀ ν, ∀ v ∈ Metric.ball (0 : ℂ) (4 * Φ.stateRadius), ‖ftFpD Φ (Φ.chart Nc M hN hM) x (ftDs S s) ν v‖ ≤
      ftCPM S Φ.stateRadius m * ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  refine ⟨fun ν v hv => ?_, fun ν v hv => ?_⟩
  · have hd := ftInputCoordinate_hasDerivAt χ hamp hsr hx ν (mem_ball_zero_iff.mp hv)
    exact (((hd.differentiableAt.sub (differentiableAt_const _)).const_add _).const_mul _).differentiableWithinAt
  · have hv' := mem_ball_zero_iff.mp hv
    have h1 := ftKsubD_bound h Φ hN hM hx hη hm0 hm1 hm hs hsm ν
    have h2 := ftState_bound Φ χ hx hv' ν
    have h3 : ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν ≤ ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) _
    have hd1 := ftDs_le_one h hs ν
    unfold ftFpD ftFp ftCPM
    rw [mul_add]
    calc _ ≤ ‖fastMonomial (ftDs S s) ν * ftKsub Φ χ x ν‖ + ‖fastMonomial (ftDs S s) ν *
          (mixedInputCoordinate χ.inputLog χ.inputConstant x v ν - χ.inputConstant ν x)‖ := norm_add_le _ _
      _ ≤ 2 / m * ftCf S * ftCg34 S * ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν +
          4 * Φ.stateRadius * Real.exp (1 / 16) * ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν := by
          refine add_le_add h1 ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) hd1).trans ?_
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by ring

include h in
private theorem ftTdSubD_summable {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (κ : ℂ) {k : ℕ} (hk : k ≤ M) :
    Summable (fun μ => ‖ftTdSubD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) k μ‖ *
      (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  by_cases hk0 : k = 0
  · simp only [ftTdSubD, ftTdSub, hk0, if_true]
    refine Summable.of_nonneg_of_le (fun κ => by positivity) (fun κ => ?_) χ.graph_summable
    rw [norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (ftDs_le_one h hs κ)).trans (χ.graph_bound κ x hx))
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (χ.majorants_nonnegative κ).1
  · simp only [ftTdSubD, ftTdSub, hk0, if_false]
    have hK := ftKfibM_nonneg Φ hM x.1 hm0
    have hb := ftFsD_bound h Φ hN hM hx hm0 hm1 hm hs hsm (Nat.one_le_iff_ne_zero.mpr hk0) hk
    refine Summable.of_nonneg_of_le (fun μ => by positivity) (fun μ => ?_)
      ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num)).mul_left
        (‖κ‖ ^ k * (ftKfibM Φ M hM x.1 m * ftCg34 S)))
    rw [show fastMonomial (ftDs S s) μ * (κ ^ k * mixedDetuningSubstitution S (χ.fiber k) χ.beta x μ) =
      κ ^ k * (fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber k) χ.beta x μ) by ring,
      norm_mul, norm_pow]
    calc ‖κ‖ ^ k * ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber k) χ.beta x μ‖ *
          (5 * Φ.amplitude / 8) ^ additiveFastDegree μ
        ≤ ‖κ‖ ^ k * (ftKfibM Φ M hM x.1 m * ftCg34 S * ((3 * Φ.amplitude / 4)⁻¹) ^ additiveFastDegree μ) *
          (5 * Φ.amplitude / 8) ^ additiveFastDegree μ := by gcongr; exact hb μ
      _ = _ := by
          have e : (5 * Φ.amplitude / 8) ^ additiveFastDegree μ = (5 / 6) ^ additiveFastDegree μ *
              (3 * Φ.amplitude / 4) ^ additiveFastDegree μ := by rw [← mul_pow]; congr 1; ring
          have hp : (3 * Φ.amplitude / 4) ^ additiveFastDegree μ ≠ 0 := pow_ne_zero _ (by positivity)
          rw [e, inv_pow]
          field_simp

include h in
private theorem ftTauSubD_summable {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (κ : ℂ) :
    Summable (fun α => ‖ftTauSubD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) α‖ *
      (5 * Φ.amplitude / 8) ^ additiveFastDegree α) := by
  simp_rw [ftTauSubD_eq Φ (Φ.chart Nc M hN hM) x κ (ftDs S s)]
  exact ftT_summable_fiber M _ fun k hk => ftTdSubD_summable h Φ hN hM hx hm0 hm1 hm hs hsm κ hk

include h in
/-- The layer-scaled joint inverse defect has no coefficient of left and right charge below the cutoff and fiber order
at most `M` (`08-mixed.tex:918–927`, the joint inverse of the chart). -/
private theorem ftHmidD_coeff {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (κ : ℂ)
    (hTs : ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) < 2 * Φ.stateRadius)
    (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < Nc) (hB : mixedChartRightCharge S μ < Nc) {mm : ℕ}
    (hmm : mm ≤ M) :
    AnalyticOnNhd ℂ (ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s)) (Metric.ball 0 (5 * Φ.amplitude / 8)) ∧
    multiTaylorCoefficient (ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s)) (Fin.append μ (fun _ : Fin 1 => mm)) = 0 := by
  set χ := Φ.chart Nc M hN hM with hχ
  set d := ftDs S s with hd
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  set ρ : ℝ := 5 * Φ.amplitude / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨hFd, hFb⟩ := ftFpD_data h Φ hN hM hx hη hm0 hm1 hm hs hsm
  have hτ := ftTauSubD_summable h Φ hN hM hx hm0 hm1 hm hs hsm κ
  have hTan : AnalyticOnNhd ℂ (ftToutSubD Φ χ x κ d) (Metric.ball 0 ρ) := ftT_series_analytic hρ0 _ hτ
  have hTle : ∀ Z : ComplexSpace (S.left.count + S.right.count + 1), ‖Z‖ ≤ ρ →
      ‖ftToutSubD Φ χ x κ d Z‖ < 2 * Φ.stateRadius :=
    fun Z hZ => lt_of_le_of_lt (ftT_tsum_norm_le hρ0.le _ hτ hZ) hTs
  have hCP := ftCPM_nonneg S hsr.le hm0
  have hBs : Summable (fun ν : MixedFastIndex S =>
      ftCPM S Φ.stateRadius m * ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 5 / 12)
      (by norm_num)).mul_left (ftCPM S Φ.stateRadius m)).congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) hρ0.le]
    congr 2
    rw [hρ]; field_simp; ring
  set Hf : ComplexSpace (S.left.count + S.right.count + 1) → ℂ := fun Z =>
    ∑' ν, ftFpD Φ χ x d ν (ftToutSubD Φ χ x κ d Z) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν with hHf
  have hHeq : (fun Z => Hf Z - κ * Z (Fin.last _)) = ftHmidD Φ χ x κ d := by
    funext Z; simp only [hHf, ftHmidD]
  have hFj := ftT_joint_series_prod hρ0 (by positivity : (0 : ℝ) < 4 * Φ.stateRadius) (ftFpD Φ χ x d) hFd _ hFb hBs
  have hHf_an : AnalyticOnNhd ℂ Hf (Metric.ball 0 ρ) := by
    intro Z hZ
    have hZ' : ‖Z‖ < ρ := mem_ball_zero_iff.mp hZ
    have hmem : (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftToutSubD Φ χ x κ d Z) :
        ComplexSpace (S.left.count + S.right.count + 1)) ∈ ftT_prodRegion _ ρ (4 * Φ.stateRadius) := by
      refine ⟨?_, ?_⟩
      · rw [ftT_snoc_init]; exact lt_of_le_of_lt (ftT_norm_init_le Z) hZ'
      · simp only [Fin.snoc_last]; exact lt_trans (hTle Z hZ'.le) (by linarith)
    have hmap : AnalyticAt ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftToutSubD Φ χ x κ d Z) :
          ComplexSpace (S.left.count + S.right.count + 1))) Z := by
      have e : (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
          (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftToutSubD Φ χ x κ d Z) :
            ComplexSpace (S.left.count + S.right.count + 1))) =
          fun Z => ftT_snocCLM _ (ftT_initCLM _ Z) + ftToutSubD Φ χ x κ d Z • Pi.single (Fin.last _) (1 : ℂ) := by
        funext Z; rw [ftT_snoc_affine, ftT_initCLM_apply]
      rw [e]
      exact (((ftT_snocCLM _).comp (ftT_initCLM _)).analyticAt Z).add ((hTan Z hZ).smul analyticAt_const)
    have hc := AnalyticAt.comp (g := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        ∑' ν, ftFpD Φ χ x d ν (Z (Fin.last _)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν)
      (f := fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftToutSubD Φ χ x κ d Z) :
          ComplexSpace (S.left.count + S.right.count + 1))) (hFj _ hmem) hmap
    have e : Hf = fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
        (fun Z : ComplexSpace (S.left.count + S.right.count + 1) =>
          ∑' ν, ftFpD Φ χ x d ν (Z (Fin.last _)) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν)
        (Fin.snoc (fun i => Z (Fin.castAdd 1 i)) (ftToutSubD Φ χ x κ d Z) :
          ComplexSpace (S.left.count + S.right.count + 1)) := by
      funext Y; simp only [hHf, ftT_snoc_init, Fin.snoc_last]
    rw [e]; exact hc
  have hlast_an : AnalyticOnNhd ℂ (fun Z : ComplexSpace (S.left.count + S.right.count + 1) => κ * Z (Fin.last _))
      (Metric.ball 0 ρ) := fun Z _ =>
    analyticAt_const.mul ((ContinuousLinearMap.proj (Fin.last _) :
      ComplexSpace (S.left.count + S.right.count + 1) →L[ℂ] ℂ).analyticAt Z)
  have hD_an : AnalyticOnNhd ℂ (fun Z => Hf Z - κ * Z (Fin.last _)) (Metric.ball 0 ρ) :=
    fun Z hZ => (hHf_an Z hZ).sub (hlast_an Z hZ)
  rw [← hHeq]
  refine ⟨hD_an, ?_⟩
  rw [multiTaylorCoefficient_sub hρ0 hHf_an hlast_an, ftT_coeff_lastvar]
  -- the composition rule
  have hτ' : Summable (fun α : Fin (S.left.count + S.right.count + 1) → ℕ =>
      ‖(if α (Fin.last _) = 0 then fastMonomial d (fun i => α (Fin.castAdd 1 i)) * χ.graph (fun i => α (Fin.castAdd 1 i)) x
        else fastMonomial d (fun i => α (Fin.castAdd 1 i)) *
          (if α (Fin.last _) ≤ M then κ ^ (α (Fin.last _)) * mixedDetuningSubstitution S (χ.fiber (α (Fin.last _)))
            χ.beta x (fun i => α (Fin.castAdd 1 i)) else 0))‖ * ρ ^ additiveFastDegree α) := by
    refine hτ.congr fun α => ?_
    congr 2
    unfold ftTauSubD ftTauSub
    split_ifs <;> first | rfl | simp
  have hFC := ftT_mixedFiberComposition S hρ0 (by positivity : (0 : ℝ) < 4 * Φ.stateRadius) (ftFpD Φ χ x d) hFd _ hFb hBs
    (fun ν => fastMonomial d ν * χ.graph ν x)
    (fun k ν => fastMonomial d ν * (if k ≤ M then κ ^ k * mixedDetuningSubstitution S (χ.fiber k) χ.beta x ν else 0))
    hτ' (by simp [χ.graph_zero x]) mm μ
  have hToutEq : ∀ Z : ComplexSpace (S.left.count + S.right.count + 1), ftToutSubD Φ χ x κ d Z =
      ∑' α, (if α (Fin.last _) = 0 then fastMonomial d (fun i => α (Fin.castAdd 1 i)) *
          χ.graph (fun i => α (Fin.castAdd 1 i)) x
        else fastMonomial d (fun i => α (Fin.castAdd 1 i)) *
          (if α (Fin.last _) ≤ M then κ ^ (α (Fin.last _)) * mixedDetuningSubstitution S (χ.fiber (α (Fin.last _)))
            χ.beta x (fun i => α (Fin.castAdd 1 i)) else 0)) * fastMonomial Z α := by
    intro Z
    unfold ftToutSubD
    refine tsum_congr fun α => ?_
    congr 1
    unfold ftTauSubD ftTauSub
    split_ifs <;> first | rfl | simp
  have hHf_coef : multiTaylorCoefficient Hf (Fin.append μ (fun _ : Fin 1 => mm)) =
      mixedFiberComposition S (ftFpD Φ χ x d) (fun ν => fastMonomial d ν * χ.graph ν x)
        (fun k ν => fastMonomial d ν * (if k ≤ M then κ ^ k * mixedDetuningSubstitution S (χ.fiber k) χ.beta x ν
          else 0)) mm μ := by
    rw [← hFC]
    congr 1
    funext Z
    simp only [hHf, hToutEq]
  rw [hHf_coef]
  have hscale := mixedFiberComposition_layer_scale S (ftFp Φ χ x) (fun ν => χ.graph ν x)
    (fun k ν => if k ≤ M then κ ^ k * mixedDetuningSubstitution S (χ.fiber k) χ.beta x ν else 0) d mm μ
  have hFpD : ftFpD Φ χ x d = fun ν v => fastMonomial d ν * ftFp Φ χ x ν v := rfl
  rw [hFpD, hscale]
  have hloc : ∀ ν, ftFp Φ χ x ν =ᶠ[𝓝 0] (fun v => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant
      χ.beta x v ν) := by
    intro ν
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < 4 * Φ.stateRadius))]
      with v hv
    exact (ftPs_eq_Fp Φ hN hM hx hm0 hm1 hm (mem_ball_zero_iff.mp hv) ν).symm
  rw [mixedFiberComposition_congr_nhds S hloc]
  have ht : (fun k ν => if k ≤ M then κ ^ k * mixedDetuningSubstitution S (χ.fiber k) χ.beta x ν else 0) =
      fun k ν => κ ^ k * (if k ≤ M then mixedDetuningSubstitution S (χ.fiber k) χ.beta x ν else 0) := by
    funext k ν; split_ifs <;> simp
  rw [ht, mixedFiberComposition_fiber_scale, mixedFiberComposition_trunc S _ _ _ hmm,
    χ.joint_inverse mm μ x hmm hx hA hB]
  by_cases hc : μ = 0 ∧ mm = 1
  · rw [if_pos hc, if_pos hc, hc.2, hc.1]; simp [fastMonomial]
  · rw [if_neg hc, if_neg hc]; ring

include h in
private theorem ftHmidD_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (κ : ℂ)
    (hTs : ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) < 2 * Φ.stateRadius)
    {Z : ComplexSpace (S.left.count + S.right.count + 1)} (hZ : ‖Z‖ ≤ 9 * Φ.amplitude / 16) :
    ‖ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) Z‖ ≤ ftHboundM S Φ κ m := by
  set χ := Φ.chart Nc M hN hM with hχ
  set d := ftDs S s with hd
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  obtain ⟨-, hFb⟩ := ftFpD_data h Φ hN hM hx hη hm0 hm1 hm hs hsm
  have hτ := ftTauSubD_summable h Φ hN hM hx hm0 hm1 hm hs hsm κ
  have hT : ‖ftToutSubD Φ χ x κ d Z‖ < 2 * Φ.stateRadius :=
    lt_of_le_of_lt (ftT_tsum_norm_le (by positivity) _ hτ (by linarith)) hTs
  have hTb : ftToutSubD Φ χ x κ d Z ∈ Metric.ball (0 : ℂ) (4 * Φ.stateRadius) := mem_ball_zero_iff.mpr (by linarith)
  have hw : ‖(fun i => Z (Fin.castAdd 1 i) : ComplexSpace (S.left.count + S.right.count))‖ ≤ 9 * Φ.amplitude / 16 :=
    (ftT_norm_init_le Z).trans hZ
  have hCP := ftCPM_nonneg S hsr.le hm0
  have hterm : ∀ ν, ‖ftFpD Φ χ x d ν (ftToutSubD Φ χ x κ d Z) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν‖ ≤
      ftCPM S Φ.stateRadius m * (3 / 8 : ℝ) ^ additiveFastDegree ν := by
    intro ν
    rw [norm_mul]
    calc _ ≤ ftCPM S Φ.stateRadius m * ((3 * Φ.amplitude / 2)⁻¹) ^ additiveFastDegree ν *
          (9 * Φ.amplitude / 16) ^ additiveFastDegree ν :=
          mul_le_mul (hFb ν _ hTb) (ftT_norm_fastMonomial_le (by positivity) _ hw ν) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [ftT_geom_ratio (by positivity) (by positivity)]
          congr 2
          field_simp; ring
  have hsum : Summable (fun ν : MixedFastIndex S => ftCPM S Φ.stateRadius m * (3 / 8 : ℝ) ^ additiveFastDegree ν) :=
    (ftT_summable_geom_deg (by norm_num) (by norm_num)).mul_left _
  have hlast : ‖Z (Fin.last _)‖ ≤ 9 * Φ.amplitude / 16 := (norm_le_pi_norm Z _).trans hZ
  unfold ftHmidD ftHboundM
  calc _ ≤ ‖∑' ν, ftFpD Φ χ x d ν (ftToutSubD Φ χ x κ d Z) * fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν‖ +
        ‖κ * Z (Fin.last _)‖ := norm_sub_le _ _
    _ ≤ ftCPM S Φ.stateRadius m * ftCg38 S + ‖κ‖ * (9 * Φ.amplitude / 16) := by
        refine add_le_add ?_ ?_
        · calc _ ≤ ∑' ν, ‖ftFpD Φ χ x d ν (ftToutSubD Φ χ x κ d Z) *
                fastMonomial (fun i => Z (Fin.castAdd 1 i)) ν‖ :=
                norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)
            _ ≤ ∑' ν : MixedFastIndex S, ftCPM S Φ.stateRadius m * (3 / 8 : ℝ) ^ additiveFastDegree ν :=
                Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum) hsum
            _ = _ := by unfold ftCg38; exact tsum_mul_left
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hlast (norm_nonneg _)

include h in
/-- The layer-scaled joint inverse defect is bounded by its tail. -/
private theorem ftHmidD_tail_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (κ : ℂ)
    (hTs : ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) < 2 * Φ.stateRadius)
    {Z : ComplexSpace (S.left.count + S.right.count + 1)} (hZ : ‖Z‖ ≤ Φ.amplitude / 2) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∀ α ∈ ftMidTail S Nc M, ‖fastMonomial Z α‖ ≤ ε * (Φ.amplitude / 2) ^ additiveFastDegree α) :
    ‖ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) Z‖ ≤ ftHboundM S Φ κ m * ε * ftCg89 S := by
  classical
  have hamp := Φ.amplitude_positive
  have hAn : AnalyticOnNhd ℂ (ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s)) (Metric.ball 0 (5 * Φ.amplitude / 8)) :=
    (ftHmidD_coeff h Φ hN hM hx hη hm0 hm1 hm hs hsm κ hTs 0
      (by simp [mixedChartLeftCharge, mixedLeftCost]; exact_mod_cast hN)
      (by simp [mixedChartRightCharge, mixedRightCost]; exact_mod_cast hN) (Nat.zero_le M)).1
  have hcb : Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count + 1)) (9 * Φ.amplitude / 16) ⊆
      Metric.ball 0 (5 * Φ.amplitude / 8) := Metric.closedBall_subset_ball (by linarith)
  have hr : (0 : ℝ) < 9 * Φ.amplitude / 16 := by positivity
  have hb := fun X (hX : X ∈ Metric.closedBall (0 : ComplexSpace (S.left.count + S.right.count + 1))
      (9 * Φ.amplitude / 16)) => ftHmidD_bound h Φ hN hM hx hη hm0 hm1 hm hs hsm κ hTs (mem_closedBall_zero_iff.mp hX)
  have hsplit := ftT_taylor_split Metric.isOpen_ball hAn hr hcb hb (ftMidTail S Nc M) Z (by linarith)
  have hzero : (∑' α, (if α ∈ ftMidTail S Nc M then 0 else
      multiTaylorCoefficient (ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s)) α) * fastMonomial Z α) = 0 := by
    refine (tsum_congr fun α => ?_).trans tsum_zero
    split_ifs with hα
    · exact zero_mul _
    · simp only [ftMidTail, Set.mem_setOf_eq, not_not] at hα
      have hc := (ftHmidD_coeff h Φ hN hM hx hη hm0 hm1 hm hs hsm κ hTs (fun i => α (Fin.castAdd 1 i)) hα.1 hα.2.1
        hα.2.2).2
      rw [ftT_append_init_last] at hc
      rw [hc, zero_mul]
  rw [hsplit, hzero, zero_add]
  have hb2 := (ftT_tail_bound hAn hr hcb hb (by positivity : (0 : ℝ) ≤ Φ.amplitude / 2) (by linarith)
    (ftMidTail S Nc M) Z hε htail).2
  have hq : Φ.amplitude / 2 / (9 * Φ.amplitude / 16) = 8 / 9 := by field_simp; ring
  rw [hq] at hb2
  exact hb2

end MidpointD

/-! ### Library part PC: the midpoint with a margin -/

section MidpointDPath

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- On the path the right-shifted output coordinate with substituted fibers is the output coordinate at the scalar
detuning. -/
private theorem ftToutSubD_eq_path {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) (κ : ℂ)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ Φ.amplitude / 2)
    (hβ : ftBetaE (Φ.chart Nc M hN hM) x (fun i => ftDs S s i * w i) = x.2.1) (u : ℂ) :
    ftToutSubD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) (Fin.snoc w u) =
      ftTout (Φ.chart Nc M hN hM) x κ (Fin.snoc (fun i => ftDs S s i * w i) u) := by
  set χ := Φ.chart Nc M hN hM with hχ
  set d := ftDs S s with hd
  have hamp := Φ.amplitude_positive
  have hdw : ‖(fun i => d i * w i : ComplexSpace (S.left.count + S.right.count))‖ ≤ Φ.amplitude / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hdi : ‖d i‖ ≤ 1 := by
      have := ftDs_le_one h hs (Pi.single i 1)
      simpa [fastMonomial, Pi.single_apply, Finset.prod_ite_eq'] using this
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hdi).trans ((norm_le_pi_norm w i).trans hw)
  have hinit : (fun i => (Fin.snoc w u : ComplexSpace (S.left.count + S.right.count + 1)) (Fin.castAdd 1 i)) = w :=
    ftT_snoc_init w u
  have hinit' : (fun i => (Fin.snoc (fun i => d i * w i) u : ComplexSpace (S.left.count + S.right.count + 1))
      (Fin.castAdd 1 i)) = fun i => d i * w i := ftT_snoc_init _ u
  have hs1 := hasSum_fiberSeries (ftTdSubD Φ χ x κ d) M (Fin.snoc w u) (fun k hk => by
    rw [hinit]
    exact ftT_series_summable (by positivity) _ (ftTdSubD_summable h Φ hN hM hx hm0 hm1 hm hs hsm κ hk) (by linarith))
  have hs2 := hasSum_fiberSeries (ftTd Φ χ x κ) M (Fin.snoc (fun i => d i * w i) u) (fun k hk => by
    rw [hinit']; exact ftT_series_summable hamp.le _ (ftTd_summable Φ hN hM hx hfib κ hk) (by linarith))
  unfold ftToutSubD ftTout
  simp_rw [ftTauSubD_eq Φ χ x κ d, ftTau_eq Φ χ x κ]
  rw [hs1.tsum_eq, hs2.tsum_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hinit, hinit', Fin.snoc_last, Fin.snoc_last]
  congr 1
  by_cases hk0 : k = 0
  · simp only [ftTdSubD, ftTdSub, ftTd, hk0, if_true]
    refine tsum_congr fun μ => ?_
    rw [ftT_fastMonomial_mul]; ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ftTdSubD, ftTdSub, ftTd, hk0, if_false]
    have e1 : ∀ μ, fastMonomial d μ * (κ ^ k * mixedDetuningSubstitution S (χ.fiber k) χ.beta x μ) *
        fastMonomial w μ = κ ^ k * (fastMonomial d μ * mixedDetuningSubstitution S (χ.fiber k) χ.beta x μ *
          fastMonomial w μ) := fun μ => by ring
    have e2 : ∀ μ, κ ^ k * χ.fiber k μ x * fastMonomial (fun i => d i * w i) μ =
        κ ^ k * (χ.fiber k μ x * fastMonomial (fun i => d i * w i) μ) := fun μ => by ring
    simp_rw [e1, e2]
    rw [tsum_mul_left, tsum_mul_left]
    congr 1
    -- the scaled evaluation
    obtain ⟨hdiff, -, hper⟩ := ftFiberSub_dataM Φ hN hM hx hm0 hm1 hm hk1 hkM
    set ρ : ℝ := 3 * Φ.amplitude / 4 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hB : Summable (fun ν : MixedFastIndex S =>
        ftKfibM Φ M hM x.1 m * (Φ.amplitude⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
      refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by positivity : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).mul_left (ftKfibM Φ M hM x.1 m)).congr fun ν => ?_
      rw [ftT_geom_ratio hamp hρ0.le]
      congr 2
      rw [hρ]; field_simp
    have hφ := ftBeta_summable Φ χ hx hρ0.le (by linarith)
    have hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
        ‖∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ < m / 2 := by
      intro w hw
      have := ftBetaD_norm_le Φ h χ hx hs (w := w) (by linarith)
      linarith
    have hev := ftSubScaled_eval S hρ0 (by positivity : (0 : ℝ) < m / 2) (fun ν z => χ.fiber k ν (x.1, z, x.2.2))
      hdiff _ hper hB (fun κ => χ.beta κ x) hφ (χ.beta_support 0 x (Or.inr (Or.inr rfl))) d (ftDs_le_one h hs) hφR
      (w := w) (by linarith)
    have hz : (∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ) = x.2.1 := by
      rw [← hβ]
      unfold ftBetaE
      refine tsum_congr fun κ => ?_
      rw [ftT_fastMonomial_mul]; ring
    rw [show mixedDetuningSubstitution S (χ.fiber k) χ.beta x = mixedStateComposition S
      (fun ν z => χ.fiber k ν (x.1, z, x.2.2)) (fun κ => χ.beta κ x) from rfl, hev.tsum_eq, hz]
    refine tsum_congr fun ν => ?_
    rw [ftT_fastMonomial_mul]; ring

include h in
/-- On the path the right-shifted joint inverse defect is the input coordinate of the output coordinate minus the fiber
variable. -/
private theorem ftHmidD_eq_path {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) (κ : ℂ)
    (hTs : ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) < 2 * Φ.stateRadius)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ Φ.amplitude / 2)
    (hβ : ftBetaE (Φ.chart Nc M hN hM) x (fun i => ftDs S s i * w i) = x.2.1) {u : ℂ} (hu : ‖u‖ ≤ Φ.amplitude / 2) :
    ftHmidD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) (Fin.snoc w u) =
      ftPhi (Φ.chart Nc M hN hM) x (fun i => ftDs S s i * w i)
        (ftTout (Φ.chart Nc M hN hM) x κ (Fin.snoc (fun i => ftDs S s i * w i) u)) - κ * u ∧
    ‖ftTout (Φ.chart Nc M hN hM) x κ (Fin.snoc (fun i => ftDs S s i * w i) u)‖ < 2 * Φ.stateRadius := by
  set χ := Φ.chart Nc M hN hM with hχ
  set d := ftDs S s with hd
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  have hZ : ‖(Fin.snoc w u : ComplexSpace (S.left.count + S.right.count + 1))‖ ≤ 5 * Φ.amplitude / 8 :=
    ftT_norm_snoc_le (by positivity) (by linarith) (by linarith)
  have hT : ‖ftToutSubD Φ χ x κ d (Fin.snoc w u)‖ < 2 * Φ.stateRadius :=
    lt_of_le_of_lt (ftT_tsum_norm_le (by positivity) _ (ftTauSubD_summable h Φ hN hM hx hm0 hm1 hm hs hsm κ) hZ) hTs
  have heq := ftToutSubD_eq_path h Φ hN hM hx hm0 hm1 hm hs hsm hfib κ hw hβ u
  rw [heq] at hT
  refine ⟨?_, hT⟩
  set T := ftTout χ x κ (Fin.snoc (fun i => d i * w i) u) with hTdef
  have hTv : ‖T‖ < 4 * Φ.stateRadius := by linarith
  unfold ftHmidD
  rw [ftT_snoc_init, Fin.snoc_last, heq]
  congr 1
  -- the input constant part
  obtain ⟨hdiff, hbd⟩ := ftInputConstantSub_dataM Φ hN hM h hx hη hm0 hm1 hm
  set ρ : ℝ := 3 * Φ.amplitude / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hCf := ftCf_nonneg S
  have hB : Summable (fun ν : MixedFastIndex S =>
      2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by positivity : (0 : ℝ) ≤ 3 / 8)
      (by norm_num)).mul_left (2 / m * ftCf S)).congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) hρ0.le]
    congr 2
    rw [hρ]; field_simp; ring
  have hφ := ftBeta_summable Φ χ hx hρ0.le (by linarith)
  have hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ < m / 2 := by
    intro w hw
    have := ftBetaD_norm_le Φ h χ hx hs (w := w) (by linarith)
    linarith
  have hev := ftSubScaled_eval S hρ0 (by positivity : (0 : ℝ) < m / 2) (fun ν z => χ.inputConstant ν (x.1, z, x.2.2))
    hdiff _ hbd hB (fun κ => χ.beta κ x) hφ (χ.beta_support 0 x (Or.inr (Or.inr rfl))) d (ftDs_le_one h hs) hφR
    (w := w) (by linarith)
  have hz : (∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ) = x.2.1 := by
    rw [← hβ]
    unfold ftBetaE
    refine tsum_congr fun κ => ?_
    rw [ftT_fastMonomial_mul]; ring
  rw [hz] at hev
  -- the state part
  set a : MixedFastIndex S → ℂ := fun ν =>
    mixedInputCoordinate χ.inputLog χ.inputConstant x T ν - χ.inputConstant ν x with ha
  have habd : ∀ ν, ‖a ν‖ ≤ 4 * Φ.stateRadius * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν :=
    fun ν => ftState_bound Φ χ hx hTv ν
  have hasum : Summable (fun ν => ‖a ν‖ * (Φ.amplitude / 2) ^ additiveFastDegree ν) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => mul_le_mul_of_nonneg_right (habd ν)
      (by positivity)) ?_
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_left (4 * Φ.stateRadius * Real.exp (1 / 16))).congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) (by positivity)]
    congr 2
    field_simp; ring
  have hdw : ‖(fun i => d i * w i : ComplexSpace (S.left.count + S.right.count))‖ ≤ Φ.amplitude / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hdi : ‖d i‖ ≤ 1 := by
      have := ftDs_le_one h hs (Pi.single i 1)
      simpa [fastMonomial, Pi.single_apply, Finset.prod_ite_eq'] using this
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hdi).trans ((norm_le_pi_norm w i).trans hw)
  have hA1 : HasSum (fun ν => a ν * fastMonomial (fun i => d i * w i) ν)
      (∑' ν, a ν * fastMonomial (fun i => d i * w i) ν) :=
    (ftT_series_summable (by positivity) a hasum hdw).hasSum
  have hA2 : HasSum (fun ν => fastMonomial d ν * a ν * fastMonomial w ν)
      (∑' ν, a ν * fastMonomial (fun i => d i * w i) ν) := by
    refine hA1.congr_fun fun ν => ?_
    rw [ftT_fastMonomial_mul]; ring
  have htot := hev.add hA2
  have hlhs : (fun ν => ftFpD Φ χ x d ν T * fastMonomial w ν) = fun ν =>
      fastMonomial d ν * mixedStateComposition S (fun ν z => χ.inputConstant ν (x.1, z, x.2.2))
        (fun κ => χ.beta κ x) ν * fastMonomial w ν + fastMonomial d ν * a ν * fastMonomial w ν := by
    funext ν
    simp only [ftFpD, ftFp, ftKsub, ha]
    ring
  rw [hlhs, htot.tsum_eq]
  -- the right side
  have hfx : Summable (fun ν => χ.inputConstant ν x * fastMonomial (fun i => d i * w i) ν) := by
    refine ftT_series_summable (by positivity) _ ?_ hdw
    have hIm' : 0 < |x.1.im| := by linarith
    have hβm : ‖x.2.1‖ < m / 2 := by
      rw [← hz]; have := ftBetaD_norm_le Φ h χ hx hs (w := w) (by linarith); linarith
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => mul_le_mul_of_nonneg_right
      (ftInputConstant_bound h Φ hN hM hx hη hIm' (by linarith) ν) (by positivity)) ?_
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_left (2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16)))).congr fun ν => ?_
    rw [show 2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν) *
        (Φ.amplitude / 2) ^ additiveFastDegree ν = 2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16)) *
          ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν * (Φ.amplitude / 2) ^ additiveFastDegree ν by ring,
      ftT_geom_ratio (by positivity) (by positivity)]
    congr 2
    field_simp; ring
  have hrhs : ftPhi χ x (fun i => d i * w i) T =
      (∑' ν, χ.inputConstant ν x * fastMonomial (fun i => d i * w i) ν) +
        ∑' ν, a ν * fastMonomial (fun i => d i * w i) ν := by
    unfold ftPhi
    rw [← Summable.tsum_add hfx hA1.summable]
    refine tsum_congr fun ν => ?_
    simp only [ha]; ring
  rw [hrhs]
  congr 1
  refine tsum_congr fun ν => ?_
  rw [ftT_fastMonomial_mul]
  ring

include h in
/-- The midpoint with a margin (`08-mixed.tex:918–927,941–948`): an actual state near the output coordinate of a fiber
value is within the input-coordinate discrepancy and the tail of the joint inverse, evaluated in right-shifted layers. -/
private theorem ftMidD {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ)) {κ : ℂ}
    (hκ : κ ≠ 0) (hTs : ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) < 2 * Φ.stateRadius)
    {L θ : ℂ} {pt : MixedCoefficientPoint S} {Lr : ℝ} (hLr0 : 0 ≤ Lr) (hθ : Lr ≤ θ.re)
    (hLθ : Lr ≤ (L - (s : ℂ) - θ).re)
    (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hβ : ftBetaE (Φ.chart Nc M hN hM) x (ftW S L θ pt) = x.2.1)
    {u : ℂ} {qb : ℝ} (hu : 2 * ‖u / κ‖ / Φ.amplitude ≤ qb) (hqb : qb ≤ 1) {z : ℂ} (hz : ‖z‖ < 2 * Φ.stateRadius) :
    ‖z - ftTout (Φ.chart Nc M hN hM) x κ (Fin.snoc (ftW S L θ pt) (u / κ))‖ ≤
      8 / 7 * (‖ftPhi (Φ.chart Nc M hN hM) x (ftW S L θ pt) z - u‖ +
        ftHboundM S Φ κ m * (2 * Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * ftCg89 S) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  set wh := ftW S (L - (s : ℂ)) θ pt with hwh
  have hshift : ftW S L θ pt = fun i => ftDs S s i * wh i := ftW_shift S L θ pt s
  have hθ0 : 0 ≤ θ.re := hLr0.trans hθ
  have hLθ0 : 0 ≤ (L - (s : ℂ) - θ).re := hLr0.trans hLθ
  have hLθ0' : 0 ≤ (L - θ).re := by
    have e : (L - θ).re = (L - (s : ℂ) - θ).re + s := by simp [Complex.sub_re]; ring
    rw [e]; linarith
  have hw : ‖ftW S L θ pt‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h L θ pt hθ0 hLθ0').trans hpt
  have hwh_le : ‖wh‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h (L - (s : ℂ)) θ pt hθ0 hLθ0).trans hpt
  have hu0 : 0 ≤ qb := le_trans (by positivity) hu
  have hu1 : ‖u / κ‖ ≤ Φ.amplitude / 2 := by
    rw [div_le_iff₀ hamp] at hu; nlinarith
  have hβ' : ftBetaE χ x (fun i => ftDs S s i * wh i) = x.2.1 := by rw [← hshift]; exact hβ
  obtain ⟨hHe, hT⟩ := ftHmidD_eq_path h Φ hN hM hx hη hm0 hm1 hm hs hsm hfib κ hTs hwh_le hβ' hu1
  rw [← hshift] at hHe hT
  -- the summability of the input constants
  have hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * Φ.amplitude ^ additiveFastDegree μ) := by
    have hIm' : 0 < |x.1.im| := by linarith
    have hβm : 2 * ‖x.2.1‖ ≤ |x.1.im| := by
      have h1 : ‖x.2.1‖ ≤ Real.exp (-((fastOmega S : ℝ) * s)) / 4 := by
        rw [← hβ', ftBetaE]
        have e : (∑' κ, χ.beta κ x * fastMonomial (fun i => ftDs S s i * wh i) κ) =
            ∑' κ, (fastMonomial (ftDs S s) κ * χ.beta κ x) * fastMonomial wh κ := by
          refine tsum_congr fun κ => ?_; rw [ftT_fastMonomial_mul]; ring
        rw [e]
        exact ftBetaD_norm_le Φ h χ hx hs (by linarith)
      linarith
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun μ => mul_le_mul_of_nonneg_right
      (ftInputConstant_bound h Φ hN hM hx hη hIm' hβm μ) (by positivity)) ?_
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16)))).congr fun μ => ?_
    rw [show 2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) *
        Φ.amplitude ^ additiveFastDegree μ = 2 / |x.1.im| * (S.field.bound * Real.exp (1 / 16)) *
          ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ * Φ.amplitude ^ additiveFastDegree μ by ring,
      ftT_geom_half _ hamp]
  have hinj := ftPhi_inj χ hamp hsr hx hf (lt_of_le_of_lt hw (by linarith)) (v1 := z)
    (v2 := ftTout χ x κ (Fin.snoc (ftW S L θ pt) (u / κ))) (by linarith) (by linarith)
  have hcan : κ * (u / κ) = u := mul_div_cancel₀ u hκ
  rw [hcan] at hHe
  have htail := ftZmid_tail h Φ (Nc := Nc) (M := M) hLr0 hθ hLθ hpt hu hqb
  have hHb := ftHmidD_tail_bound h Φ hN hM hx hη hm0 hm1 hm hs hsm κ hTs (ftT_norm_snoc_le (by positivity) hwh_le hu1)
    (add_nonneg (by positivity) (pow_nonneg hu0 _)) htail
  rw [hHe] at hHb
  refine hinj.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc ‖ftPhi χ x (ftW S L θ pt) z - ftPhi χ x (ftW S L θ pt) (ftTout χ x κ (Fin.snoc (ftW S L θ pt) (u / κ)))‖
      ≤ ‖ftPhi χ x (ftW S L θ pt) z - u‖ +
        ‖ftPhi χ x (ftW S L θ pt) (ftTout χ x κ (Fin.snoc (ftW S L θ pt) (u / κ))) - u‖ := by
        have e : ftPhi χ x (ftW S L θ pt) z - ftPhi χ x (ftW S L θ pt)
            (ftTout χ x κ (Fin.snoc (ftW S L θ pt) (u / κ))) = (ftPhi χ x (ftW S L θ pt) z - u) -
              (ftPhi χ x (ftW S L θ pt) (ftTout χ x κ (Fin.snoc (ftW S L θ pt) (u / κ))) - u) := by ring
        rw [e]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl hHb

end MidpointDPath

/-! ### Library part PD: the input constant near resonances, and the first half with a margin -/

/-- A near-resonant index of the input constant has left charge above its right charge by half the clock ratio. -/
private theorem ftRes_charge {c β : ℂ} {D₀ : ℝ} (hc : 4 * D₀ + 4 ≤ ‖c‖) (hcre : -‖c‖ / 2 < c.re) (hβ : ‖β‖ ≤ 1 / 2)
    (μ : MixedFastIndex S) (hres : ‖(mixedChartImbalance S μ : ℂ) + c - β‖ < D₀) :
    ‖c‖ / 2 ≤ (mixedChartLeftCharge S μ : ℝ) - (mixedChartRightCharge S μ : ℝ) := by
  set d : ℂ := (mixedChartImbalance S μ : ℂ) + c - β with hd
  have hdre : |d.re| < D₀ := (Complex.abs_re_le_norm d).trans_lt hres
  have hdim : |d.im| < D₀ := (Complex.abs_im_le_norm d).trans_lt hres
  have hre : d.re = (mixedChartImbalance S μ : ℝ) + c.re - β.re := by simp [hd]
  have him : d.im = c.im - β.im := by simp [hd]
  have hβre : |β.re| ≤ 1 / 2 := (Complex.abs_re_le_norm β).trans hβ
  have hβim : |β.im| ≤ 1 / 2 := (Complex.abs_im_le_norm β).trans hβ
  have hcim : |c.im| < D₀ + 1 / 2 := by
    have e : c.im = d.im + β.im := by rw [him]; ring
    rw [e]
    calc |d.im + β.im| ≤ |d.im| + |β.im| := abs_add_le _ _
      _ < D₀ + 1 / 2 := by linarith
  have hnorm : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
  have hcre' : ‖c‖ - D₀ - 1 / 2 < c.re := by
    rcases abs_cases c.re with ⟨h1, _⟩ | ⟨h1, h2⟩
    · linarith
    · exfalso; linarith
  have himb : (mixedChartImbalance S μ : ℝ) < 2 * D₀ + 1 - ‖c‖ := by
    have := (abs_lt.mp hdre).2
    rw [hre] at this
    linarith [(abs_le.mp hβre).2]
  have hcast : (mixedChartImbalance S μ : ℝ) =
      (mixedChartRightCharge S μ : ℝ) - (mixedChartLeftCharge S μ : ℝ) := by
    unfold mixedChartImbalance; push_cast; ring
  linarith

/-- Path monomials at two times differ by the exponential of the imbalance. -/
private theorem ftW_monomial_shift' (S : MixedSpec) (L θ₀ θ : ℂ) (pt : MixedCoefficientPoint S) (μ : MixedFastIndex S) :
    fastMonomial (ftW S L θ pt) μ =
      fastMonomial (ftW S L θ₀ pt) μ * Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - θ₀)) := by
  rw [ftW_monomial, ftW_monomial, mul_assoc, ← Complex.exp_add]
  congr 2
  unfold mixedChartImbalance
  push_cast
  ring

/-- The propagated input constant minus the input constant later on the path, termwise. -/
private theorem ftF_shift_hasSum {N M : ℕ} {amp sr pr : ℝ} (χ : MixedFastChart S N M amp sr pr) (x : MixedChartParameter S)
    (L θ₀ θ : ℂ) (pt : MixedCoefficientPoint S) (a : ℂ)
    (hs0 : Summable (fun μ => χ.inputConstant μ x * fastMonomial (ftW S L θ₀ pt) μ))
    (hs1 : Summable (fun μ => χ.inputConstant μ x * fastMonomial (ftW S L θ pt) μ)) :
    HasSum (fun μ => χ.inputConstant μ x * fastMonomial (ftW S L θ₀ pt) μ *
        (Complex.exp a - Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - θ₀))))
      (Complex.exp a * ftF χ x (ftW S L θ₀ pt) - ftF χ x (ftW S L θ pt)) := by
  have h1 := (hs0.hasSum.mul_left (Complex.exp a)).sub hs1.hasSum
  refine h1.congr_fun fun μ => ?_
  rw [ftW_monomial_shift' S L θ₀ θ pt μ]
  ring

section Resonance

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- The coefficients of the field at zero state composed with the input unit. -/
private theorem ftConstCoeff_bound {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) (μ : MixedFastIndex S) :
    ‖multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
        Complex.exp (∑' κ, (Φ.chart Nc M hN hM).inputLog κ (x, 0) * fastMonomial w κ)) μ‖ ≤
      ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hai := Φ.amplitude_inside
  have hsr := S.stateRadius_positive
  have hB := S.field.bound_positive
  have h0 : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by simpa using Φ.state_positive
  have hgan : AnalyticOnNhd ℂ (fun w => ftG S x.2.2 w 0) (Metric.ball 0 (4 * Φ.amplitude)) :=
    (ftG_analytic_w S h hη (by simpa using hsr)).mono (Metric.ball_subset_ball (by linarith))
  have hpan := ftPsi_analytic χ hamp hx h0
  unfold ftCf
  refine ftT_coeff_norm_le (hgan.mul hpan) (by positivity) ?_ ?_ μ
  · intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    rw [Metric.mem_ball, dist_zero_right]; linarith
  · intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    rw [norm_mul]
    have hg := ftG_norm_le h hη (w := X) (v := 0) (by linarith) (by simpa using hsr)
    have hp := ftPsi_norm_le χ hamp hx h0 (w := X) (by linarith)
    unfold ftPsi ftH at hp
    exact mul_le_mul hg hp (norm_nonneg _) hB.le

include h in
/-- The input constant with a margin. -/
private theorem ftInputConstant_boundM {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ |x.1.im|)
    (hβm : ‖x.2.1‖ ≤ m / 4) (μ : MixedFastIndex S) :
    ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤ 2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
  have hIm' : 0 < |x.1.im| := by linarith
  have h2 := ftInputConstant_bound h Φ hN hM hx hη hIm' (by linarith) μ
  have h3 : 2 / |x.1.im| ≤ 2 / m := div_le_div_of_nonneg_left (by norm_num) hm0 hm
  have hg : 0 ≤ S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
    have := S.field.bound_positive; have := Φ.amplitude_positive; positivity
  calc _ ≤ _ := h2
    _ ≤ 2 / m * (S.field.bound * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) :=
        mul_le_mul_of_nonneg_right h3 hg
    _ = _ := by unfold ftCf; ring

include h in
private theorem ftInputConstant_summableM {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ |x.1.im|)
    (hβm : ‖x.2.1‖ ≤ m / 4) {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ Φ.amplitude / 2) :
    Summable (fun μ => (Φ.chart Nc M hN hM).inputConstant μ x * fastMonomial w μ) := by
  have hamp := Φ.amplitude_positive
  refine ftT_series_summable (by positivity) _ ?_ hw
  exact ftT_summable_of_geom (by positivity) (by positivity) (by linarith)
    (ftInputConstant_boundM h Φ hN hM hx hη hm0 hm hβm)

/-- The per-index constant `(2 amp)^{-deg} (amp/2)^{deg} = (1/4)^{deg}`. -/
private theorem ftT_quarter {m : ℕ} (amp : ℝ) (hamp : 0 < amp) (C : ℝ) (α : Fin m → ℕ) :
    C * ((2 * amp)⁻¹) ^ additiveFastDegree α * (amp / 2) ^ additiveFastDegree α = C * (1 / 4) ^ additiveFastDegree α := by
  rw [ftT_geom_ratio (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

include h in
/-- From the start of the path, the propagated input constant stays near the input constant: non-resonant indices
have small input constants, and resonant ones are pure left-dominated and are integrated along a direction of bounded
slope (`‖θ‖ ≤ K_d Re θ`). -/
private theorem ftRes_start {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {m D₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hm : m ≤ |x.1.im|) (hβm : ‖x.2.1‖ ≤ m / 4) (hD₀ : 0 < D₀) (hc : 4 * D₀ + 4 ≤ ‖x.1‖)
    {L θ : ℂ} {pt : MixedCoefficientPoint S} (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hθ : 0 ≤ θ.re)
    (hLθ : 0 ≤ (L - θ).re) (hcθ : 0 ≤ (x.1 * θ).re) {Kd : ℝ} (hKd0 : 0 ≤ Kd) (hKd : ‖θ‖ ≤ Kd * θ.re) :
    ‖Complex.exp ((-x.1 + x.2.1) * θ) * ftF (Φ.chart Nc M hN hM) x (ftW S L 0 pt) -
        ftF (Φ.chart Nc M hN hM) x (ftW S L θ pt)‖ ≤
      Real.exp (‖x.2.1‖ * ‖θ‖) * (2 * ftCf S / D₀ + 2 * Kd * ftCf S / ‖x.1‖) * ftKgeo S := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hCf := ftCf_nonneg S
  have hL0 : 0 ≤ (L - 0).re := by simp only [sub_zero]; have := Complex.sub_re L θ; linarith
  have hw0 : ‖ftW S L 0 pt‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h L 0 pt (by simp) hL0).trans hpt
  have hwt : ‖ftW S L θ pt‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h L θ pt hθ hLθ).trans hpt
  have hs0 := ftInputConstant_summableM h Φ hN hM hx hη hm0 hm hβm hw0
  have hs1 := ftInputConstant_summableM h Φ hN hM hx hη hm0 hm hβm hwt
  have hsum := ftF_shift_hasSum χ x L 0 θ pt ((-x.1 + x.2.1) * θ) hs0 hs1
  set b : ℝ := ‖x.2.1‖ * ‖θ‖ with hb
  have hb0 : 0 ≤ b := by positivity
  have hea : ‖Complex.exp ((-x.1 + x.2.1) * θ)‖ ≤ Real.exp b := ftT_norm_exp_lin_le x.1 x.2.1 θ hcθ
  have hcpos : 0 < ‖x.1‖ := by linarith
  set G : MixedFastIndex S → ℝ := fun μ =>
    Real.exp b * (2 * ftCf S / D₀ + 2 * Kd * ftCf S / ‖x.1‖) * (1 / 4 : ℝ) ^ additiveFastDegree μ with hG
  have hGs : Summable G := (ftT_summable_geom_deg (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ μ, ‖χ.inputConstant μ x * fastMonomial (ftW S L 0 pt) μ *
      (Complex.exp ((-x.1 + x.2.1) * θ) - Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - 0)))‖ ≤ G μ := by
    intro μ
    have hm0' := ftT_norm_fastMonomial_le (by positivity) _ hw0 μ
    have hmt' := ftT_norm_fastMonomial_le (by positivity) _ hwt μ
    have hGnn : 0 ≤ G μ := by simp only [hG]; positivity
    by_cases hB : mixedChartRightCharge S μ < Nc
    · have hid := ftT_constant_identity h Φ hN hM hx hη μ hB
      have hT := ftConstCoeff_bound h Φ hN hM hx hη μ
      set T := multiTaylorCoefficient (fun w => ftG S x.2.2 w 0 *
        Complex.exp (∑' κ, χ.inputLog κ (x, 0) * fastMonomial w κ)) μ with hTdef
      set d : ℂ := (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 with hd
      have hdf : ‖d‖ * ‖χ.inputConstant μ x‖ ≤ ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
        rw [← norm_mul, hid, norm_neg]; exact hT
      by_cases hres : ‖d‖ < D₀
      · -- resonant
        have hAB := ftRes_charge (S := S) hc hx.2.1 (by linarith) μ hres
        rcases eq_or_lt_of_le hθ with hθ0 | hθpos
        · have hθz : θ = 0 := by
            have : ‖θ‖ ≤ 0 := by rw [← hθ0] at hKd; simpa using hKd
            exact norm_le_zero_iff.mp this
          simp [hθz, hGnn]
        · set y : ℝ := ((mixedChartLeftCharge S μ : ℝ) - (mixedChartRightCharge S μ : ℝ)) * θ.re with hy
          have hy0 : 0 < y := mul_pos (by linarith) hθpos
          have hX : ((-x.1 + x.2.1) * θ).re ≤ b := by
            have e : ((-x.1 + x.2.1) * θ).re = -(x.1 * θ).re + (x.2.1 * θ).re := by
              rw [show (-x.1 + x.2.1) * θ = -(x.1 * θ) + x.2.1 * θ by ring, Complex.add_re, Complex.neg_re]
            rw [e]
            have h1 : (x.2.1 * θ).re ≤ ‖x.2.1‖ * ‖θ‖ := (Complex.re_le_norm _).trans (norm_mul _ _).le
            linarith
          have hY : ((mixedChartImbalance S μ : ℂ) * (θ - 0)).re ≤ b - y := by
            have e : ((mixedChartImbalance S μ : ℂ) * (θ - 0)).re = (mixedChartImbalance S μ : ℝ) * θ.re := by
              simp [Complex.mul_re]
            have hcast : (mixedChartImbalance S μ : ℝ) =
                (mixedChartRightCharge S μ : ℝ) - (mixedChartLeftCharge S μ : ℝ) := by
              unfold mixedChartImbalance; push_cast; ring
            rw [e, hcast, hy]; nlinarith
          have hED := norm_exp_sub_exp_le_div hy0 hX hY
          have hXY : (-x.1 + x.2.1) * θ - (mixedChartImbalance S μ : ℂ) * (θ - 0) = -(d * θ) := by
            rw [hd]; ring
          rw [hXY, norm_neg, norm_mul] at hED
          rw [norm_mul, norm_mul]
          have hKy : ‖θ‖ / y ≤ 2 * Kd / ‖x.1‖ := by
            rw [div_le_div_iff₀ hy0 hcpos]
            calc ‖θ‖ * ‖x.1‖ ≤ Kd * θ.re * ‖x.1‖ := mul_le_mul_of_nonneg_right hKd (norm_nonneg _)
              _ ≤ Kd * θ.re * (2 * ((mixedChartLeftCharge S μ : ℝ) - (mixedChartRightCharge S μ : ℝ))) := by
                  apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = 2 * Kd * y := by rw [hy]; ring
          calc ‖χ.inputConstant μ x‖ * ‖fastMonomial (ftW S L 0 pt) μ‖ *
                ‖Complex.exp ((-x.1 + x.2.1) * θ) - Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - 0))‖
              ≤ ‖χ.inputConstant μ x‖ * (Φ.amplitude / 2) ^ additiveFastDegree μ *
                  (‖d‖ * ‖θ‖ * Real.exp b / y) := by gcongr
            _ = (‖d‖ * ‖χ.inputConstant μ x‖) * (Φ.amplitude / 2) ^ additiveFastDegree μ *
                  (Real.exp b * (‖θ‖ / y)) := by ring
            _ ≤ (ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) * (Φ.amplitude / 2) ^ additiveFastDegree μ *
                  (Real.exp b * (2 * Kd / ‖x.1‖)) := by gcongr
            _ = Real.exp b * (2 * Kd * ftCf S / ‖x.1‖) * (1 / 4 : ℝ) ^ additiveFastDegree μ := by
                rw [ftT_quarter _ hamp]; ring
            _ ≤ G μ := by
                simp only [hG]
                gcongr
                have : 0 ≤ 2 * ftCf S / D₀ := by positivity
                linarith
      · -- non-resonant
        push_neg at hres
        have hf : ‖χ.inputConstant μ x‖ ≤ ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hD₀]
          calc ‖χ.inputConstant μ x‖ * D₀ ≤ ‖χ.inputConstant μ x‖ * ‖d‖ :=
                mul_le_mul_of_nonneg_left hres (norm_nonneg _)
            _ ≤ _ := by rw [mul_comm]; exact hdf
        have e : χ.inputConstant μ x * fastMonomial (ftW S L 0 pt) μ *
            (Complex.exp ((-x.1 + x.2.1) * θ) - Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - 0))) =
            χ.inputConstant μ x * (Complex.exp ((-x.1 + x.2.1) * θ) * fastMonomial (ftW S L 0 pt) μ -
              fastMonomial (ftW S L θ pt) μ) := by
          rw [ftW_monomial_shift' S L 0 θ pt μ]; ring
        rw [e, norm_mul]
        have h1 : ‖Complex.exp ((-x.1 + x.2.1) * θ) * fastMonomial (ftW S L 0 pt) μ -
            fastMonomial (ftW S L θ pt) μ‖ ≤ 2 * Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ := by
          calc _ ≤ ‖Complex.exp ((-x.1 + x.2.1) * θ) * fastMonomial (ftW S L 0 pt) μ‖ +
                ‖fastMonomial (ftW S L θ pt) μ‖ := norm_sub_le _ _
            _ ≤ Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ + (Φ.amplitude / 2) ^ additiveFastDegree μ := by
                rw [norm_mul]; gcongr
            _ ≤ _ := by
                have : 1 ≤ Real.exp b := Real.one_le_exp hb0
                nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ Φ.amplitude / 2) (additiveFastDegree μ)]
        calc ‖χ.inputConstant μ x‖ * ‖Complex.exp ((-x.1 + x.2.1) * θ) * fastMonomial (ftW S L 0 pt) μ -
              fastMonomial (ftW S L θ pt) μ‖
            ≤ ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ *
                (2 * Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ) := by gcongr
          _ = Real.exp b * (2 * ftCf S / D₀) * (1 / 4 : ℝ) ^ additiveFastDegree μ := by
              rw [show ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ *
                (2 * Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ) = 2 * Real.exp b *
                  (ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ additiveFastDegree μ)
                  by ring, ftT_quarter _ hamp]
              ring
          _ ≤ G μ := by
              simp only [hG]
              gcongr
              have : 0 ≤ 2 * Kd * ftCf S / ‖x.1‖ := by positivity
              linarith
    · rw [χ.constant_support μ x hB, zero_mul, zero_mul, norm_zero]; exact hGnn
  have hle : ‖Complex.exp ((-x.1 + x.2.1) * θ) * ftF χ x (ftW S L 0 pt) - ftF χ x (ftW S L θ pt)‖ ≤ ∑' μ, G μ := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hGs)).trans
      (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hGs) hGs)
  refine hle.trans (le_of_eq ?_)
  simp only [hG]
  rw [tsum_mul_left]
  rfl

include h in
/-- Later on the path, from a time with positive real part: resonant indices have decayed with their left charge. -/
private theorem ftRes_later {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {m D₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hm : m ≤ |x.1.im|) (hβm : ‖x.2.1‖ ≤ m / 4) (hD₀ : 0 < D₀) (hc : 4 * D₀ + 4 ≤ ‖x.1‖)
    {L θ₀ θ : ℂ} {pt : MixedCoefficientPoint S} (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hθ₀ : 0 ≤ θ₀.re)
    (hΔ : 0 ≤ (θ - θ₀).re) (hLθ : 0 ≤ (L - θ).re) (hcΔ : 0 ≤ (x.1 * (θ - θ₀)).re) :
    ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * ftF (Φ.chart Nc M hN hM) x (ftW S L θ₀ pt) -
        ftF (Φ.chart Nc M hN hM) x (ftW S L θ pt)‖ ≤
      2 * Real.exp (‖x.2.1‖ * ‖θ - θ₀‖) *
        (ftCf S / D₀ + 2 / m * ftCf S * Real.exp (-(‖x.1‖ / 2 * θ₀.re))) * ftKgeo S := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hCf := ftCf_nonneg S
  have hθ : 0 ≤ θ.re := by have := Complex.sub_re θ θ₀; linarith
  have hLθ₀ : 0 ≤ (L - θ₀).re := by
    have e : (L - θ₀).re = (L - θ).re + (θ - θ₀).re := by simp [Complex.sub_re]
    linarith
  have hw0 : ‖ftW S L θ₀ pt‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h L θ₀ pt hθ₀ hLθ₀).trans hpt
  have hwt : ‖ftW S L θ pt‖ ≤ Φ.amplitude / 2 := (ftW_norm_le h L θ pt hθ hLθ).trans hpt
  have hs0 := ftInputConstant_summableM h Φ hN hM hx hη hm0 hm hβm hw0
  have hs1 := ftInputConstant_summableM h Φ hN hM hx hη hm0 hm hβm hwt
  have hsum := ftF_shift_hasSum χ x L θ₀ θ pt ((-x.1 + x.2.1) * (θ - θ₀)) hs0 hs1
  set b : ℝ := ‖x.2.1‖ * ‖θ - θ₀‖ with hb
  have hb0 : 0 ≤ b := by positivity
  have hea : ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀))‖ ≤ Real.exp b := ftT_norm_exp_lin_le x.1 x.2.1 _ hcΔ
  set ε : ℝ := Real.exp (-(‖x.1‖ / 2 * θ₀.re)) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  set G : MixedFastIndex S → ℝ := fun μ =>
    2 * Real.exp b * (ftCf S / D₀ + 2 / m * ftCf S * ε) * (1 / 4 : ℝ) ^ additiveFastDegree μ with hG
  have hGs : Summable G := (ftT_summable_geom_deg (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ μ, ‖χ.inputConstant μ x * fastMonomial (ftW S L θ₀ pt) μ *
      (Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) - Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - θ₀)))‖ ≤ G μ := by
    intro μ
    have hGnn : 0 ≤ G μ := by simp only [hG]; positivity
    have e : χ.inputConstant μ x * fastMonomial (ftW S L θ₀ pt) μ *
        (Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) - Complex.exp ((mixedChartImbalance S μ : ℂ) * (θ - θ₀))) =
        χ.inputConstant μ x * (Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ -
          fastMonomial (ftW S L θ pt) μ) := by
      rw [ftW_monomial_shift' S L θ₀ θ pt μ]; ring
    rw [e, norm_mul]
    by_cases hB : mixedChartRightCharge S μ < Nc
    · have hid := ftT_constant_identity h Φ hN hM hx hη μ hB
      have hT := ftConstCoeff_bound h Φ hN hM hx hη μ
      set d : ℂ := (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 with hd
      have hdf : ‖d‖ * ‖χ.inputConstant μ x‖ ≤ ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
        rw [← norm_mul, hid, norm_neg]; exact hT
      by_cases hres : ‖d‖ < D₀
      · -- resonant: decayed
        have hAB := ftRes_charge (S := S) hc hx.2.1 (by linarith) μ hres
        have hA0 : (0 : ℝ) ≤ (mixedChartRightCharge S μ : ℝ) := by exact_mod_cast (ftCharge_nonneg h μ).2
        have hdm : m / 2 ≤ ‖d‖ := by
          have h1 : |d.im| ≤ ‖d‖ := Complex.abs_im_le_norm d
          have him : d.im = x.1.im - x.2.1.im := by rw [hd]; simp
          have h2 : |x.2.1.im| ≤ ‖x.2.1‖ := Complex.abs_im_le_norm _
          have h3 : |x.1.im| - |x.2.1.im| ≤ |x.1.im - x.2.1.im| := abs_sub_abs_le_abs_sub _ _
          rw [him] at h1
          linarith
        have hf : ‖χ.inputConstant μ x‖ ≤ 2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
          have hdpos : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hdm
          calc ‖χ.inputConstant μ x‖ = (‖d‖ * ‖χ.inputConstant μ x‖) / ‖d‖ := by field_simp
            _ ≤ (ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ) / (m / 2) :=
                div_le_div₀ (by positivity) hdf (by positivity) hdm
            _ = _ := by field_simp
        have hw0' : ‖fastMonomial (ftW S L θ₀ pt) μ‖ ≤ ε * (Φ.amplitude / 2) ^ additiveFastDegree μ := by
          refine (ftW_monomial_le_left h L θ₀ pt hθ₀ hLθ₀ μ (Nc := ‖x.1‖ / 2) (by linarith)).trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpt _) hε0
        have hwt' : ‖fastMonomial (ftW S L θ pt) μ‖ ≤ ‖fastMonomial (ftW S L θ₀ pt) μ‖ := by
          rw [ftW_monomial_shift' S L θ₀ θ pt μ, norm_mul, Complex.norm_exp]
          refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
          have e2 : ((mixedChartImbalance S μ : ℂ) * (θ - θ₀)).re = (mixedChartImbalance S μ : ℝ) * (θ - θ₀).re := by
            simp [Complex.mul_re]
          have hcast : (mixedChartImbalance S μ : ℝ) =
              (mixedChartRightCharge S μ : ℝ) - (mixedChartLeftCharge S μ : ℝ) := by
            unfold mixedChartImbalance; push_cast; ring
          rw [e2, hcast]
          have : (mixedChartRightCharge S μ : ℝ) - (mixedChartLeftCharge S μ : ℝ) ≤ 0 := by
            have : 0 ≤ ‖x.1‖ / 2 := by positivity
            linarith
          nlinarith
        have h1 : ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ -
            fastMonomial (ftW S L θ pt) μ‖ ≤ 2 * Real.exp b * (ε * (Φ.amplitude / 2) ^ additiveFastDegree μ) := by
          calc _ ≤ ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ‖ +
                ‖fastMonomial (ftW S L θ pt) μ‖ := norm_sub_le _ _
            _ ≤ Real.exp b * (ε * (Φ.amplitude / 2) ^ additiveFastDegree μ) +
                ε * (Φ.amplitude / 2) ^ additiveFastDegree μ := by
                rw [norm_mul]; gcongr; exact hwt'.trans hw0'
            _ ≤ _ := by
                have : 1 ≤ Real.exp b := Real.one_le_exp hb0
                nlinarith [mul_nonneg hε0 (pow_nonneg (by positivity : (0 : ℝ) ≤ Φ.amplitude / 2)
                  (additiveFastDegree μ))]
        calc ‖χ.inputConstant μ x‖ * ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ -
              fastMonomial (ftW S L θ pt) μ‖
            ≤ 2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ *
                (2 * Real.exp b * (ε * (Φ.amplitude / 2) ^ additiveFastDegree μ)) := by gcongr
          _ = 2 * Real.exp b * (2 / m * ftCf S * ε) * (1 / 4 : ℝ) ^ additiveFastDegree μ := by
              rw [show 2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ *
                (2 * Real.exp b * (ε * (Φ.amplitude / 2) ^ additiveFastDegree μ)) = 2 * Real.exp b * ε *
                  (2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ additiveFastDegree μ)
                  by ring, ftT_quarter _ hamp]
              ring
          _ ≤ G μ := by
              simp only [hG]
              gcongr
              have : 0 ≤ ftCf S / D₀ := by positivity
              linarith
      · -- non-resonant
        push_neg at hres
        have hf : ‖χ.inputConstant μ x‖ ≤ ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hD₀]
          calc ‖χ.inputConstant μ x‖ * D₀ ≤ ‖χ.inputConstant μ x‖ * ‖d‖ :=
                mul_le_mul_of_nonneg_left hres (norm_nonneg _)
            _ ≤ _ := by rw [mul_comm]; exact hdf
        have hm0' := ftT_norm_fastMonomial_le (by positivity) _ hw0 μ
        have hmt' := ftT_norm_fastMonomial_le (by positivity) _ hwt μ
        have h1 : ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ -
            fastMonomial (ftW S L θ pt) μ‖ ≤ 2 * Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ := by
          calc _ ≤ ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ‖ +
                ‖fastMonomial (ftW S L θ pt) μ‖ := norm_sub_le _ _
            _ ≤ Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ + (Φ.amplitude / 2) ^ additiveFastDegree μ := by
                rw [norm_mul]; gcongr
            _ ≤ _ := by
                have : 1 ≤ Real.exp b := Real.one_le_exp hb0
                nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ Φ.amplitude / 2) (additiveFastDegree μ)]
        calc ‖χ.inputConstant μ x‖ * ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * fastMonomial (ftW S L θ₀ pt) μ -
              fastMonomial (ftW S L θ pt) μ‖
            ≤ ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ *
                (2 * Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ) := by gcongr
          _ = 2 * Real.exp b * (ftCf S / D₀) * (1 / 4 : ℝ) ^ additiveFastDegree μ := by
              rw [show ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ *
                (2 * Real.exp b * (Φ.amplitude / 2) ^ additiveFastDegree μ) = 2 * Real.exp b *
                  (ftCf S / D₀ * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ * (Φ.amplitude / 2) ^ additiveFastDegree μ)
                  by ring, ftT_quarter _ hamp]
              ring
          _ ≤ G μ := by
              simp only [hG]
              gcongr
              have : 0 ≤ 2 / m * ftCf S * ε := by positivity
              linarith
    · rw [χ.constant_support μ x hB, norm_zero, zero_mul]; exact hGnn
  have hle : ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₀)) * ftF χ x (ftW S L θ₀ pt) - ftF χ x (ftW S L θ pt)‖ ≤
      ∑' μ, G μ := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hGs)).trans
      (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hGs) hGs)
  refine hle.trans (le_of_eq ?_)
  simp only [hG]
  rw [tsum_mul_left]
  rfl

end Resonance

/-! ### Library part PE: the input coordinate along a segment of the first half, with a margin -/

section InputSegmentR

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- On a segment of the first half the state stays in the chart disk when the input coordinate, propagated from a
reference value, stays near the input constant; the input coordinate follows the linear flow up to the omitted right
charges. -/
private theorem ftIn_segmentR {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ μ, ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤ Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ)
    {L : ℂ} {pt : MixedCoefficientPoint S} (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hηpt : pt.2.2.2 = x.2.2)
    {θa θb : ℂ} {ζ : ℝ → ℂ} (hseg : FtSegment S L x.1 pt θa θb ζ) {Lr : ℝ} (hLr : 0 ≤ Lr)
    (hpath : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (θa + (τ : ℂ) * (θb - θa)).re ∧ Lr ≤ (L - (θa + (τ : ℂ) * (θb - θa))).re)
    (hβe : ∀ θ, ftBetaE (Φ.chart Nc M hN hM) x (ftW S L θ pt) = x.2.1) (hmono : 0 ≤ (x.1 * (θb - θa)).re)
    (hζ0 : ‖ζ 0‖ < 2 * Φ.stateRadius) {Ustar : ℂ} {e0 err Sb : ℝ}
    (hU0 : ‖ftPhi (Φ.chart Nc M hN hM) x (ftW S L θa pt) (ζ 0) - Complex.exp ((-x.1 + x.2.1) * θa) * Ustar‖ ≤ e0)
    (hSb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((-x.1 + x.2.1) * (θa + (τ : ℂ) * (θb - θa))) * Ustar -
        ftF (Φ.chart Nc M hN hM) x (ftW S L (θa + (τ : ℂ) * (θb - θa)) pt)‖ ≤ Sb)
    (herr : ‖θb - θa‖ * ftKin S Φ.stateRadius * Real.exp (-((Nc : ℝ) * Lr)) *
      Real.exp (‖x.2.1‖ * ‖θb - θa‖) ≤ err)
    (hsmall : 8 / 7 * (err + Real.exp (‖x.2.1‖ * ‖θb - θa‖) * e0 + Sb) < 2 * Φ.stateRadius) :
    (∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ τ‖ < 2 * Φ.stateRadius) ∧
      ‖ftPhi (Φ.chart Nc M hN hM) x (ftW S L θb pt) (ζ 1) -
        Complex.exp ((-x.1 + x.2.1) * (θb - θa)) * ftPhi (Φ.chart Nc M hN hM) x (ftW S L θa pt) (ζ 0)‖ ≤ err := by
  set χ := Φ.chart Nc M hN hM
  have hamp := Φ.amplitude_positive
  have hsp := Φ.state_positive
  set Δ : ℂ := θb - θa with hΔ
  set u : ℝ → ℂ := fun τ => ftPhi χ x (ftW S L (θa + (τ : ℂ) * Δ) pt) (ζ τ) with hu
  set a : ℂ := (-x.1 + x.2.1) * Δ with ha
  set E : ℝ → ℂ := fun τ => Δ * (ftDPhi χ x (ftW S L (θa + (τ : ℂ) * Δ) pt) (ζ τ) +
      (-x.1 * ζ τ + ftG S x.2.2 (ftW S L (θa + (τ : ℂ) * Δ) pt) (ζ τ)) * ftPsi χ x (ftW S L (θa + (τ : ℂ) * Δ) pt) (ζ τ) -
      (-x.1 + x.2.1) * ftPhi χ x (ftW S L (θa + (τ : ℂ) * Δ) pt) (ζ τ)) with hE
  set ε : ℝ := ‖Δ‖ * ftKin S Φ.stateRadius * Real.exp (-((Nc : ℝ) * Lr)) with hε
  have hf : Summable (fun μ => ‖χ.inputConstant μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    ftT_summable_of_geom (by positivity) hamp.le (by linarith) hfb
  have hwτ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ftW S L (θa + (τ : ℂ) * Δ) pt‖ ≤ Φ.amplitude / 2 := fun τ hτ =>
    (ftW_norm_le h L _ pt (hpath τ hτ).1 (hLr.trans (hpath τ hτ).2)).trans hpt
  -- the equation of the input coordinate
  have hode : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ τ‖ < 2 * Φ.stateRadius →
      HasDerivWithinAt u (a * u τ + E τ) (Icc 0 1) τ := by
    intro τ hτ hζ
    have hd := ftU_hasDerivWithinAt χ hamp hsp hx hf hseg hτ (by linarith [hwτ τ hτ]) (by linarith)
    rw [hηpt] at hd
    refine hd.congr_deriv ?_
    simp only [hu, ha, hE]
    ring
  have hEb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ τ‖ < 2 * Φ.stateRadius → ‖E τ‖ ≤ ε := by
    intro τ hτ hζ
    have hb := ftE_path_bound h Φ hN hM hx hη hfb (hpath τ hτ).1 (hLr.trans (hpath τ hτ).2) hpt
      (hβe _) hζ
    simp only [hE, hε]
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ftKin_nonneg S hsp)
    have := (hpath τ hτ).2
    have hNc : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
    nlinarith
  -- the real part of the rate
  have hare : a.re ≤ ‖x.2.1‖ * ‖Δ‖ := by
    have : a.re = -(x.1 * Δ).re + (x.2.1 * Δ).re := by simp only [ha]; ring_nf; simp [Complex.mul_re]
    rw [this]
    have h1 := Complex.re_le_norm (x.2.1 * Δ)
    rw [norm_mul] at h1
    linarith
  -- the bound up to a time below which the state stays in the chart disk
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) t, ‖ζ s‖ < 2 * Φ.stateRadius) →
      ‖u t - Complex.exp (a * t) * u 0‖ ≤ err := by
    intro t ht hall
    have hmaps : MapsTo (fun s : ℝ => t * s) (Icc 0 1) (Icc 0 1) :=
      fun s hs => ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
    have hode' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => u (t * s))
        (((t : ℂ) * a) * u (t * s) + (t : ℂ) * E (t * s)) (Icc 0 1) s := by
      intro s hs
      have hts := hmaps hs
      have hζs : ‖ζ (t * s)‖ < 2 * Φ.stateRadius := hall _ ⟨hts.1, by nlinarith [hs.2, ht.1]⟩
      have hlin : HasDerivWithinAt (fun s : ℝ => t * s) t (Icc 0 1) s := by
        simpa using ((hasDerivAt_id s).const_mul t).hasDerivWithinAt
      have hc := (hode _ hts hζs).scomp s hlin hmaps
      refine hc.congr_deriv ?_
      simp only [Complex.real_smul]
      ring
    have hEb' : ∀ s ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * E (t * s)‖ ≤ ε := by
      intro s hs
      have hts := hmaps hs
      have hζs : ‖ζ (t * s)‖ < 2 * Φ.stateRadius := hall _ ⟨hts.1, by nlinarith [hs.2, ht.1]⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖E (t * s)‖ ≤ 1 * ε := mul_le_mul ht.2 (hEb _ hts hζs) (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have hlf := norm_sub_exp_mul_le_of_linear hode' hEb' 1 ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, Complex.ofReal_one, mul_zero] at hlf
    rw [mul_comm a (t : ℂ)]
    refine hlf.trans ?_
    have hmax : max 0 ((t : ℂ) * a).re ≤ ‖x.2.1‖ * ‖Δ‖ := by
      refine max_le (by positivity) ?_
      have : ((t : ℂ) * a).re = t * a.re := by simp [Complex.mul_re]
      rw [this]
      calc t * a.re ≤ t * (‖x.2.1‖ * ‖Δ‖) := mul_le_mul_of_nonneg_left hare ht.1
        _ ≤ 1 * (‖x.2.1‖ * ‖Δ‖) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = _ := one_mul _
    calc ε * Real.exp (max 0 ((t : ℂ) * a).re) ≤ ε * Real.exp (‖x.2.1‖ * ‖Δ‖) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmax) (by
            simp only [hε]; have := ftKin_nonneg S hsp; positivity)
      _ ≤ err := by simpa [hε] using herr
  -- the state from the input coordinate
  set A : ℝ := 8 / 7 * (err + Real.exp (‖x.2.1‖ * ‖Δ‖) * e0 + Sb) with hA
  have hstate : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) t, ‖ζ s‖ < 2 * Φ.stateRadius) → ‖ζ t‖ ≤ A := by
    intro t ht hall
    have hPt := hP t ht hall
    have hζt : ‖ζ t‖ < 2 * Φ.stateRadius := hall t ⟨ht.1, le_rfl⟩
    have hnear := ftPhi_near χ hamp hsp hx hf (w := ftW S L (θa + (t : ℂ) * Δ) pt) (by linarith [hwτ t ht])
      (show ‖ζ t‖ < 4 * Φ.stateRadius by linarith)
    have hexp : ‖Complex.exp (a * t)‖ ≤ Real.exp (‖x.2.1‖ * ‖Δ‖) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have : (a * (t : ℂ)).re = a.re * t := by simp [Complex.mul_re]
      rw [this]
      calc a.re * t ≤ ‖x.2.1‖ * ‖Δ‖ * t := by
            rcases le_or_gt 0 a.re with h0 | h0
            · exact mul_le_mul_of_nonneg_right hare ht.1
            · nlinarith [ht.1]
        _ ≤ ‖x.2.1‖ * ‖Δ‖ * 1 := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = _ := mul_one _
    have hu0 : u 0 = ftPhi χ x (ftW S L θa pt) (ζ 0) := by simp [hu]
    have hcomb : Complex.exp (a * t) * Complex.exp ((-x.1 + x.2.1) * θa) =
        Complex.exp ((-x.1 + x.2.1) * (θa + (t : ℂ) * Δ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [ha]; ring
    have hut : ‖u t - ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt)‖ ≤ err + Real.exp (‖x.2.1‖ * ‖Δ‖) * e0 + Sb := by
      have e : u t - ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt) = (u t - Complex.exp (a * t) * u 0) +
          Complex.exp (a * t) * (u 0 - Complex.exp ((-x.1 + x.2.1) * θa) * Ustar) +
          (Complex.exp ((-x.1 + x.2.1) * (θa + (t : ℂ) * Δ)) * Ustar - ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt)) := by
        rw [← hcomb]; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hPt ?_)) (hSb t ht))
      rw [norm_mul, hu0]
      exact mul_le_mul hexp hU0 (norm_nonneg _) (Real.exp_pos _).le
    have hv : ‖ζ t‖ ≤ ‖u t - ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt)‖ + ‖ζ t‖ / 8 := by
      have h4 : ‖ζ t‖ ≤ ‖ftPhi χ x (ftW S L (θa + (t : ℂ) * Δ) pt) (ζ t) - ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt)‖ +
          ‖ftPhi χ x (ftW S L (θa + (t : ℂ) * Δ) pt) (ζ t) - ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt) - ζ t‖ := by
        have := norm_sub_norm_le (ζ t) (ftPhi χ x (ftW S L (θa + (t : ℂ) * Δ) pt) (ζ t) -
          ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt))
        rw [norm_sub_rev (ftPhi χ x _ (ζ t) - ftF χ x _) (ζ t)]
        linarith [norm_sub_rev (ζ t) (ftPhi χ x (ftW S L (θa + (t : ℂ) * Δ) pt) (ζ t) -
          ftF χ x (ftW S L (θa + (t : ℂ) * Δ) pt))]
      have hut' : u t = ftPhi χ x (ftW S L (θa + (t : ℂ) * Δ) pt) (ζ t) := rfl
      rw [hut']
      linarith
    rw [hA]
    nlinarith [norm_nonneg (ζ t)]
  -- the bootstrap
  have hcont : ContinuousOn ζ (Icc 0 1) := fun τ hτ => (hseg τ hτ).2.continuousWithinAt
  have hbd := le_of_continuity_bootstrap (f := fun τ => ‖ζ τ‖) (a := A) (b := 2 * Φ.stateRadius)
    (continuous_norm.comp_continuousOn hcont) (by rw [hA]; linarith [hsmall]) (fun τ hτ hlt => by
      rcases eq_or_lt_of_le hτ.1 with h0 | hpos
      · rw [← h0]
        exact hstate 0 ⟨le_rfl, zero_le_one⟩ fun s hs => by
          have : s = 0 := le_antisymm hs.2 hs.1
          rw [this]; exact hζ0
      · have hbelow : ∀ s ∈ Ioo (0 : ℝ) τ, ‖ζ s‖ ≤ A := fun s hs =>
          hstate s ⟨hs.1.le, (hs.2.trans_le hτ.2).le⟩ fun s' hs' => hlt s' ⟨hs'.1, lt_of_le_of_lt hs'.2 hs.2⟩
        have hc : ContinuousWithinAt (fun s => ‖ζ s‖) (Ioo 0 τ) τ :=
          ((hcont τ hτ).norm).mono fun s hs => ⟨hs.1.le, (hs.2.trans_le hτ.2).le⟩
        have ht : Tendsto (fun s => ‖ζ s‖) (𝓝[<] τ) (𝓝 ‖ζ τ‖) := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]; exact hc.tendsto
        exact le_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs => hbelow s hs))
  have hall : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ τ‖ < 2 * Φ.stateRadius := fun τ hτ =>
    lt_of_le_of_lt (hbd τ hτ) (by rw [hA]; linarith [hsmall])
  refine ⟨hall, ?_⟩
  have h1 := hP 1 ⟨zero_le_one, le_rfl⟩ fun s hs => hall s ⟨hs.1, hs.2⟩
  have hu1 : u 1 = ftPhi χ x (ftW S L θb pt) (ζ 1) := by
    simp only [hu, Complex.ofReal_one, one_mul, hΔ]; ring_nf
  have hu0 : u 0 = ftPhi χ x (ftW S L θa pt) (ζ 0) := by simp [hu]
  rw [hu1, hu0] at h1
  simpa [ha] using h1

end InputSegmentR

/-! ### Library part PF: the transition along a three-sided path, with a margin -/

section CorePathR

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

include h in
/-- The transition along a three-sided path in fast time (`lem:mixed-fast-transition`, `08-mixed.tex:931–1006`): the
first half follows the input coordinate, the midpoint inverts it by the joint inverse, and the second half follows
the output coordinate of the linear flow of the fiber variable. -/
private theorem ftCore_pathR {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m)
    (hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ))
    {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfb : ∀ μ, ‖(Φ.chart Nc M hN hM).inputConstant μ x‖ ≤ Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ)
    {κ : ℂ} (hκ : κ ≠ 0) (hT : ftTbound Φ (Φ.chart Nc M hN hM) x κ < S.stateRadius / 2)
    (hTs : ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) < 2 * Φ.stateRadius)
    {L : ℂ} {pt : MixedCoefficientPoint S} (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hηpt : pt.2.2.2 = x.2.2)
    (hβe : ∀ θ, ftBetaE (Φ.chart Nc M hN hM) x (ftW S L θ pt) = x.2.1)
    {θ₁ θ₂ : ℂ} {ζ₀ ζ₁ ζ₂ : ℝ → ℂ} (hs₀ : FtSegment S L x.1 pt 0 θ₁ ζ₀) (hs₁ : FtSegment S L x.1 pt θ₁ θ₂ ζ₁)
    (hs₂ : FtSegment S L x.1 pt θ₂ L ζ₂) (hj₁ : ζ₁ 0 = ζ₀ 1) (hj₂ : ζ₂ 0 = ζ₁ 1)
    (hz₀ : ‖ζ₀ 0‖ < 2 * Φ.stateRadius) {Lr : ℝ} (hLr : 0 ≤ Lr)
    (hp₀ : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (0 + (τ : ℂ) * (θ₁ - 0)).re ∧ Lr ≤ (L - (0 + (τ : ℂ) * (θ₁ - 0))).re)
    (hp₁ : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (θ₁ + (τ : ℂ) * (θ₂ - θ₁)).re ∧ 0 ≤ (L - (θ₁ + (τ : ℂ) * (θ₂ - θ₁))).re)
    (hp₁a : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), Lr ≤ (L - (θ₁ + (τ : ℂ) * (θ₂ - θ₁))).re)
    (hp₁b : ∀ τ ∈ Icc (1 / 2 : ℝ) 1, Lr ≤ (θ₁ + (τ : ℂ) * (θ₂ - θ₁)).re)
    (hp₂ : ∀ τ ∈ Icc (0 : ℝ) 1, Lr ≤ (θ₂ + (τ : ℂ) * (L - θ₂)).re ∧ 0 ≤ (L - (θ₂ + (τ : ℂ) * (L - θ₂))).re)
    (hm₀ : 0 ≤ (x.1 * θ₁).re) (hm₁ : 0 ≤ (x.1 * (θ₂ - θ₁)).re) (hm₂ : 0 ≤ (x.1 * (L - θ₂)).re)
    {err₀ err₁ : ℝ}
    (he₀ : ‖θ₁‖ * ftKin S Φ.stateRadius * Real.exp (-((Nc : ℝ) * Lr)) * Real.exp (‖x.2.1‖ * ‖θ₁‖) ≤ err₀)
    (he₁ : ‖(θ₂ - θ₁) / 2‖ * ftKin S Φ.stateRadius * Real.exp (-((Nc : ℝ) * Lr)) *
      Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) ≤ err₁)
    {Sb₀ Sb₁ : ℝ}
    (hSb₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((-x.1 + x.2.1) * (0 + (τ : ℂ) * (θ₁ - 0))) *
        ftPhi (Φ.chart Nc M hN hM) x (ftW S L 0 pt) (ζ₀ 0) -
      ftF (Φ.chart Nc M hN hM) x (ftW S L (0 + (τ : ℂ) * (θ₁ - 0)) pt)‖ ≤ Sb₀)
    (hSb₁ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((-x.1 + x.2.1) * (θ₁ + (τ : ℂ) * ((θ₂ - θ₁) / 2))) *
        ftPhi (Φ.chart Nc M hN hM) x (ftW S L 0 pt) (ζ₀ 0) -
      ftF (Φ.chart Nc M hN hM) x (ftW S L (θ₁ + (τ : ℂ) * ((θ₂ - θ₁) / 2)) pt)‖ ≤ Sb₁)
    (hsm₀ : 8 / 7 * (err₀ + Sb₀) < 2 * Φ.stateRadius)
    (hsm₁ : 8 / 7 * (err₁ + Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) * err₀ + Sb₁) < 2 * Φ.stateRadius)
    {Lr₂ : ℝ} (hLr₂ : 0 ≤ Lr₂) (hmid₁ : Lr₂ ≤ (θ₁ + (θ₂ - θ₁) / 2).re)
    (hmid₂ : Lr₂ ≤ (L - (s : ℂ) - (θ₁ + (θ₂ - θ₁) / 2)).re)
    {qb : ℝ} (hqb : qb ≤ 1)
    (hu : 2 * (‖Complex.exp ((-x.1 + x.2.1) * (θ₁ + (θ₂ - θ₁) / 2)) *
        ftPhi (Φ.chart Nc M hN hM) x (ftW S L 0 pt) (ζ₀ 0) / κ‖ *
      Real.exp (‖x.2.1‖ * (‖(θ₂ - θ₁) / 2‖ + ‖L - θ₂‖))) / Φ.amplitude ≤ qb)
    {Iw₁ Iw₂ : ℝ}
    (hI₁ : ∫ τ in (0 : ℝ)..1, ‖θ₂ - (θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁))‖ *
      (Real.exp (-(S.fastLower * ((θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁)) +
          (τ : ℂ) * (θ₂ - (θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁)))).re)) +
        Real.exp (-(S.fastLower * (L - ((θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁)) +
          (τ : ℂ) * (θ₂ - (θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁))))).re))) ≤ Iw₁)
    (hI₂ : ∫ τ in (0 : ℝ)..1, ‖L - θ₂‖ * (Real.exp (-(S.fastLower * (θ₂ + (τ : ℂ) * (L - θ₂)).re)) +
        Real.exp (-(S.fastLower * (L - (θ₂ + (τ : ℂ) * (L - θ₂))).re))) ≤ Iw₂) :
    ‖ζ₂ 1 - ftTout (Φ.chart Nc M hN hM) x κ (Fin.snoc (ftW S L L pt)
        (Complex.exp ((-x.1 + x.2.1) * L) * ftPhi (Φ.chart Nc M hN hM) x (ftW S L 0 pt) (ζ₀ 0) / κ))‖ ≤
      ((8 / 7 * (err₁ + Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) * err₀ +
          ftHboundM S Φ κ m * (2 * Real.exp (-((Nc : ℝ) * Lr₂)) + qb ^ (M + 1)) * ftCg89 S) +
        ‖(θ₂ - θ₁) / 2‖ * (ftQbound S x (ftTbound Φ (Φ.chart Nc M hN hM) x κ) *
          (Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * ftCgeo S)) *
          Real.exp (4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) * Iw₁) +
        ‖L - θ₂‖ * (ftQbound S x (ftTbound Φ (Φ.chart Nc M hN hM) x κ) *
          (Real.exp (-((Nc : ℝ) * Lr)) + qb ^ (M + 1)) * ftCgeo S)) *
        Real.exp (4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) * Iw₂) := by
  set χ := Φ.chart Nc M hN hM with hχ
  set u₀ := ftPhi χ x (ftW S L 0 pt) (ζ₀ 0) with hu₀
  set θm : ℂ := θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁) with hθm
  have hamp := Φ.amplitude_positive
  have hhalf : (θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁)) - θ₁ = (θ₂ - θ₁) / 2 := by push_cast; ring
  have hθmD : θm - θ₁ = (θ₂ - θ₁) / 2 := hhalf
  -- the first half
  obtain ⟨hb₀, hi₀⟩ := ftIn_segmentR h Φ hN hM hx hη hCf hfb hpt hηpt hs₀ hLr hp₀ hβe (by simpa using hm₀) hz₀
    (Ustar := u₀) (e0 := 0) (Sb := Sb₀) (by simp [hu₀, hχ]) hSb₀ (by simpa using he₀) (by simpa using hsm₀)
  have hs₁a := ftSegment_restrict_left hs₁ (τ₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hm₁a : 0 ≤ (x.1 * (θm - θ₁)).re := by
    rw [hθmD, show x.1 * ((θ₂ - θ₁) / 2) = (x.1 * (θ₂ - θ₁)) / 2 by ring, Complex.div_ofNat_re]; linarith
  have hp₁a' : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (θ₁ + (τ : ℂ) * (θm - θ₁)).re ∧ Lr ≤ (L - (θ₁ + (τ : ℂ) * (θm - θ₁))).re := by
    intro τ hτ
    have hτ' : τ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hτ'' : τ / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have e : θ₁ + (τ : ℂ) * (θm - θ₁) = θ₁ + ((τ / 2 : ℝ) : ℂ) * (θ₂ - θ₁) := by rw [hθmD]; push_cast; ring
    rw [e]
    exact ⟨(hp₁ _ hτ').1, hp₁a _ hτ''⟩
  have hζ1 : ‖(fun τ : ℝ => ζ₁ (1 / 2 * τ)) 0‖ < 2 * Φ.stateRadius := by
    simp only [mul_zero]; rw [hj₁]; exact hb₀ 1 ⟨zero_le_one, le_rfl⟩
  have hU1' : ‖ftPhi χ x (ftW S L θ₁ pt) ((fun τ : ℝ => ζ₁ (1 / 2 * τ)) 0) -
      Complex.exp ((-x.1 + x.2.1) * θ₁) * u₀‖ ≤ err₀ := by
    simp only [mul_zero]; rw [hj₁]; simpa using hi₀
  have he₁' : ‖θm - θ₁‖ * ftKin S Φ.stateRadius * Real.exp (-((Nc : ℝ) * Lr)) *
      Real.exp (‖x.2.1‖ * ‖θm - θ₁‖) ≤ err₁ := by rw [hθmD]; exact he₁
  have hsm₁' : 8 / 7 * (err₁ + Real.exp (‖x.2.1‖ * ‖θm - θ₁‖) * err₀ + Sb₁) < 2 * Φ.stateRadius := by
    rw [hθmD]; exact hsm₁
  have hSb₁' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((-x.1 + x.2.1) * (θ₁ + (τ : ℂ) * (θm - θ₁))) * u₀ -
      ftF χ x (ftW S L (θ₁ + (τ : ℂ) * (θm - θ₁)) pt)‖ ≤ Sb₁ := by
    rw [hθmD]; exact hSb₁
  obtain ⟨hb₁, hi₁⟩ := ftIn_segmentR h Φ hN hM hx hη hCf hfb hpt hηpt hs₁a hLr hp₁a' hβe hm₁a hζ1
    (Ustar := u₀) (e0 := err₀) (err := err₁) (Sb := Sb₁) hU1' hSb₁' he₁' hsm₁'
  simp only [mul_zero, mul_one] at hi₁
  rw [hj₁] at hi₁
  -- the fiber value at the midpoint
  set Um : ℂ := Complex.exp ((-x.1 + x.2.1) * θm) * u₀ with hUm
  have hmid_in : ‖ftPhi χ x (ftW S L θm pt) (ζ₁ (1 / 2)) - Um‖ ≤ err₁ + Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) * err₀ := by
    have e : Um = Complex.exp ((-x.1 + x.2.1) * (θm - θ₁)) * Complex.exp ((-x.1 + x.2.1) * (θ₁ - 0)) * u₀ := by
      rw [hUm, ← Complex.exp_add]; congr 2; ring
    have h1 : ‖Complex.exp ((-x.1 + x.2.1) * (θm - θ₁))‖ ≤ Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) := by
      have := ftT_norm_exp_lin_le x.1 x.2.1 (θm - θ₁) hm₁a
      rwa [hθmD] at this ⊢
    have hθm' : θ₁ + ((1 / 2 : ℝ) : ℂ) * (θ₂ - θ₁) = θm := rfl
    rw [hθm'] at hi₁
    calc _ = ‖(ftPhi χ x (ftW S L θm pt) (ζ₁ (1 / 2)) - Complex.exp ((-x.1 + x.2.1) * (θm - θ₁)) *
            ftPhi χ x (ftW S L θ₁ pt) (ζ₀ 1)) + Complex.exp ((-x.1 + x.2.1) * (θm - θ₁)) *
            (ftPhi χ x (ftW S L θ₁ pt) (ζ₀ 1) - Complex.exp ((-x.1 + x.2.1) * (θ₁ - 0)) * u₀)‖ := by rw [e]; ring_nf
      _ ≤ err₁ + Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) * err₀ := by
          refine (norm_add_le _ _).trans (add_le_add hi₁ ?_)
          rw [norm_mul]
          exact mul_le_mul h1 hi₀ (norm_nonneg _) (Real.exp_pos _).le
  -- the midpoint
  have hzm : ‖ζ₁ (1 / 2)‖ < 2 * Φ.stateRadius := by
    have := hb₁ 1 ⟨zero_le_one, le_rfl⟩; simpa using this
  have hθm2 : θ₁ + (θ₂ - θ₁) / 2 = θm := by rw [hθm]; push_cast; ring
  rw [hθm2, ← hUm] at hu
  have hE1 : 1 ≤ Real.exp (‖x.2.1‖ * (‖(θ₂ - θ₁) / 2‖ + ‖L - θ₂‖)) := Real.one_le_exp (by positivity)
  have huk0 : 0 ≤ ‖Um / κ‖ := norm_nonneg _
  have hum : 2 * ‖Um / κ‖ / Φ.amplitude ≤ qb := by
    refine le_trans ?_ hu
    rw [div_le_div_iff_of_pos_right hamp]
    nlinarith
  have hθmre : Lr₂ ≤ θm.re := by rw [← hθm2]; exact hmid₁
  have hLθmre : Lr₂ ≤ (L - (s : ℂ) - θm).re := by rw [← hθm2]; exact hmid₂
  have hmid := ftMidD h Φ hN hM hx hη hm0 hm1 hm hs hsm hfib hκ hTs hLr₂ hθmre hLθmre hpt (hβe θm) hum hqb hzm
  -- the second half of the middle side
  have hs₁b := ftSegment_restrict_right hs₁ (τ₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hD1 : θ₂ - θm = (θ₂ - θ₁) / 2 := by rw [hθm]; push_cast; ring
  have hm₁b : 0 ≤ (x.1 * (θ₂ - θm)).re := by
    rw [hD1, show x.1 * ((θ₂ - θ₁) / 2) = (x.1 * (θ₂ - θ₁)) / 2 by ring, Complex.div_ofNat_re]; linarith
  have hp₁b' : ∀ τ ∈ Icc (0 : ℝ) 1, Lr ≤ (θm + (τ : ℂ) * (θ₂ - θm)).re ∧ 0 ≤ (L - (θm + (τ : ℂ) * (θ₂ - θm))).re := by
    intro τ hτ
    have hτ' : 1 / 2 + τ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hτ'' : 1 / 2 + τ / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have e : θm + (τ : ℂ) * (θ₂ - θm) = θ₁ + ((1 / 2 + τ / 2 : ℝ) : ℂ) * (θ₂ - θ₁) := by
      rw [hD1, hθm]; push_cast; ring
    rw [e]
    exact ⟨hp₁b _ hτ'', (hp₁ _ hτ').2⟩
  have hub : 2 * (‖Um / κ‖ * Real.exp (‖x.2.1‖ * ‖θ₂ - θm‖)) / Φ.amplitude ≤ qb := by
    refine le_trans ?_ hu
    rw [div_le_div_iff_of_pos_right hamp, hD1]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) huk0) (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  have hI₁' := hI₁
  have hout₁ := ftOut_segment h Φ hN hM hx hη hfib κ hT hpt hηpt hs₁b hLr hp₁b' hβe hm₁b hub hqb hI₁'
  have e0 : (1 / 2 : ℝ) + (1 - 1 / 2) * 0 = 1 / 2 := by norm_num
  have e1 : (1 / 2 : ℝ) + (1 - 1 / 2) * 1 = 1 := by norm_num
  simp only [e0, e1] at hout₁
  rw [hD1] at hout₁
  -- the last side
  set u₂ : ℂ := Complex.exp ((-x.1 + x.2.1) * ((θ₂ - θ₁) / 2)) * (Um / κ) with hu₂
  have hexp1 := ftT_norm_exp_lin_le x.1 x.2.1 ((θ₂ - θ₁) / 2) (by rw [← hD1]; exact hm₁b)
  have hu2b : 2 * (‖u₂‖ * Real.exp (‖x.2.1‖ * ‖L - θ₂‖)) / Φ.amplitude ≤ qb := by
    refine le_trans ?_ hu
    rw [div_le_div_iff_of_pos_right hamp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖u₂‖ * Real.exp (‖x.2.1‖ * ‖L - θ₂‖) =
        ‖Complex.exp ((-x.1 + x.2.1) * ((θ₂ - θ₁) / 2))‖ * ‖Um / κ‖ * Real.exp (‖x.2.1‖ * ‖L - θ₂‖) := by
          rw [hu₂, norm_mul]
      _ ≤ Real.exp (‖x.2.1‖ * ‖(θ₂ - θ₁) / 2‖) * ‖Um / κ‖ * Real.exp (‖x.2.1‖ * ‖L - θ₂‖) := by gcongr
      _ = ‖Um / κ‖ * Real.exp (‖x.2.1‖ * (‖(θ₂ - θ₁) / 2‖ + ‖L - θ₂‖)) := by
          rw [mul_add, Real.exp_add]; ring
  have hout₂ := ftOut_segment h Φ hN hM hx hη hfib κ hT hpt hηpt hs₂ hLr hp₂ hβe hm₂ hu2b hqb hI₂
  rw [hj₂] at hout₂
  have hfin : Complex.exp ((-x.1 + x.2.1) * (L - θ₂)) * u₂ = Complex.exp ((-x.1 + x.2.1) * L) * u₀ / κ := by
    rw [hu₂, hUm]
    rw [show Complex.exp ((-x.1 + x.2.1) * (L - θ₂)) * (Complex.exp ((-x.1 + x.2.1) * ((θ₂ - θ₁) / 2)) * (Complex.exp ((-x.1 + x.2.1) * θm) * u₀ / κ)) =
      Complex.exp ((-x.1 + x.2.1) * (L - θ₂) + (-x.1 + x.2.1) * ((θ₂ - θ₁) / 2) + (-x.1 + x.2.1) * θm) * u₀ / κ by
        rw [Complex.exp_add, Complex.exp_add]; ring]
    congr 2
    rw [← hD1]; ring
  rw [hfin] at hout₂
  have hKg : 0 ≤ Real.exp (4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) * Iw₂) :=
    (Real.exp_pos _).le
  refine hout₂.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) hKg)
  refine hout₁.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (Real.exp_pos _).le)
  refine hmid.trans (mul_le_mul_of_nonneg_left (add_le_add hmid_in le_rfl) (by norm_num))

end CorePathR

/-! ### Library part PG: the charge terms with a margin -/

/-- The left shift of the layers by `s`: the left layers are multiplied by `e^{-a_j s}`, the right ones are kept. -/
private def ftDsL (S : MixedSpec) (s : ℝ) : ComplexSpace (S.left.count + S.right.count) :=
  ftW S (s : ℂ) (s : ℂ) (ftOnePt S)

private theorem ftDsL_monomial (S : MixedSpec) (s : ℝ) (ν : MixedFastIndex S) :
    fastMonomial (ftDsL S s) ν = Complex.exp (-(mixedChartLeftCharge S ν : ℂ) * (s : ℂ)) := by
  unfold ftDsL
  rw [ftW_monomial]
  have h0 : fastAmplitudes (ftOnePt S) = fun _ => (1 : ℂ) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fastAmplitudes, ftOnePt]
  have h1 : fastMonomial (fastAmplitudes (ftOnePt S)) ν = 1 := by
    rw [h0]; simp [fastMonomial]
  rw [h1, one_mul]
  congr 1
  ring

private theorem ftDsL_norm (S : MixedSpec) (s : ℝ) (ν : MixedFastIndex S) :
    ‖fastMonomial (ftDsL S s) ν‖ = Real.exp (-((mixedChartLeftCharge S ν : ℝ) * s)) := by
  rw [ftDsL_monomial, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private theorem ftDsL_le_one (h : S.damped = true) {s : ℝ} (hs : 0 ≤ s) (ν : MixedFastIndex S) :
    ‖fastMonomial (ftDsL S s) ν‖ ≤ 1 := by
  rw [ftDsL_norm]
  have hA : (0 : ℝ) ≤ (mixedChartLeftCharge S ν : ℝ) := by exact_mod_cast (ftCharge_nonneg h ν).1
  exact Real.exp_le_one_iff.2 (by nlinarith)

private theorem ftDsL_balanced (h : S.damped = true) {s : ℝ} (hs : 0 ≤ s) {ν : MixedFastIndex S} (hν : ν ≠ 0)
    (hbal : mixedChartImbalance S ν = 0) :
    ‖fastMonomial (ftDsL S s) ν‖ ≤ Real.exp (-((fastOmega S : ℝ) * s)) := by
  rw [ftDsL_norm]
  have hA := ftBalanced_charge_ge h hν hbal
  apply Real.exp_le_exp.2
  nlinarith

/-- The path layers are the left shift of the path layers of the shortened passage at the shifted time. -/
private theorem ftW_shiftL (S : MixedSpec) (L θ : ℂ) (pt : MixedCoefficientPoint S) (s : ℝ) :
    ftW S L θ pt = fun i => ftDsL S s i * ftW S (L - s) (θ - s) pt i := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [ftDsL, ftW, ftOnePt, Fin.append_left, one_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  · simp only [ftDsL, ftW, ftOnePt, Fin.append_right, one_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring

section ChargesM

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The balanced detuning series with layer-scaled coefficients is small when the scaling is small on balanced
indices. -/
private theorem ftBetaG_norm_le (χ : MixedFastChart S Nc M Φ.amplitude Φ.stateRadius Φ.parameterRadius)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {d : ComplexSpace (S.left.count + S.right.count)} {e : ℝ} (he0 : 0 ≤ e)
    (hdb : ∀ ν, ν ≠ 0 → mixedChartImbalance S ν = 0 → ‖fastMonomial d ν‖ ≤ e)
    {w : ComplexSpace (S.left.count + S.right.count)} (hw : ‖w‖ ≤ 4 * Φ.amplitude) :
    ‖∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ ≤ e / 4 := by
  have hamp := Φ.amplitude_positive
  have hρ : (0 : ℝ) < 4 * Φ.amplitude := by positivity
  have hb : Summable (fun κ => ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) :=
    Summable.of_nonneg_of_le (fun κ => by positivity)
      (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) χ.beta_summable
  have hterm : ∀ κ, ‖(fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ ≤
      e * (‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) := by
    intro κ
    by_cases hβ0 : χ.beta κ x = 0
    · simp [hβ0]
    · have hbal : mixedChartImbalance S κ = 0 := by
        by_contra hne; exact hβ0 (χ.beta_support κ x (Or.inl hne))
      have hκ0 : κ ≠ 0 := by
        intro h0; exact hβ0 (χ.beta_support κ x (Or.inr (Or.inr h0)))
      have hd := hdb κ hκ0 hbal
      have hwκ := ftT_norm_fastMonomial_le hρ.le w hw κ
      rw [norm_mul, norm_mul]
      calc ‖fastMonomial d κ‖ * ‖χ.beta κ x‖ * ‖fastMonomial w κ‖ ≤
          e * ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ := by gcongr
        _ = _ := by ring
  have hs1 : Summable (fun κ => e * (‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ)) := hb.mul_left e
  calc _ ≤ ∑' κ, ‖(fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs1)
    _ ≤ ∑' κ, e * (‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ) :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs1) hs1
    _ = e * ∑' κ, ‖χ.beta κ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree κ := tsum_mul_left
    _ ≤ e * (1 / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ he0
        calc _ ≤ ∑' κ, χ.betaMajorant κ * (4 * Φ.amplitude) ^ additiveFastDegree κ :=
              Summable.tsum_le_tsum (fun κ => mul_le_mul_of_nonneg_right (χ.beta_bound κ x hx) (by positivity)) hb
                χ.beta_summable
          _ ≤ 1 / 4 := χ.beta_small.le
    _ = _ := by ring

/-- The substituted fibers evaluated at a layer-scaled point, with a margin. -/
private theorem ftFiberSubG_eval {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|)
    {d : ComplexSpace (S.left.count + S.right.count)} (hd1 : ∀ ν, ‖fastMonomial d ν‖ ≤ 1)
    (hdb : ∀ ν, ν ≠ 0 → mixedChartImbalance S ν = 0 → ‖fastMonomial d ν‖ ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) {w : ComplexSpace (S.left.count + S.right.count)}
    (hw : ‖w‖ ≤ Φ.amplitude / 2) :
    HasSum (fun μ => mixedDetuningSubstitution S ((Φ.chart Nc M hN hM).fiber k) (Φ.chart Nc M hN hM).beta x μ *
        fastMonomial (fun i => d i * w i) μ)
      (∑' ν, (Φ.chart Nc M hN hM).fiber k ν
        (x.1, ftBetaE (Φ.chart Nc M hN hM) x (fun i => d i * w i), x.2.2) * fastMonomial (fun i => d i * w i) ν) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  obtain ⟨hdiff, -, hper⟩ := ftFiberSub_dataM Φ hN hM hx hm0 hm1 hm hk1 hkM
  set ρ : ℝ := 3 * Φ.amplitude / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hB : Summable (fun ν : MixedFastIndex S =>
      ftKfibM Φ M hM x.1 m * (Φ.amplitude⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by positivity : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)).mul_left (ftKfibM Φ M hM x.1 m)).congr fun ν => ?_
    rw [ftT_geom_ratio hamp hρ0.le]
    congr 2
    rw [hρ]; field_simp
  have hφ := ftBeta_summable Φ χ hx hρ0.le (by linarith)
  have hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ < m / 2 := by
    intro w hw
    have := ftBetaG_norm_le Φ χ hx hm0.le hdb (w := w) (by linarith)
    linarith
  have hev := ftSubScaled_eval S hρ0 (by positivity : (0 : ℝ) < m / 2) (fun ν z => χ.fiber k ν (x.1, z, x.2.2))
    hdiff _ hper hB (fun κ => χ.beta κ x) hφ (χ.beta_support 0 x (Or.inr (Or.inr rfl))) d hd1 hφR
    (w := w) (by linarith)
  have hz : (∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ) = ftBetaE χ x (fun i => d i * w i) := by
    unfold ftBetaE
    refine tsum_congr fun κ => ?_
    rw [ftT_fastMonomial_mul]; ring
  rw [hz] at hev
  have e1 : (∑' ν, fastMonomial d ν * χ.fiber k ν (x.1, ftBetaE χ x (fun i => d i * w i), x.2.2) *
      fastMonomial w ν) = ∑' ν, χ.fiber k ν (x.1, ftBetaE χ x (fun i => d i * w i), x.2.2) *
        fastMonomial (fun i => d i * w i) ν := by
    refine tsum_congr fun ν => ?_
    rw [ftT_fastMonomial_mul]; ring
  rw [e1] at hev
  refine hev.congr_fun fun μ => ?_
  rw [ftT_fastMonomial_mul]
  unfold mixedDetuningSubstitution
  ring

include h in
/-- The substituted input coordinate evaluated at a layer-scaled point, with a margin. -/
private theorem ftPhiSubG_eval {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    (hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|)
    {d : ComplexSpace (S.left.count + S.right.count)} (hd1 : ∀ ν, ‖fastMonomial d ν‖ ≤ 1)
    (hdb : ∀ ν, ν ≠ 0 → mixedChartImbalance S ν = 0 → ‖fastMonomial d ν‖ ≤ m)
    {v : ℂ} (hv : ‖v‖ < 4 * Φ.stateRadius) {w : ComplexSpace (S.left.count + S.right.count)}
    (hw : ‖w‖ ≤ Φ.amplitude / 2) :
    HasSum (fun μ => mixedInputDetuningSubstitution S (Φ.chart Nc M hN hM).inputLog
        (Φ.chart Nc M hN hM).inputConstant (Φ.chart Nc M hN hM).beta x v μ * fastMonomial (fun i => d i * w i) μ)
      (ftPhi (Φ.chart Nc M hN hM) (x.1, ftBetaE (Φ.chart Nc M hN hM) x (fun i => d i * w i), x.2.2)
        (fun i => d i * w i) v) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  set z := ftBetaE χ x (fun i => d i * w i) with hzdef
  -- the input constant part
  obtain ⟨hdiff, hbd⟩ := ftInputConstantSub_dataM Φ hN hM h hx hη hm0 hm1 hm
  set ρ : ℝ := 3 * Φ.amplitude / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hCf := ftCf_nonneg S
  have hB : Summable (fun ν : MixedFastIndex S =>
      2 / m * ftCf S * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν * ρ ^ additiveFastDegree ν) := by
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by positivity : (0 : ℝ) ≤ 3 / 8)
      (by norm_num)).mul_left (2 / m * ftCf S)).congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) hρ0.le]
    congr 2
    rw [hρ]; field_simp; ring
  have hφ := ftBeta_summable Φ χ hx hρ0.le (by linarith)
  have hφR : ∀ w : ComplexSpace (S.left.count + S.right.count), ‖w‖ < ρ →
      ‖∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ‖ < m / 2 := by
    intro w hw
    have := ftBetaG_norm_le Φ χ hx hm0.le hdb (w := w) (by linarith)
    linarith
  have hev := ftSubScaled_eval S hρ0 (by positivity : (0 : ℝ) < m / 2) (fun ν z => χ.inputConstant ν (x.1, z, x.2.2))
    hdiff _ hbd hB (fun κ => χ.beta κ x) hφ (χ.beta_support 0 x (Or.inr (Or.inr rfl))) d hd1 hφR
    (w := w) (by linarith)
  have hz : (∑' κ, (fastMonomial d κ * χ.beta κ x) * fastMonomial w κ) = z := by
    rw [hzdef]; unfold ftBetaE
    refine tsum_congr fun κ => ?_
    rw [ftT_fastMonomial_mul]; ring
  rw [hz] at hev
  have hzb : ‖z‖ < m / 2 := by rw [← hz]; exact hφR w (by linarith)
  have hdomz : (x.1, z, x.2.2) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    ftDomain_of_margin hx hm0 hm1 hm hzb
  -- the state part
  set a : MixedFastIndex S → ℂ := fun ν =>
    mixedInputCoordinate χ.inputLog χ.inputConstant x v ν - χ.inputConstant ν x with ha
  have habd : ∀ ν, ‖a ν‖ ≤ 4 * Φ.stateRadius * Real.exp (1 / 16) * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree ν :=
    fun ν => ftState_bound Φ χ hx hv ν
  have hasum : Summable (fun ν => ‖a ν‖ * (Φ.amplitude / 2) ^ additiveFastDegree ν) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ν => mul_le_mul_of_nonneg_right (habd ν)
      (by positivity)) ?_
    refine ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_left (4 * Φ.stateRadius * Real.exp (1 / 16))).congr fun ν => ?_
    rw [ftT_geom_ratio (by positivity) (by positivity)]
    congr 2
    field_simp; ring
  have hdw : ‖(fun i => d i * w i : ComplexSpace (S.left.count + S.right.count))‖ ≤ Φ.amplitude / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hdi : ‖d i‖ ≤ 1 := by
      have := hd1 (Pi.single i 1)
      simpa [fastMonomial, Pi.single_apply, Finset.prod_ite_eq'] using this
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hdi).trans ((norm_le_pi_norm w i).trans hw)
  have hA1 : HasSum (fun ν => a ν * fastMonomial (fun i => d i * w i) ν)
      (∑' ν, a ν * fastMonomial (fun i => d i * w i) ν) :=
    (ftT_series_summable (by positivity) a hasum hdw).hasSum
  have hev' : HasSum (fun μ => ftKsub Φ χ x μ * fastMonomial (fun i => d i * w i) μ)
      (∑' ν, χ.inputConstant ν (x.1, z, x.2.2) * fastMonomial (fun i => d i * w i) ν) := by
    have e1 : (∑' ν, fastMonomial d ν * χ.inputConstant ν (x.1, z, x.2.2) * fastMonomial w ν) =
        ∑' ν, χ.inputConstant ν (x.1, z, x.2.2) * fastMonomial (fun i => d i * w i) ν := by
      refine tsum_congr fun ν => ?_
      rw [ftT_fastMonomial_mul]; ring
    rw [e1] at hev
    refine hev.congr_fun fun μ => ?_
    rw [ftT_fastMonomial_mul]
    simp only [ftKsub]
    ring
  have htot := hev'.add hA1
  have hlhs : (fun μ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta x v μ *
      fastMonomial (fun i => d i * w i) μ) = fun μ => ftKsub Φ χ x μ * fastMonomial (fun i => d i * w i) μ +
        a μ * fastMonomial (fun i => d i * w i) μ := by
    funext μ
    rw [ftPs_eq_Fp Φ hN hM hx hm0 hm1 hm hv μ]
    simp only [ftFp, ha]
    ring
  rw [hlhs]
  convert htot using 1
  -- the right side
  have hfz : Summable (fun ν => χ.inputConstant ν (x.1, z, x.2.2) * fastMonomial (fun i => d i * w i) ν) :=
    ftT_series_summable (by positivity) _ (ftT_summable_of_geom (by positivity) (by positivity) (by linarith)
      (fun ν => hbd ν z (mem_ball_zero_iff.mpr hzb))) hdw
  have hscal : ∀ ν, mixedInputCoordinate χ.inputLog χ.inputConstant (x.1, z, x.2.2) v ν =
      χ.inputConstant ν (x.1, z, x.2.2) + a ν := by
    intro ν
    simp only [ha]
    unfold mixedInputCoordinate
    have hu : (∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog (x.1, z, x.2.2) (v * (s : ℂ)) ν) =
        ∫ s in (0 : ℝ)..1, mixedInputUnit χ.inputLog x (v * (s : ℂ)) ν := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      unfold mixedInputUnit
      congr 1
      funext ι
      exact ((χ.scalar_independent ι x.1 z x.2.1 x.2.2 (v * (s : ℂ)) hdomz hx (ftT_ray_mem hv hs)).2.1)
    rw [hu]; ring
  unfold ftPhi
  rw [← Summable.tsum_add hfz hA1.summable]
  refine tsum_congr fun ν => ?_
  rw [hscal ν]; ring

end ChargesM

/-! ### Library part PH: the output coordinate as the sum of the charge terms, with a margin -/

section ChargesMargin

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The fiber series at a scalar detuning of the margin disk. -/
private theorem ftFib_dataM {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) (hβ : ‖x.2.1‖ < m / 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hkM : k ≤ M) :
    Summable (fun μ => ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ) ∧
      ∑' μ, ‖(Φ.chart Nc M hN hM).fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ ≤ ftKfibM Φ M hM x.1 m := by
  obtain ⟨-, h2, -⟩ := ftFiberSub_dataM Φ hN hM hx hm0 hm1 hm hk1 hkM
  have := h2 x.2.1 (mem_ball_zero_iff.mpr hβ)
  simpa using this

include h in
/-- The charge terms of the presentations along the path: the fiber series at the output layers times the `j`-th
power of the linear flow of the input coordinate. -/
private theorem ftChargeAt_eqM {c L : ℂ} {pt : MixedCoefficientPoint S}
    (hx₀ : ((c, 0, pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |c.im|) (hβm : Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ m)
    {s : ℝ} (hs : 0 ≤ s) (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (hsL : s ≤ L.re)
    (hη : ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hv : ‖pt.2.2.1‖ < 4 * Φ.stateRadius) (hL : 0 ≤ L.re)
    {j : ℕ} (hjM : j ≤ M) :
    ftChargeAt Φ Nc hN j c L pt =
      (∑' μ, ftTd Φ (Φ.chart Nc M hN hM) (c, ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt), pt.2.2.2)
          1 j μ * fastMonomial (ftW S L L pt) μ) *
        (Complex.exp ((-c + ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt)) * L) *
          ftPhi (Φ.chart Nc M hN hM) (c, ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt), pt.2.2.2)
            (ftW S L 0 pt) pt.2.2.1) ^ j := by
  set χ := Φ.chart Nc M hN hM with hχ
  set x₀ : MixedChartParameter S := (c, 0, pt.2.2.2) with hx₀def
  set β := ftBetaE χ x₀ (ftW S L 0 pt) with hβ
  set x : MixedChartParameter S := (c, β, pt.2.2.2) with hxdef
  have hamp := Φ.amplitude_positive
  have hw0 : ‖ftW S L 0 pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h L 0 pt (by simp) (by simpa using hL)).trans hpt
  have hwL : ‖ftW S L L pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h L L pt hL (by simp)).trans hpt
  have hβs : ‖β‖ ≤ 1 / 4 * Real.exp (-((fastOmega S : ℝ) * L.re)) :=
    ftBeta_path_small h Φ hN hM hx₀ (θ := 0) (by simp) (by simpa using hL) hpt
  have hβm2 : ‖β‖ < m / 2 := by linarith
  have hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    ftDomain_of_margin hx₀ hm0 hm1 hm hβm2
  have hLs0 : 0 ≤ (L - (s : ℂ)).re := by simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hwL' : ‖ftW S (L - (s : ℂ)) (L - (s : ℂ)) pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h _ _ pt hLs0 (by simp)).trans hpt
  have hw0' : ‖ftW S (L - (s : ℂ)) 0 pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h _ _ pt (by simp) (by simpa using hLs0)).trans hpt
  have hshL := ftW_shiftL S L L pt s
  have hsh0 := ftW_shift S L 0 pt s
  -- the chart of the fiber order of `j`
  have hM' : 1 ≤ fastFiberOrder (j : ℝ) := le_max_right _ _
  by_cases hj0 : j = 0
  · -- the graph term
    subst hj0
    have hMM : fastFiberOrder ((0 : ℕ) : ℝ) ≤ M := by
      unfold fastFiberOrder; simp only [Nat.cast_zero, Nat.ceil_zero]; omega
    obtain ⟨hg, -⟩ := ftChart_agree Φ hN hM hM' hMM hx₀
    unfold ftChargeAt fastChargeTerm
    simp only [if_true, pow_zero, mul_one]
    rw [ftLayerEval_out h]
    congr 1
    funext μ
    simp only [ftTd, if_true]
    congr 1
    rw [hg μ]
    exact ((χ.scalar_independent μ c 0 β pt.2.2.2 0 hx₀ hx (by simpa using Φ.state_positive)).1)
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  have hM'j : fastFiberOrder (j : ℝ) = j := ftFiberOrder_nat hj1
  have hMM : fastFiberOrder (j : ℝ) ≤ M := by rw [hM'j]; exact hjM
  have hjj : j ≤ fastFiberOrder (j : ℝ) := by rw [hM'j]
  obtain ⟨-, hb, -, -, hfib⟩ := ftChart_agree Φ hN hM hM' hMM hx₀
  obtain ⟨-, -, -, -, hfibx⟩ := ftChart_agree Φ hN hM hM' hMM hx
  have hx₀' := ftDomain_mono hMM hx₀
  have hβ' : ∀ θ, ftBetaE (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM') x₀ (ftW S L θ pt) = β := by
    intro θ
    rw [ftBetaE_path_const Φ (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM') x₀ L θ 0 pt, hβ]
    unfold ftBetaE
    congr 1; funext μ; rw [hb μ]
  -- the three factors
  have hD : ftDamp S L * fastBetaQuotient S (fun μ => (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').beta μ x₀) (fastAmplitudes pt) (ftDamp S L) = β := by
    rw [ftBetaQuotient_path h _ (fun μ hμ => ⟨fun hz => hμ ((Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').beta_support μ x₀ (Or.inr (Or.inr hz))),
      by_contra fun hne => hμ ((Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').beta_support μ x₀ (Or.inl hne))⟩)]
    exact hβ' 0
  have hFs : fastLayerEval S false (fun μ => mixedDetuningSubstitution S ((Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').fiber j) (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').beta x₀ μ)
      (fastAmplitudes pt) (ftDamp S L) = ∑' μ, χ.fiber j μ x * fastMonomial (ftW S L L pt) μ := by
    rw [ftLayerEval_out h]
    have hev := ftFiberSubG_eval Φ hN hM' hx₀' hm0 hm1 hm (d := ftDsL S s) (ftDsL_le_one h hs)
      (fun ν hν hb => (ftDsL_balanced h hs hν hb).trans hsm) hj1 hjj hwL'
    rw [← hshL] at hev
    rw [hev.tsum_eq, hβ' L]
    congr 1; funext ν; rw [hfibx j hj1 hjj ν]
  have hPin : fastLayerEval S true (fun μ => mixedInputDetuningSubstitution S (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').inputLog (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').inputConstant (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').beta x₀
      pt.2.2.1 μ) (fastAmplitudes pt) (ftDamp S L) = ftPhi χ x (ftW S L 0 pt) pt.2.2.1 := by
    rw [ftLayerEval_in h]
    have hev := ftPhiSubG_eval h Φ hN hM' hx₀' hη hm0 hm1 hm (d := ftDs S s) (ftDs_le_one h hs)
      (fun ν hν hb => (ftDs_balanced h hs hν hb).trans hsm) hv hw0'
    rw [← hsh0] at hev
    rw [hev.tsum_eq, hβ' 0]
    exact ftChart_agree_phi Φ hN hM hM' hMM hx hv _
  unfold ftChargeAt fastChargeTerm
  simp only [hj0, if_false]
  rw [hFs, hPin]
  have hexp : Complex.exp (-((j : ℂ) * (c * L))) *
      Complex.exp ((j : ℂ) * fastBetaQuotient S (fun μ => (Φ.chart Nc (fastFiberOrder (j : ℝ)) hN hM').beta μ x₀) (fastAmplitudes pt) (ftDamp S L) *
        (L * ftDamp S L)) = Complex.exp ((-c + β) * L) ^ j := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← hD]
    congr 1; ring
  have htd : (∑' μ, ftTd Φ χ x 1 j μ * fastMonomial (ftW S L L pt) μ) =
      ∑' μ, χ.fiber j μ x * fastMonomial (ftW S L L pt) μ := by
    congr 1; funext μ; simp [ftTd, hj0]
  rw [htd, mul_pow, ← hexp]
  ring

include h in
/-- The output coordinate at the end of the path is the sum of the charge terms up to the comparison order. -/
private theorem ftTout_eq_chargesM {c L : ℂ} {pt : MixedCoefficientPoint S}
    (hx₀ : ((c, 0, pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |c.im|) (hβm : Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ m)
    {s : ℝ} (hs : 0 ≤ s) (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (hsL : s ≤ L.re)
    (hη : ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hv : ‖pt.2.2.1‖ < 4 * Φ.stateRadius) (hL : 0 ≤ L.re)
    {κ : ℂ} (hκ : κ ≠ 0) :
    ftTout (Φ.chart Nc M hN hM)
        (c, ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt), pt.2.2.2) κ
        (Fin.snoc (ftW S L L pt)
          (Complex.exp ((-c + ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt)) * L) *
            ftPhi (Φ.chart Nc M hN hM) (c, ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt), pt.2.2.2)
              (ftW S L 0 pt) pt.2.2.1 / κ)) =
      ∑ j ∈ Finset.range (M + 1), ftChargeAt Φ Nc hN j c L pt := by
  set χ := Φ.chart Nc M hN hM with hχ
  set β := ftBetaE χ (c, 0, pt.2.2.2) (ftW S L 0 pt) with hβ
  set x : MixedChartParameter S := (c, β, pt.2.2.2) with hxdef
  set U := Complex.exp ((-c + β) * L) * ftPhi χ x (ftW S L 0 pt) pt.2.2.1 with hU
  have hamp := Φ.amplitude_positive
  have hwL : ‖ftW S L L pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h L L pt hL (by simp)).trans hpt
  have hβs : ‖β‖ ≤ 1 / 4 * Real.exp (-((fastOmega S : ℝ) * L.re)) :=
    ftBeta_path_small h Φ hN hM hx₀ (θ := 0) (by simp) (by simpa using hL) hpt
  have hβm2 : ‖β‖ < m / 2 := by linarith
  have hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    ftDomain_of_margin hx₀ hm0 hm1 hm hβm2
  have hfib : ∀ k, 1 ≤ k → k ≤ M →
      Summable (fun μ => ‖χ.fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    fun k hk1 hkM => (ftFib_dataM Φ hN hM hx hm0 hm1 hm hβm2 hk1 hkM).1
  have hinit : (fun i => (Fin.snoc (ftW S L L pt) (U / κ) : ComplexSpace (S.left.count + S.right.count + 1))
      (Fin.castAdd 1 i)) = ftW S L L pt := ftT_snoc_init _ _
  have hsF := hasSum_fiberSeries (ftTd Φ χ x κ) M (Fin.snoc (ftW S L L pt) (U / κ)) (fun k hk => by
    rw [hinit]; exact ftT_series_summable hamp.le _ (ftTd_summable Φ hN hM hx hfib κ hk) (by linarith))
  unfold ftTout
  simp_rw [ftTau_eq Φ χ x κ]
  rw [hsF.tsum_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ftChargeAt_eqM h Φ hN hM hx₀ hm0 hm1 hm hβm hs hsm hsL hη hpt hv hL hjM, hinit]
  have hlast : (Fin.snoc (ftW S L L pt) (U / κ) : ComplexSpace (S.left.count + S.right.count + 1)) (Fin.last _) =
      U / κ := Fin.snoc_last (α := fun _ => ℂ) _ _
  rw [hlast]
  have htd : (∑' μ, ftTd Φ χ x κ j μ * fastMonomial (ftW S L L pt) μ) =
      κ ^ j * ∑' μ, ftTd Φ χ x 1 j μ * fastMonomial (ftW S L L pt) μ := by
    rw [← tsum_mul_left]
    congr 1; funext μ
    by_cases hj0 : j = 0
    · simp [ftTd, hj0]
    · simp only [ftTd, hj0, if_false, one_pow, one_mul]; ring
  rw [htd, div_pow]
  field_simp
  rfl

include h in
/-- The charge terms above zero are bounded by the meromorphic constant times the power of the fiber value. -/
private theorem ftChargeAt_norm_leM {c L : ℂ} {pt : MixedCoefficientPoint S}
    (hx₀ : ((c, 0, pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |c.im|) (hβm : Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ m)
    {s : ℝ} (hs : 0 ≤ s) (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) (hsL : s ≤ L.re)
    (hη : ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius)
    (hpt : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hv : ‖pt.2.2.1‖ < 4 * Φ.stateRadius) (hL : 0 ≤ L.re)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    ‖ftChargeAt Φ Nc hN j c L pt‖ ≤ ftKfibM Φ M hM c m *
      ‖Complex.exp ((-c + ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt)) * L) *
        ftPhi (Φ.chart Nc M hN hM) (c, ftBetaE (Φ.chart Nc M hN hM) (c, 0, pt.2.2.2) (ftW S L 0 pt), pt.2.2.2)
          (ftW S L 0 pt) pt.2.2.1‖ ^ j := by
  set χ := Φ.chart Nc M hN hM with hχ
  set β := ftBetaE χ (c, 0, pt.2.2.2) (ftW S L 0 pt) with hβ
  set x : MixedChartParameter S := (c, β, pt.2.2.2) with hxdef
  have hamp := Φ.amplitude_positive
  have hwL : ‖ftW S L L pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h L L pt hL (by simp)).trans hpt
  have hβs : ‖β‖ ≤ 1 / 4 * Real.exp (-((fastOmega S : ℝ) * L.re)) :=
    ftBeta_path_small h Φ hN hM hx₀ (θ := 0) (by simp) (by simpa using hL) hpt
  have hβm2 : ‖β‖ < m / 2 := by linarith
  have hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    ftDomain_of_margin hx₀ hm0 hm1 hm hβm2
  obtain ⟨hsum, hle⟩ := ftFib_dataM Φ hN hM hx hm0 hm1 hm hβm2 hj1 hjM
  rw [ftChargeAt_eqM h Φ hN hM hx₀ hm0 hm1 hm hβm hs hsm hsL hη hpt hv hL hjM, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hj0 : j ≠ 0 := by omega
  have e : (fun μ => ftTd Φ χ x 1 j μ * fastMonomial (ftW S L L pt) μ) =
      fun μ => χ.fiber j μ x * fastMonomial (ftW S L L pt) μ := by
    funext μ; simp [ftTd, hj0]
  rw [e]
  exact (ftT_tsum_norm_le hamp.le _ hsum (by linarith)).trans hle

end ChargesMargin

/-! ### Library part PI: sizes of the output coordinates with a margin -/

section CoreSizesM

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S) {Nc M : ℕ} (hN : 1 ≤ Nc) (hM : 1 ≤ M)

/-- The size of the output coordinate when the fiber scale is small. -/
private theorem ftTbound_leM {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) (hβ : ‖x.2.1‖ < m / 2) {κ : ℂ} {t : ℝ} (ht1 : t ≤ 1) (hκt : ‖κ‖ * Φ.amplitude ≤ t) :
    ftTbound Φ (Φ.chart Nc M hN hM) x κ ≤ Φ.stateRadius / 16 + M * t * ftKfibM Φ M hM x.1 m := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hfib : ∀ k, 1 ≤ k → k ≤ M → Summable (fun μ => ‖χ.fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    fun k hk1 hkM => (ftFib_dataM Φ hN hM hx hm0 hm1 hm hβ hk1 hkM).1
  unfold ftTbound
  simp_rw [ftTau_eq Φ χ x κ]
  rw [ftT_tsum_fiber_eq M (ftTd Φ χ x κ) (fun m hm => ftTd_summable Φ hN hM hx hfib κ hm),
    Finset.sum_range_succ']
  have h0 : (∑' μ, ‖ftTd Φ χ x κ 0 μ‖ * Φ.amplitude ^ additiveFastDegree μ) * Φ.amplitude ^ 0 ≤
      Φ.stateRadius / 16 := by
    simp only [ftTd, if_true, pow_zero, mul_one]
    exact (ftGraph_tsum_le Φ χ hx hamp.le (by linarith)).2
  have hk : ∀ k ∈ Finset.range M, (∑' μ, ‖ftTd Φ χ x κ (k + 1) μ‖ * Φ.amplitude ^ additiveFastDegree μ) *
      Φ.amplitude ^ (k + 1) ≤ t * ftKfibM Φ M hM x.1 m := by
    intro k hk
    have hkM : k + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    obtain ⟨hs, hle⟩ := ftFib_dataM Φ hN hM hx hm0 hm1 hm hβ (Nat.succ_pos k) hkM
    have e : (fun μ => ‖ftTd Φ χ x κ (k + 1) μ‖ * Φ.amplitude ^ additiveFastDegree μ) =
        fun μ => ‖κ‖ ^ (k + 1) * (‖χ.fiber (k + 1) μ x‖ * Φ.amplitude ^ additiveFastDegree μ) := by
      funext μ; simp only [ftTd, Nat.succ_ne_zero, if_false, norm_mul, norm_pow]; ring
    rw [e, tsum_mul_left]
    have hK := ftKfibM_nonneg Φ hM x.1 hm0
    calc ‖κ‖ ^ (k + 1) * (∑' μ, ‖χ.fiber (k + 1) μ x‖ * Φ.amplitude ^ additiveFastDegree μ) *
          Φ.amplitude ^ (k + 1) = (‖κ‖ * Φ.amplitude) ^ (k + 1) *
          (∑' μ, ‖χ.fiber (k + 1) μ x‖ * Φ.amplitude ^ additiveFastDegree μ) := by rw [mul_pow]; ring
      _ ≤ t * ftKfibM Φ M hM x.1 m :=
          mul_le_mul (ftT_pow_le_of_le_one (by positivity) hκt ht1 k) hle (tsum_nonneg fun _ => by positivity)
            ((by positivity : (0 : ℝ) ≤ ‖κ‖ * Φ.amplitude).trans hκt)
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

include h in
/-- The size of the output coordinate with substituted fibers when the fiber scale is small. -/
private theorem ftTsubBoundD_le {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hm : m ≤ |x.1.im|) {s : ℝ} (hs : 0 ≤ s)
    (hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m) {κ : ℂ} {t : ℝ} (ht1 : t ≤ 1) (hκt : ‖κ‖ * Φ.amplitude ≤ t) :
    ftTsubBoundD Φ (Φ.chart Nc M hN hM) x κ (ftDs S s) ≤
      Φ.stateRadius / 16 + M * t * (ftKfibM Φ M hM x.1 m * ftCg34 S * ftCg56 S) := by
  set χ := Φ.chart Nc M hN hM with hχ
  have hamp := Φ.amplitude_positive
  have hρ0 : (0 : ℝ) ≤ 5 * Φ.amplitude / 8 := by positivity
  unfold ftTsubBoundD
  simp_rw [ftTauSubD_eq Φ χ x κ (ftDs S s)]
  rw [ftT_tsum_fiber_eq M (ftTdSubD Φ χ x κ (ftDs S s)) (fun m' hm' => ftTdSubD_summable h Φ hN hM hx hm0 hm1 hm hs hsm κ hm'),
    Finset.sum_range_succ']
  have h0 : (∑' μ, ‖ftTdSubD Φ χ x κ (ftDs S s) 0 μ‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) *
      (5 * Φ.amplitude / 8) ^ 0 ≤ Φ.stateRadius / 16 := by
    simp only [ftTdSubD, ftTdSub, if_true, pow_zero, mul_one]
    obtain ⟨hgs, hgl⟩ := ftGraph_tsum_le Φ χ hx hρ0 (by linarith)
    have hle : ∀ μ, ‖fastMonomial (ftDs S s) μ * χ.graph μ x‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree μ ≤
        ‖χ.graph μ x‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree μ := fun μ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ftDs_le_one h hs μ)) (by positivity)
    exact (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => by positivity) hle hgs) hgs).trans hgl
  have hK := ftKfibM_nonneg Φ hM x.1 hm0
  have hC34 := ftCg34_nonneg S
  have hC56 := ftCg56_nonneg S
  have hk : ∀ k ∈ Finset.range M, (∑' μ, ‖ftTdSubD Φ χ x κ (ftDs S s) (k + 1) μ‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) *
      (5 * Φ.amplitude / 8) ^ (k + 1) ≤ t * (ftKfibM Φ M hM x.1 m * ftCg34 S * ftCg56 S) := by
    intro k hk
    have hkM : k + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hb := ftFsD_bound h Φ hN hM hx hm0 hm1 hm hs hsm (Nat.succ_pos k) hkM
    have hpt : ∀ μ, ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ *
        (5 * Φ.amplitude / 8) ^ additiveFastDegree μ ≤
        ftKfibM Φ M hM x.1 m * ftCg34 S * (5 / 6 : ℝ) ^ additiveFastDegree μ := by
      intro μ
      calc ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree μ
          ≤ ftKfibM Φ M hM x.1 m * ftCg34 S * ((3 * Φ.amplitude / 4)⁻¹) ^ additiveFastDegree μ *
            (5 * Φ.amplitude / 8) ^ additiveFastDegree μ := by gcongr; exact hb μ
        _ = _ := by
            have e : (5 * Φ.amplitude / 8) ^ additiveFastDegree μ = (5 / 6) ^ additiveFastDegree μ *
                (3 * Φ.amplitude / 4) ^ additiveFastDegree μ := by rw [← mul_pow]; congr 1; ring
            have hp : (3 * Φ.amplitude / 4) ^ additiveFastDegree μ ≠ 0 := pow_ne_zero _ (by positivity)
            rw [e, inv_pow]
            field_simp
    have hgeo : Summable (fun μ : MixedFastIndex S => ftKfibM Φ M hM x.1 m * ftCg34 S * (5 / 6 : ℝ) ^ additiveFastDegree μ) :=
      (ftT_summable_geom_deg (by norm_num) (by norm_num)).mul_left _
    have hs : Summable (fun μ => ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ *
        (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) :=
      Summable.of_nonneg_of_le (fun μ => by positivity) hpt hgeo
    have hle : ∑' μ, ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ *
        (5 * Φ.amplitude / 8) ^ additiveFastDegree μ ≤ ftKfibM Φ M hM x.1 m * ftCg34 S * ftCg56 S := by
      refine (Summable.tsum_le_tsum hpt hs hgeo).trans_eq ?_
      rw [tsum_mul_left]; rfl
    have e : (fun μ => ‖ftTdSubD Φ χ x κ (ftDs S s) (k + 1) μ‖ * (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) =
        fun μ => ‖κ‖ ^ (k + 1) * (‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ *
          (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) := by
      funext μ; simp only [ftTdSubD, ftTdSub, Nat.succ_ne_zero, if_false, norm_mul, norm_pow]; ring
    rw [e, tsum_mul_left]
    have hκ5 : ‖κ‖ * (5 * Φ.amplitude / 8) ≤ t := by
      refine le_trans ?_ hκt
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    calc ‖κ‖ ^ (k + 1) * (∑' μ, ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ *
          (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) * (5 * Φ.amplitude / 8) ^ (k + 1) =
        (‖κ‖ * (5 * Φ.amplitude / 8)) ^ (k + 1) * (∑' μ, ‖fastMonomial (ftDs S s) μ * mixedDetuningSubstitution S (χ.fiber (k + 1)) χ.beta x μ‖ *
          (5 * Φ.amplitude / 8) ^ additiveFastDegree μ) := by rw [mul_pow]; ring
      _ ≤ t * (ftKfibM Φ M hM x.1 m * ftCg34 S * ftCg56 S) :=
          mul_le_mul (ftT_pow_le_of_le_one (by positivity) hκ5 ht1 k) hle (tsum_nonneg fun _ => by positivity)
            ((by positivity : (0 : ℝ) ≤ ‖κ‖ * (5 * Φ.amplitude / 8)).trans hκ5)
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

end CoreSizesM

/-! ### Library part PJ: the explicit core with a margin -/

section CoreExplicitR

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S)

/-- Splitting the propagated input constant at an intermediate time. -/
private theorem ftSb_split3 (a U F0 F1 Fθ θ θ₁ : ℂ) :
    Complex.exp (a * θ) * U - Fθ = Complex.exp (a * θ) * (U - F0) +
      Complex.exp (a * (θ - θ₁)) * (Complex.exp (a * θ₁) * F0 - F1) +
      (Complex.exp (a * (θ - θ₁)) * F1 - Fθ) := by
  have e : Complex.exp (a * θ) = Complex.exp (a * (θ - θ₁)) * Complex.exp (a * θ₁) := by
    rw [← Complex.exp_add]; ring_nf
  rw [e]; ring

/-- The fiber constant with a margin `1 / P_L` is polynomial in `P_c P_L`. -/
private theorem ftKfibM_le_poly {Kf0 : ℝ} {pK : ℕ} (hKf0 : 0 ≤ Kf0) {c : ℂ} {PL : ℝ} (hPL : 2 ≤ PL) :
    Kf0 * (1 + ‖c‖ + (1 / PL / 2)⁻¹) ^ pK ≤ Kf0 * 2 ^ pK * ((2 + ‖c‖) * PL) ^ pK := by
  have hc := norm_nonneg c
  have e : (1 / PL / 2)⁻¹ = 2 * PL := by rw [one_div, inv_div, div_inv_eq_mul]
  rw [e, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ _) hKf0
  nlinarith

/-- The resonant remainder after the first side is small once `|L| ≥ 4 A₁`. -/
private theorem ftRes_tail_small {sr Cf Kg A1 PL nL E : ℝ} (hsr : 0 < sr) (hCf : 0 ≤ Cf) (hKg : 0 ≤ Kg)
    (hA1 : A1 = 64 * Cf * Kg / sr) (hnL2 : 2 ≤ nL) (hnLA : 4 * A1 ≤ nL) (hPL : PL = 2 + nL) (hE0 : 0 ≤ E)
    (hE : nL ^ 2 * E ≤ 1) : 2 * PL * Cf * Kg * E ≤ sr / 64 := by
  have hsr' : sr ≠ 0 := hsr.ne'
  have hA1' : 64 * Cf * Kg = A1 * sr := by rw [hA1]; field_simp
  have h1 : 2 * PL * Cf * Kg ≤ nL ^ 2 * sr / 64 := by
    have h2 : 2 * PL ≤ 4 * nL := by rw [hPL]; linarith
    have h3 : 2 * PL * Cf * Kg ≤ 4 * nL * (Cf * Kg) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hCf hKg)
      calc 2 * PL * Cf * Kg = 2 * PL * (Cf * Kg) := by ring
        _ ≤ _ := this
    have h4 : 4 * nL * (Cf * Kg) = nL * (A1 * sr) / 16 := by
      calc 4 * nL * (Cf * Kg) = nL * (64 * Cf * Kg) / 16 := by ring
        _ = _ := by rw [hA1']
    have hn0 : 0 ≤ nL := by linarith
    have h5 : nL * (A1 * sr) ≤ nL * (nL / 4 * sr) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hsr.le) hn0
    calc 2 * PL * Cf * Kg ≤ nL * (A1 * sr) / 16 := by rw [← h4]; exact h3
      _ ≤ nL * (nL / 4 * sr) / 16 := by linarith
      _ = nL ^ 2 * sr / 64 := by ring
  calc 2 * PL * Cf * Kg * E ≤ nL ^ 2 * sr / 64 * E := mul_le_mul_of_nonneg_right h1 hE0
    _ = sr / 64 * (nL ^ 2 * E) := by ring
    _ ≤ sr / 64 * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = sr / 64 := by ring

/-- Algebra of the main error term. -/
private theorem ftBody_le {CA P Pc PL E q R B e : ℝ} (hCA : 0 ≤ CA) (hP : P = Pc * PL) (h1 : Pc * (PL * E) ≤ R * e)
    (h2 : P * q ≤ B * R * e) : CA * P * (E + q) ≤ CA * (1 + B) * R * e := by
  subst hP
  have h3 : CA * (Pc * PL) * (E + q) = CA * (Pc * (PL * E) + Pc * PL * q) := by ring
  rw [h3]
  calc CA * (Pc * (PL * E) + Pc * PL * q) ≤ CA * (R * e + B * R * e) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCA
    _ = CA * (1 + B) * R * e := by ring

/-- Algebra of the Taylor error term. -/
private theorem ftMulBound {P q C A X Y R : ℝ} (hP : 0 ≤ P) (hq : q ≤ C * A * X) (hXY : X ≤ Y) (hCA : 0 ≤ C * (P * A))
    (hPA : P * A = R) : P * q ≤ C * R * Y := by
  calc P * q ≤ P * (C * A * X) := mul_le_mul_of_nonneg_left hq hP
    _ = C * (P * A) * X := by ring
    _ ≤ C * (P * A) * Y := mul_le_mul_of_nonneg_left hXY hCA
    _ = C * R * Y := by rw [hPA]

/-- Algebra of a charge term above the depth. -/
private theorem ftTailAlg {K P C L e R : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (he : 0 ≤ e) (h : P * L ≤ R) :
    K * P * (C * L * e) ≤ K * C * R * e := by
  calc K * P * (C * L * e) = K * C * (P * L) * e := by ring
    _ ≤ K * C * R * e := by gcongr

/-- The final assembly of the two error terms. -/
private theorem ftFinal {a b A1 A2 R e E' : ℝ} (ha : a ≤ A1 * R * e) (hb : b ≤ A2 * R * e) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hR : R * e ≤ E') : a + b ≤ (A1 + A2) * E' := by
  have h1 : A1 * R * e ≤ A1 * E' := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR hA1
  have h2 : A2 * R * e ≤ A2 * E' := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR hA2
  linarith

private theorem ftCt_identity {sr A Q : ℝ} (hsr : sr ≠ 0) : sr * ((1 + A / sr) * Q) = sr * Q + A * Q := by
  field_simp

set_option maxHeartbeats 40000000 in
include h in
/-- The transition with explicit constants along a symmetric three-sided path, with a polynomial pole margin
(`lem:mixed-fast-transition`, `08-mixed.tex:931–1006`; the margin `𝒫 = K₀(1 + |Im c|⁻¹)` of `08-mixed.tex:941–948`):
for a fixed depth `N` and slack `δ`, with the comparison order `M = 3⌈N⌉ + 3`, the endpoint is within
`K e^{-(N - δ) Re W}` of the charge terms below `N`, `W = c L`, as soon as `1 ≤ (2 + |L|) |Im c|`, `|c|` is large,
`Re L / log |L|`, `Re W / log |c|` and `Re W / log |L|` are large, and the cutoff pays the depth. -/
private theorem ftCore_symR (N δ : ℝ) (hN0 : 0 < N) (hδ : 0 < δ) :
    ∃ K₀ K : ℝ, 6 ≤ K₀ ∧ 0 ≤ K ∧ ∀ (Nc : ℕ) (hN : 1 ≤ Nc) (c L θ₁ : ℂ) (pt : MixedCoefficientPoint S)
      (ζ₀ ζ₁ ζ₂ : ℝ → ℂ),
      ((c, 0, pt.2.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S Nc (3 * ⌈N⌉₊ + 3) (4 * Φ.parameterRadius) →
      1 ≤ (2 + ‖L‖) * |c.im| → K₀ ≤ ‖c‖ → ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius →
      ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 → ‖pt.2.2.1‖ ≤ Φ.stateRadius →
      FtSegment S L c pt 0 θ₁ ζ₀ → FtSegment S L c pt θ₁ (L - θ₁) ζ₁ → FtSegment S L c pt (L - θ₁) L ζ₂ →
      ζ₀ 0 = pt.2.2.1 → ζ₁ 0 = ζ₀ 1 → ζ₂ 0 = ζ₁ 1 →
      0 ≤ θ₁.re → θ₁.re ≤ L.re / 4 → ‖θ₁‖ ≤ ‖L‖ → ‖θ₁‖ ≤ 19 * θ₁.re → 0 ≤ (c * θ₁).re →
      0 ≤ (c * (L - 2 * θ₁)).re →
      ‖L‖ * Real.exp (-(S.fastLower * θ₁.re)) ≤ 1 →
      (∫ τ in (0 : ℝ)..1, ‖θ₁‖ * (Real.exp (-(S.fastLower * ((L - θ₁) + (τ : ℂ) * θ₁).re)) +
          Real.exp (-(S.fastLower * (L - ((L - θ₁) + (τ : ℂ) * θ₁)).re)))) ≤ 64 / S.fastLower →
      K₀ * Real.log (2 + ‖L‖) ≤ L.re → K₀ * Real.log (2 + ‖c‖) ≤ (c * L).re →
      K₀ * Real.log (2 + ‖L‖) ≤ (c * L).re → N * (c * L).re ≤ Nc * L.re / 8 →
      ‖ζ₂ 1 - ∑ j ∈ Finset.range ⌈N⌉₊, ftChargeAt Φ Nc hN j c L pt‖ ≤
        K * Real.exp (-((N - δ) * (c * L).re)) := by
  classical
  set n₀ := ⌈N⌉₊ with hn₀
  set M := 3 * n₀ + 3 with hMdef
  have hM : 1 ≤ M := by omega
  have hn₀1 : 1 ≤ n₀ := Nat.ceil_pos.mpr hN0
  have hNn₀ : N ≤ n₀ := Nat.le_ceil N
  have hn₀M : n₀ ≤ M + 1 := by omega
  have hMN : (N + 2) ≤ ((M + 1 : ℕ) : ℝ) / 2 := by
    have : ((M + 1 : ℕ) : ℝ) = 3 * n₀ + 4 := by rw [hMdef]; push_cast; ring
    rw [this]; linarith
  -- the constants
  have hamp := Φ.amplitude_positive
  have hsr := Φ.state_positive
  have hsr' : Φ.stateRadius ≠ 0 := hsr.ne'
  have hsR := S.stateRadius_positive
  have hρp := S.profileRadius_positive
  have hB := S.field.bound_positive
  have hf := S.fastLower_positive
  have hω := fastOmega_pos S
  set sr := Φ.stateRadius with hsrdef
  set Kf0 := (Φ.meromorphic_bounds M hM).choose with hKf0def
  set pK := (Φ.meromorphic_bounds M hM).choose_spec.choose with hpKdef
  have hKf0 : 0 < Kf0 := (Φ.meromorphic_bounds M hM).choose_spec.choose_spec.1
  set Kf2 := Kf0 * 2 ^ pK with hKf2
  have hKf2pos : 0 < Kf2 := by positivity
  have hKfibM : ∀ (c : ℂ) (m : ℝ), ftKfibM Φ M hM c m = Kf0 * (1 + ‖c‖ + (m / 2)⁻¹) ^ pK := fun c m => rfl
  have hCf0 := ftCf_nonneg S
  have hKg0 := ftKgeo_nonneg S
  set C3456 := ftCg34 S * ftCg56 S with hC3456
  have hC3456_0 : 0 ≤ C3456 := mul_nonneg (ftCg34_nonneg S) (ftCg56_nonneg S)
  set Ct := 1 + 32 * M * (1 + Kf2 * (1 + C3456)) / sr with hCt
  have hCt1 : 1 ≤ Ct := by
    have : 0 ≤ 32 * M * (1 + Kf2 * (1 + C3456)) / sr := by positivity
    linarith
  set Cu := sr + 2 * ftCf S * ftKgeo S with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  set Cq := 3 * Cu * Ct with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  set Kin := ftKin S sr with hKin
  have hKin0 : 0 ≤ Kin := ftKin_nonneg S hsr
  set G := 4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) with hG
  have hG0 : 0 ≤ G := by positivity
  set g := Real.exp (G * (4 + 64 / S.fastLower)) with hg
  have hCg38 : 0 ≤ ftCg38 S := tsum_nonneg fun _ => by positivity
  have hCg89 : 0 ≤ ftCg89 S := tsum_nonneg fun _ => by positivity
  have hCgeo : 0 ≤ ftCgeo S := tsum_nonneg fun _ => by positivity
  set CH := (2 * ftCf S * ftCg34 S + 4 * sr * Real.exp (1 / 16)) * ftCg38 S + 1 with hCH
  have hCH0 : 0 ≤ CH := by have := ftCg34_nonneg S; positivity
  set CQ := (24 * ftLamBound S + 74) * sr + S.field.bound with hCQ
  have hlamB := ftLamBound_nonneg S
  have hCQ0 : 0 ≤ CQ := by positivity
  set CA := ((8 / 7 * (12 * Kin + 2 * CH * ftCg89 S) + 2 * CQ * ftCgeo S) * g + 2 * CQ * ftCgeo S) * g with hCA
  have hCA0 : 0 ≤ CA := by positivity
  set CU := 2 * Cu + 1 with hCUdef
  have hCU1 : 1 ≤ CU := by linarith
  set Q : ℕ := (pK + 1) * (M + 1) + 1 with hQ
  have hQ1 : 1 ≤ Q := by omega
  have hpKQ : pK + M ≤ Q := by rw [hQ]; linarith [Nat.zero_le (pK * M)]
  set K := CA * (1 + Cq ^ (M + 1)) + (M + 1) * Kf2 * CU ^ M with hK
  have hK0 : 0 ≤ K := by positivity
  set A1 := 64 * ftCf S * ftKgeo S / sr with hA1
  have hA1nn : 0 ≤ A1 := by positivity
  set D₀ := 1 + A1 with hD₀
  have hD₀0 : 0 < D₀ := by linarith
  have hlog1 : 0 ≤ Real.log (128 * Kin / sr + 1) := Real.log_nonneg (by
    have : 0 ≤ 128 * Kin / sr := by positivity
    linarith)
  have hlog2 : 0 ≤ Real.log (Cq + 1) := Real.log_nonneg (by linarith)
  set K₀ := 12 + 42 * A1 + 4 * S.fastLower + 8 / (fastOmega S : ℝ) + 2 / S.fastLower +
    16 * Real.log (128 * Kin / sr + 1) + 8 * (pK + 1) + 8 * Real.log (Cq + 1) + 2 * (Q : ℝ) / δ with hK₀
  have hω8 : 0 ≤ 8 / (fastOmega S : ℝ) := by positivity
  have hf2 : 0 ≤ 2 / S.fastLower := by positivity
  have hpK0 : (0 : ℝ) ≤ 8 * ((pK : ℝ) + 1) := by positivity
  have hQδ : 0 ≤ 2 * (Q : ℝ) / δ := by positivity
  have hf4 : 0 ≤ 4 * S.fastLower := by positivity
  refine ⟨K₀, K, by linarith, hK0, ?_⟩
  intro Nc hN c L θ₁ pt ζ₀ ζ₁ ζ₂ hx₀ hImc hcK hη hpt hv hs₀ hs₁ hs₂ hz hj₁ hj₂ hθ0 hθ1 hθn hθ19 hm₀ hm₁ hI₁'
    hI₂' hLlog hWc hWL hdepth
  set χ := Φ.chart Nc M hN hM with hχ
  set x₀ : MixedChartParameter S := (c, 0, pt.2.2.2) with hx₀def
  set β := ftBetaE χ x₀ (ftW S L 0 pt) with hβdef
  set x : MixedChartParameter S := (c, β, pt.2.2.2) with hxdef
  set Pc : ℝ := 2 + ‖c‖ with hPc
  set PL : ℝ := 2 + ‖L‖ with hPL
  have hPc2 : 2 ≤ Pc := by have := norm_nonneg c; linarith
  have hPL2 : 2 ≤ PL := by have := norm_nonneg L; linarith
  have hPc0 : 0 < Pc := by linarith
  have hPL0 : 0 < PL := by linarith
  set P : ℝ := Pc * PL with hPdef
  have hP0 : 0 < P := by positivity
  have hPLP : PL ≤ P := le_mul_of_one_le_left hPL0.le (by linarith)
  have hPcP : Pc ≤ P := le_mul_of_one_le_right hPc0.le (by linarith)
  have hP1 : 1 ≤ P := by linarith
  have hlPc : 1 / 2 ≤ Real.log Pc := ftLog_ge_half hPc2
  have hlPL : 1 / 2 ≤ Real.log PL := ftLog_ge_half hPL2
  have hK₀6 : 6 ≤ K₀ := by linarith
  have hK₀0 : 0 ≤ K₀ := by linarith
  have hReL : K₀ / 2 ≤ L.re := by
    have := mul_le_mul_of_nonneg_left hlPL hK₀0; linarith
  have hReW : K₀ / 2 ≤ (c * L).re := by
    have := mul_le_mul_of_nonneg_left hlPc hK₀0; linarith
  have hL0 : 0 ≤ L.re := by linarith
  have hW0 : 0 ≤ (c * L).re := by linarith
  have hK₀ω : 8 / (fastOmega S : ℝ) ≤ K₀ := by linarith
  have hK₀f : 2 / S.fastLower ≤ K₀ := by linarith
  have hK₀l1 : 16 * Real.log (128 * Kin / sr + 1) ≤ K₀ := by linarith
  have hK₀p : 8 * ((pK : ℝ) + 1) ≤ K₀ := by linarith
  have hK₀q : 8 * Real.log (Cq + 1) ≤ K₀ := by linarith
  have hK₀Q : 2 * (Q : ℝ) / δ ≤ K₀ := by linarith
  have hlogPL0 : 0 ≤ Real.log PL := by linarith
  have hlogPc0 : 0 ≤ Real.log Pc := by linarith
  have hlogP : Real.log P = Real.log Pc + Real.log PL := Real.log_mul hPc0.ne' hPL0.ne'
  have hlogP0 : 0 ≤ Real.log P := by rw [hlogP]; linarith
  have hK₀P : K₀ * Real.log P ≤ 2 * (c * L).re := by rw [hlogP, mul_add]; linarith
  -- the norm of `L` and of `c`
  have hnL : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hnL2 : 2 ≤ ‖L‖ := by linarith
  have hnLA : 4 * A1 ≤ ‖L‖ := by linarith
  have hcD : 4 * D₀ + 4 ≤ ‖c‖ := by linarith
  have hcA : 38 * A1 ≤ ‖c‖ := by linarith
  have hcf : 4 * S.fastLower ≤ ‖c‖ := by linarith
  -- powers of the logarithmic sizes
  have hPL_L4 : PL ≤ Real.exp (L.re / 4) := by
    have h4 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K₀ by linarith) hlogPL0
    have := ftPow_le_exp hPL0 1 (R := L.re / 4) (by push_cast; linarith)
    simpa using this
  have hPL_ω : PL ^ 8 ≤ Real.exp ((fastOmega S : ℝ) * L.re) := by
    refine ftPow_le_exp hPL0 8 ?_
    have h8 : 8 ≤ K₀ * (fastOmega S : ℝ) := by rwa [div_le_iff₀ hω] at hK₀ω
    have h1 := mul_le_mul_of_nonneg_right h8 hlogPL0
    have h2 := mul_le_mul_of_nonneg_left hLlog hω.le
    push_cast
    calc (8 : ℝ) * Real.log PL ≤ K₀ * (fastOmega S : ℝ) * Real.log PL := h1
      _ = (fastOmega S : ℝ) * (K₀ * Real.log PL) := by ring
      _ ≤ _ := h2
  have hPL_f : PL ≤ Real.exp (S.fastLower * L.re / 2) := by
    have h2 : 2 ≤ K₀ * S.fastLower := by rwa [div_le_iff₀ hf] at hK₀f
    have h1 := mul_le_mul_of_nonneg_right h2 hlogPL0
    have h3 := mul_le_mul_of_nonneg_left hLlog hf.le
    have := ftPow_le_exp hPL0 1 (R := S.fastLower * L.re / 2) (by
      push_cast
      calc (1 : ℝ) * Real.log PL = 2 * Real.log PL / 2 := by ring
        _ ≤ K₀ * S.fastLower * Real.log PL / 2 := by linarith
        _ = S.fastLower * (K₀ * Real.log PL) / 2 := by ring
        _ ≤ _ := by linarith)
    simpa using this
  have hPL_W : PL ≤ Real.exp ((c * L).re) := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K₀ by linarith) hlogPL0
    have := ftPow_le_exp hPL0 1 (R := (c * L).re) (by push_cast; linarith)
    simpa using this
  have hP_p : P ^ (pK + 1) ≤ Real.exp ((c * L).re / 4) := by
    refine ftPow_le_exp hP0 (pK + 1) ?_
    have h1 := mul_le_mul_of_nonneg_right hK₀p hlogP0
    push_cast
    linarith
  have hP_Q : P ^ Q ≤ Real.exp (δ * (c * L).re) := by
    refine ftPow_le_exp hP0 Q ?_
    have hQ' : 2 * (Q : ℝ) ≤ δ * K₀ := by rw [div_le_iff₀ hδ] at hK₀Q; linarith
    have h1 := mul_le_mul_of_nonneg_right hQ' hlogP0
    have h2 := mul_le_mul_of_nonneg_left hK₀P hδ.le
    linarith
  have hCq_W : Cq ≤ Real.exp ((c * L).re / 4) := by
    have h1 : Cq + 1 ≤ Real.exp ((c * L).re / 4) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < Cq + 1)]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hKin_L : 128 * Kin ≤ sr * Real.exp (L.re / 8) := by
    have h1 : 128 * Kin / sr + 1 ≤ Real.exp (L.re / 8) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 128 * Kin / sr + 1)]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : 128 * Kin / sr ≤ Real.exp (L.re / 8) := by linarith
    rw [div_le_iff₀ hsr] at h2
    linarith
  -- the margin
  set m : ℝ := 1 / PL with hmdef
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := by rw [hmdef, div_le_one hPL0]; linarith
  have hmIm : m ≤ |c.im| := by
    rw [hmdef, div_le_iff₀ hPL0]; linarith
  have hEω : Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ 1 / PL ^ 8 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hPL_ω
  have hPL8 : PL ≤ PL ^ 8 := by
    calc PL = PL ^ 1 := (pow_one _).symm
      _ ≤ PL ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hEm : Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ m := by
    refine hEω.trans ?_
    rw [hmdef]
    exact one_div_le_one_div_of_le hPL0 hPL8
  set s : ℝ := Real.log PL / (fastOmega S : ℝ) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsm : Real.exp (-((fastOmega S : ℝ) * s)) ≤ m := by
    have e : (fastOmega S : ℝ) * s = Real.log PL := by rw [hsdef]; field_simp [hω.ne']
    rw [e, Real.exp_neg, Real.exp_log hPL0, hmdef, one_div]
  have hs8 : s ≤ L.re / 8 := by
    rw [hsdef, div_le_iff₀ hω]
    have h8 : 8 ≤ K₀ * (fastOmega S : ℝ) := by rwa [div_le_iff₀ hω] at hK₀ω
    have h1 := mul_le_mul_of_nonneg_right h8 hlogPL0
    have h2 := mul_le_mul_of_nonneg_left hLlog hω.le
    have e : (fastOmega S : ℝ) * (K₀ * Real.log PL) = K₀ * (fastOmega S : ℝ) * Real.log PL := by ring
    rw [e] at h2
    linarith
  have hsL : s ≤ L.re := by linarith
  -- the balanced detuning on the path
  have hw0 : ‖ftW S L 0 pt‖ ≤ Φ.amplitude / 2 :=
    (ftW_norm_le h L 0 pt (by simp) (by simpa using hL0)).trans hpt
  have hβs : ‖β‖ ≤ 1 / 4 * Real.exp (-((fastOmega S : ℝ) * L.re)) :=
    ftBeta_path_small h Φ hN hM hx₀ (θ := 0) (by simp) (by simpa using hL0) hpt
  have hβm4 : ‖β‖ ≤ m / 4 := by linarith
  have hβm2 : ‖β‖ < m / 2 := by linarith
  have hLexp : ‖L‖ * Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ 1 / 128 := by
    have e1 : PL ^ 8 * Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hPL_ω
    have e2 : 128 * PL ≤ PL ^ 8 := by
      have h7 : (2 : ℝ) ^ 7 ≤ PL ^ 7 := pow_le_pow_left₀ (by norm_num) hPL2 7
      calc 128 * PL = 2 ^ 7 * PL := by norm_num
        _ ≤ PL ^ 7 * PL := mul_le_mul_of_nonneg_right h7 hPL0.le
        _ = PL ^ 8 := by ring
    have hE := Real.exp_pos (-((fastOmega S : ℝ) * L.re))
    have hLPL : ‖L‖ ≤ PL := by linarith
    have h3 : ‖L‖ * Real.exp (-((fastOmega S : ℝ) * L.re)) ≤ PL * Real.exp (-((fastOmega S : ℝ) * L.re)) :=
      mul_le_mul_of_nonneg_right hLPL hE.le
    have h4 : 128 * (PL * Real.exp (-((fastOmega S : ℝ) * L.re))) ≤ PL ^ 8 * Real.exp (-((fastOmega S : ℝ) * L.re)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e2 hE.le
    linarith
  have hbL : ‖β‖ * ‖L‖ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_right hβs (norm_nonneg L)
    have e : 1 / 4 * Real.exp (-((fastOmega S : ℝ) * L.re)) * ‖L‖ =
        1 / 4 * (‖L‖ * Real.exp (-((fastOmega S : ℝ) * L.re))) := by ring
    rw [e] at this
    linarith
  have hθL : ‖θ₁‖ ≤ ‖L‖ := hθn
  have hd1 : ‖(L - θ₁ - θ₁) / 2‖ ≤ 2 * ‖L‖ := by
    rw [norm_div, Complex.norm_ofNat]
    have := norm_sub_le (L - θ₁) θ₁
    have := norm_sub_le L θ₁
    linarith
  have hd2 : ‖L - (L - θ₁)‖ = ‖θ₁‖ := by rw [sub_sub_cancel]
  have hbβ := norm_nonneg β
  have hbθ : ‖β‖ * ‖θ₁‖ ≤ ‖β‖ * ‖L‖ := mul_le_mul_of_nonneg_left hθL hbβ
  have hbd1 : ‖β‖ * ‖(L - θ₁ - θ₁) / 2‖ ≤ ‖β‖ * (2 * ‖L‖) := mul_le_mul_of_nonneg_left hd1 hbβ
  have hE1 : Real.exp (‖β‖ * ‖θ₁‖) ≤ 65 / 64 :=
    ftExp_small_le (by positivity) (by linarith)
  have hE2 : Real.exp (‖β‖ * ‖(L - θ₁ - θ₁) / 2‖) ≤ 65 / 64 :=
    ftExp_small_le (by positivity) (by linarith)
  have hE3 : Real.exp (‖β‖ * (‖(L - θ₁ - θ₁) / 2‖ + ‖L - (L - θ₁)‖)) ≤ 65 / 64 :=
    ftExp_small_le (by positivity) (by rw [hd2, mul_add]; linarith)
  -- the chart point
  have hx : x ∈ mixedFastChartDomain S Nc M (4 * Φ.parameterRadius) :=
    ftDomain_of_margin hx₀ hm0 hm1 hmIm (z := β) hβm2
  have hβe : ∀ θ, ftBetaE χ x (ftW S L θ pt) = x.2.1 := by
    intro θ
    have e : ftBetaE χ x (ftW S L θ pt) = ftBetaE χ x₀ (ftW S L θ pt) := by
      unfold ftBetaE
      congr 1; funext μ
      rw [(χ.scalar_independent μ c β 0 pt.2.2.2 0 hx hx₀ (by simpa using (by positivity : (0 : ℝ) < 4 * sr))).2.2]
    rw [e, ftBetaE_path_const Φ χ x₀ L θ 0 pt]
  have hfib : ∀ k, 1 ≤ k → k ≤ M → Summable (fun μ => ‖χ.fiber k μ x‖ * Φ.amplitude ^ additiveFastDegree μ) :=
    fun k hk1 hkM => (ftFib_dataM Φ hN hM hx hm0 hm1 hmIm hβm2 hk1 hkM).1
  -- the input constant
  set Cf : ℝ := 2 / m * ftCf S with hCfdef
  have hCfe : Cf = 2 * PL * ftCf S := by rw [hCfdef, hmdef, one_div, div_inv_eq_mul]
  have hCf0' : 0 ≤ Cf := by rw [hCfe]; exact mul_nonneg (mul_nonneg (by norm_num) hPL0.le) hCf0
  have hfb : ∀ μ, ‖χ.inputConstant μ x‖ ≤ Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ :=
    fun μ => ftInputConstant_boundM h Φ hN hM hx hη hm0 hmIm hβm4 μ
  have hfsum : Summable (fun μ => ‖χ.inputConstant μ x‖ * Φ.amplitude ^ additiveFastDegree μ) := by
    refine Summable.of_nonneg_of_le (fun μ => by positivity) (fun μ => ?_)
      ((ftT_summable_geom_deg (n := S.left.count + S.right.count) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_left Cf)
    calc ‖χ.inputConstant μ x‖ * Φ.amplitude ^ additiveFastDegree μ ≤
        Cf * ((2 * Φ.amplitude)⁻¹) ^ additiveFastDegree μ * Φ.amplitude ^ additiveFastDegree μ := by
          gcongr; exact hfb μ
      _ = _ := ftT_geom_half _ hamp Cf μ
  have hv4 : ‖pt.2.2.1‖ < 4 * sr := by linarith
  set w0 := ftW S L 0 pt with hw0def
  set F0 := ftF χ x w0 with hF0def
  set u₀ := ftPhi χ x w0 pt.2.2.1 with hu₀def
  have hnear : ‖u₀ - F0 - pt.2.2.1‖ ≤ ‖pt.2.2.1‖ / 8 :=
    ftPhi_near χ hamp hsr hx hfsum (w := w0) (by linarith) hv4
  have huF : ‖u₀ - F0‖ ≤ 9 / 8 * sr := by
    have e : u₀ - F0 = (u₀ - F0 - pt.2.2.1) + pt.2.2.1 := by ring
    rw [e]
    have := norm_add_le (u₀ - F0 - pt.2.2.1) pt.2.2.1
    linarith
  have hF0n : ‖F0‖ ≤ Cf * ftKgeo S := ftF_norm_le χ hamp hCf0' hfb hw0
  have hu₀ : ‖u₀‖ ≤ Cu * PL := by
    have h1 : ‖u₀‖ ≤ ‖u₀ - F0‖ + ‖F0‖ := by
      calc ‖u₀‖ = ‖(u₀ - F0) + F0‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hF0' : ‖F0‖ ≤ 2 * ftCf S * ftKgeo S * PL := by
      calc ‖F0‖ ≤ Cf * ftKgeo S := hF0n
        _ = _ := by rw [hCfe]; ring
    have h2 : 9 / 8 * sr ≤ sr * PL := by
      have := mul_le_mul_of_nonneg_left hPL2 hsr.le; linarith
    have e : Cu * PL = sr * PL + 2 * ftCf S * ftKgeo S * PL := by rw [hCu]; ring
    rw [e]; linarith
  -- the fiber scale
  set Kfib := ftKfibM Φ M hM c m with hKfibdef
  have hKfib0 : 0 ≤ Kfib := ftKfibM_nonneg Φ hM c hm0
  have hKfibP : Kfib ≤ Kf2 * P ^ pK := by
    calc Kfib = Kf0 * (1 + ‖c‖ + (1 / PL / 2)⁻¹) ^ pK := by rw [hKfibdef, hKfibM, hmdef]
      _ ≤ Kf0 * 2 ^ pK * ((2 + ‖c‖) * PL) ^ pK := ftKfibM_le_poly hKf0.le hPL2
      _ = Kf2 * P ^ pK := by rw [hKf2, hPdef, hPc]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set X := 1 + Kfib * (1 + C3456) with hX
  have hX1 : 1 ≤ X := by have : 0 ≤ Kfib * (1 + C3456) := by positivity
                         linarith
  have hden : 0 < 32 * (M : ℝ) * X := by positivity
  set t := min 1 (sr / (32 * M * X)) with htdef
  have ht0 : 0 < t := lt_min one_pos (div_pos hsr hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htle : t * (32 * M * X) ≤ sr := (le_div_iff₀ hden).1 (min_le_right _ _)
  set κ : ℂ := ((t / Φ.amplitude : ℝ) : ℂ) with hκdef
  have hκn : ‖κ‖ = t / Φ.amplitude := by
    rw [hκdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ht0 hamp)]
  have hκa : ‖κ‖ * Φ.amplitude = t := by rw [hκn]; field_simp
  have hκ0 : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos ht0 hamp).ne'
  have hXe : X = 1 + Kfib + Kfib * C3456 := by rw [hX]; ring
  have hKX : Kfib ≤ X := by have : 0 ≤ Kfib * C3456 := mul_nonneg hKfib0 hC3456_0
                            linarith
  have hKCX : Kfib * C3456 ≤ X := by linarith
  have hMtK : (M : ℝ) * t * Kfib ≤ sr / 32 := by
    calc (M : ℝ) * t * Kfib ≤ M * t * X := mul_le_mul_of_nonneg_left hKX (by positivity)
      _ = t * (32 * M * X) / 32 := by ring
      _ ≤ sr / 32 := by linarith
  have hMtKC : (M : ℝ) * t * (Kfib * C3456) ≤ sr / 32 := by
    calc (M : ℝ) * t * (Kfib * C3456) ≤ M * t * X := mul_le_mul_of_nonneg_left hKCX (by positivity)
      _ = t * (32 * M * X) / 32 := by ring
      _ ≤ sr / 32 := by linarith
  have hTb : ftTbound Φ χ x κ ≤ sr / 16 + M * t * Kfib :=
    ftTbound_leM Φ hN hM hx hm0 hm1 hmIm hβm2 ht1 hκa.le
  have hT : ftTbound Φ χ x κ < S.stateRadius / 2 := by have := Φ.state_inside; linarith
  have hTs : ftTsubBoundD Φ χ x κ (ftDs S s) < 2 * Φ.stateRadius := by
    have : ftTsubBoundD Φ χ x κ (ftDs S s) ≤ sr / 16 + M * t * (Kfib * ftCg34 S * ftCg56 S) :=
      ftTsubBoundD_le h Φ hN hM hx hm0 hm1 hmIm hs0 hsm ht1 hκa.le
    have e : Kfib * ftCg34 S * ftCg56 S = Kfib * C3456 := by rw [hC3456]; ring
    rw [e] at this
    linarith
  have hTb0 : 0 ≤ ftTbound Φ χ x κ := tsum_nonneg fun _ => by positivity
  have hinvt : 1 ≤ t * (Ct * P ^ pK) := by
    have hPp : 1 ≤ P ^ pK := one_le_pow₀ hP1
    have hCP : 0 ≤ Ct * P ^ pK := by positivity
    rw [htdef, min_mul_of_nonneg _ _ hCP]
    refine le_min (by rw [one_mul]; exact one_le_mul_of_one_le_of_one_le hCt1 hPp) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hden, one_mul]
    have hXle : X ≤ (1 + Kf2 * (1 + C3456)) * P ^ pK := by
      rw [hXe]
      have h1 : Kfib * (1 + C3456) ≤ Kf2 * P ^ pK * (1 + C3456) :=
        mul_le_mul_of_nonneg_right hKfibP (by linarith)
      linarith
    have e : sr * (Ct * P ^ pK) = sr * P ^ pK + 32 * M * ((1 + Kf2 * (1 + C3456)) * P ^ pK) := by
      rw [hCt, ftCt_identity hsr']; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hXle (by positivity : (0 : ℝ) ≤ 32 * M)
    have h2 : 0 ≤ sr * P ^ pK := by positivity
    linarith
  -- the path
  set Lr : ℝ := 3 * L.re / 8 with hLrdef
  have hLr : 0 ≤ Lr := by positivity
  set E₁ := Real.exp (-((Nc : ℝ) * Lr)) with hE₁def
  have hNc1 : (1 : ℝ) ≤ Nc := by exact_mod_cast hN
  obtain ⟨hp₀, hp₁, hp₁a, hp₁b, hp₂⟩ := ftSym_path (L := L) hθ0 hθ1
  have hm₁' : 0 ≤ (x.1 * (L - θ₁ - θ₁)).re := by
    have e : L - θ₁ - θ₁ = L - 2 * θ₁ := by ring
    rw [e]; exact hm₁
  have hm₂' : 0 ≤ (x.1 * (L - (L - θ₁))).re := by rw [sub_sub_cancel]; exact hm₀
  -- the errors of the first half
  have hE₁L : E₁ ≤ Real.exp (-(3 * L.re / 8)) := by
    rw [hE₁def]; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hNc1 hLr
    linarith
  have hPLE : PL * E₁ ≤ Real.exp (-(L.re / 8)) := by
    calc PL * E₁ ≤ Real.exp (L.re / 4) * Real.exp (-(3 * L.re / 8)) :=
          mul_le_mul hPL_L4 hE₁L (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hE₁0 : 0 ≤ E₁ := (Real.exp_pos _).le
  set err₀ := ‖θ₁‖ * Kin * E₁ * Real.exp (‖β‖ * ‖θ₁‖) with herr₀def
  set err₁ := ‖(L - θ₁ - θ₁) / 2‖ * Kin * E₁ * Real.exp (‖β‖ * ‖(L - θ₁ - θ₁) / 2‖) with herr₁def
  have hLPL : ‖L‖ ≤ PL := by linarith
  have herr₀ : err₀ ≤ 4 * Kin * PL * E₁ := by
    have h1 : ‖θ₁‖ * Kin * E₁ ≤ PL * Kin * E₁ := by gcongr; linarith
    calc err₀ ≤ PL * Kin * E₁ * (65 / 64) := by
          rw [herr₀def]; exact mul_le_mul h1 hE1 (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by linarith [mul_nonneg (mul_nonneg hPL0.le hKin0) hE₁0]
  have herr₁ : err₁ ≤ 4 * Kin * PL * E₁ := by
    have h1 : ‖(L - θ₁ - θ₁) / 2‖ * Kin * E₁ ≤ 2 * PL * Kin * E₁ := by gcongr; linarith
    calc err₁ ≤ 2 * PL * Kin * E₁ * (65 / 64) := by
          rw [herr₁def]; exact mul_le_mul h1 hE2 (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by linarith [mul_nonneg (mul_nonneg hPL0.le hKin0) hE₁0]
  have hsmall : 4 * Kin * PL * E₁ ≤ sr / 32 := by
    have h1 : 4 * Kin * (PL * E₁) ≤ 4 * Kin * Real.exp (-(L.re / 8)) := by gcongr
    have h2 : 128 * Kin * Real.exp (-(L.re / 8)) ≤ sr := by
      have := mul_le_mul_of_nonneg_right hKin_L (Real.exp_pos (-(L.re / 8))).le
      rwa [mul_assoc sr, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    linarith
  have herr₀0 : 0 ≤ err₀ := by positivity
  have herr₁0 : 0 ≤ err₁ := by positivity
  -- the propagated input constant along the first two sides
  have hres0 : 2 * ftCf S * ftKgeo S / D₀ ≤ sr / 32 := by
    rw [div_le_iff₀ hD₀0, hD₀]
    have : 64 * ftCf S * ftKgeo S = A1 * sr := by rw [hA1]; field_simp
    linarith
  have hres1 : 2 * 19 * ftCf S / ‖c‖ * ftKgeo S ≤ sr / 64 := by
    have hc0 : 0 < ‖c‖ := by linarith
    have e : 2 * 19 * ftCf S / ‖c‖ * ftKgeo S = 38 * (ftCf S * ftKgeo S) / ‖c‖ := by ring
    rw [e, div_le_iff₀ hc0]
    have : 64 * ftCf S * ftKgeo S = A1 * sr := by rw [hA1]; field_simp
    have := mul_le_mul_of_nonneg_left hcA hsr.le
    linarith
  have hstart : ∀ θ : ℂ, 0 ≤ θ.re → 0 ≤ (L - θ).re → 0 ≤ (c * θ).re → ‖θ‖ ≤ 19 * θ.re → ‖θ‖ ≤ ‖L‖ →
      ‖Complex.exp ((-x.1 + x.2.1) * θ) * F0 - ftF χ x (ftW S L θ pt)‖ ≤ 65 / 64 * (3 / 64 * sr) := by
    intro θ h1 h2 h3 h4 h5
    have hr := ftRes_start h Φ hN hM hx hη hm0 hm1 hmIm hβm4 hD₀0 hcD (L := L) hpt h1 h2 h3 (by norm_num) h4
    have hb : Real.exp (‖β‖ * ‖θ‖) ≤ 65 / 64 :=
      ftExp_small_le (by positivity) (by linarith [mul_le_mul_of_nonneg_left h5 hbβ])
    have hsum : (2 * ftCf S / D₀ + 2 * 19 * ftCf S / ‖x.1‖) * ftKgeo S ≤ 3 / 64 * sr := by
      have e : (2 * ftCf S / D₀ + 2 * 19 * ftCf S / ‖x.1‖) * ftKgeo S =
          2 * ftCf S * ftKgeo S / D₀ + 2 * 19 * ftCf S / ‖c‖ * ftKgeo S := by
        show (2 * ftCf S / D₀ + 2 * 19 * ftCf S / ‖c‖) * ftKgeo S = _; ring
      rw [e]; linarith
    calc _ ≤ Real.exp (‖x.2.1‖ * ‖θ‖) * (2 * ftCf S / D₀ + 2 * 19 * ftCf S / ‖x.1‖) * ftKgeo S := hr
      _ = Real.exp (‖β‖ * ‖θ‖) * ((2 * ftCf S / D₀ + 2 * 19 * ftCf S / ‖x.1‖) * ftKgeo S) := by
          show Real.exp (‖β‖ * ‖θ‖) * _ * _ = _; ring
      _ ≤ 65 / 64 * (3 / 64 * sr) := mul_le_mul hb hsum (by positivity) (by norm_num)
  -- side one
  set Sb₀ := 65 / 64 * (9 / 8 * sr) + 65 / 64 * (3 / 64 * sr) with hSb₀def
  have hSb₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((-x.1 + x.2.1) * (0 + (τ : ℂ) * (θ₁ - 0))) *
      ftPhi χ x (ftW S L 0 pt) (ζ₀ 0) - ftF χ x (ftW S L (0 + (τ : ℂ) * (θ₁ - 0)) pt)‖ ≤ Sb₀ := by
    intro τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    rw [hz]
    set θ := 0 + (τ : ℂ) * (θ₁ - 0) with hθdef
    have hθe : θ = (τ : ℂ) * θ₁ := by rw [hθdef]; ring
    have hθre : θ.re = τ * θ₁.re := by rw [hθe, Complex.re_ofReal_mul]
    have hθn : ‖θ‖ = τ * ‖θ₁‖ := by
      rw [hθe, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0]
    have hcθ : (c * θ).re = τ * (c * θ₁).re := by
      rw [hθe, show c * ((τ : ℂ) * θ₁) = (τ : ℂ) * (c * θ₁) by ring, Complex.re_ofReal_mul]
    have h1 : 0 ≤ θ.re := by rw [hθre]; exact mul_nonneg hτ0 hθ0
    have h2 : 0 ≤ (L - θ).re := le_trans hLr (hp₀ τ ⟨hτ0, hτ1⟩).2
    have h3 : 0 ≤ (c * θ).re := by rw [hcθ]; exact mul_nonneg hτ0 hm₀
    have h4 : ‖θ‖ ≤ 19 * θ.re := by
      rw [hθn, hθre]; have := mul_le_mul_of_nonneg_left hθ19 hτ0; linarith
    have h5 : ‖θ‖ ≤ ‖L‖ := by
      rw [hθn]; have := mul_le_mul hτ1 hθL (norm_nonneg _) zero_le_one; linarith
    have hsplit : Complex.exp ((-x.1 + x.2.1) * θ) * u₀ - ftF χ x (ftW S L θ pt) =
        Complex.exp ((-x.1 + x.2.1) * θ) * (u₀ - F0) +
          (Complex.exp ((-x.1 + x.2.1) * θ) * F0 - ftF χ x (ftW S L θ pt)) := by ring
    have hexp : ‖Complex.exp ((-x.1 + x.2.1) * θ)‖ ≤ 65 / 64 :=
      (ftT_norm_exp_lin_le c β θ h3).trans (ftExp_small_le (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left h5 hbβ]))
    show ‖Complex.exp ((-x.1 + x.2.1) * θ) * u₀ - ftF χ x (ftW S L θ pt)‖ ≤ Sb₀
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hexp huF (norm_nonneg _) (by norm_num)
    have := hstart θ h1 h2 h3 h4 h5
    rw [hSb₀def]; linarith
  -- the first half of the middle side
  have hθ₁c : ‖θ₁‖ ≤ 19 * θ₁.re := hθ19
  have hLθ₁ : 0 ≤ (L - θ₁).re := by rw [Complex.sub_re]; linarith
  have hstart₁ := hstart θ₁ hθ0 hLθ₁ hm₀ hθ₁c hθL
  have hcE : Real.exp (-(‖c‖ / 2 * θ₁.re)) ≤ Real.exp (-(S.fastLower * θ₁.re)) ^ 2 := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
    push_cast; linarith [mul_nonneg (sub_nonneg.2 hcf) hθ0]
  have hLE2 : ‖L‖ ^ 2 * Real.exp (-(‖c‖ / 2 * θ₁.re)) ≤ 1 := by
    have h1 : ‖L‖ ^ 2 * Real.exp (-(S.fastLower * θ₁.re)) ^ 2 ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) hI₁'
    have := mul_le_mul_of_nonneg_left hcE (by positivity : (0 : ℝ) ≤ ‖L‖ ^ 2)
    linarith
  have htailr : 2 * PL * ftCf S * ftKgeo S * Real.exp (-(‖c‖ / 2 * θ₁.re)) ≤ sr / 64 :=
    ftRes_tail_small hsr hCf0 hKg0 hA1 hnL2 hnLA hPL (Real.exp_pos _).le hLE2
  set Sb₁ := 65 / 64 * (9 / 8 * sr) + 65 / 64 * (65 / 64 * (3 / 64 * sr)) + 65 / 64 * (sr / 16) with hSb₁def
  have hSb₁ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((-x.1 + x.2.1) * (θ₁ + (τ : ℂ) * ((L - θ₁ - θ₁) / 2))) *
      ftPhi χ x (ftW S L 0 pt) (ζ₀ 0) - ftF χ x (ftW S L (θ₁ + (τ : ℂ) * ((L - θ₁ - θ₁) / 2)) pt)‖ ≤ Sb₁ := by
    intro τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    rw [hz]
    set θ := θ₁ + (τ : ℂ) * ((L - θ₁ - θ₁) / 2) with hθdef
    have hΔ : θ - θ₁ = ((τ / 2 : ℝ) : ℂ) * (L - 2 * θ₁) := by rw [hθdef]; push_cast; ring
    have hΔre : (θ - θ₁).re = τ / 2 * (L - 2 * θ₁).re := by rw [hΔ, Complex.re_ofReal_mul]
    have hL2re : 0 ≤ (L - 2 * θ₁).re := by
      rw [Complex.sub_re, show (2 * θ₁).re = 2 * θ₁.re by simp]; linarith
    have hcΔ : 0 ≤ (c * (θ - θ₁)).re := by
      rw [hΔ, show c * (((τ / 2 : ℝ) : ℂ) * (L - 2 * θ₁)) = ((τ / 2 : ℝ) : ℂ) * (c * (L - 2 * θ₁)) by ring,
        Complex.re_ofReal_mul]
      positivity
    have hΔre0 : 0 ≤ (θ - θ₁).re := by rw [hΔre]; positivity
    have hΔn : ‖θ - θ₁‖ ≤ ‖(L - θ₁ - θ₁) / 2‖ := by
      have e : θ - θ₁ = (τ : ℂ) * ((L - θ₁ - θ₁) / 2) := by rw [hθdef]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ1
    have hθn' : ‖θ‖ ≤ 3 * ‖L‖ := by
      have := norm_add_le θ₁ (θ - θ₁)
      have e : θ₁ + (θ - θ₁) = θ := by ring
      rw [e] at this
      linarith
    have hθ' : θ = θ₁ + ((τ / 2 : ℝ) : ℂ) * (L - θ₁ - θ₁) := by rw [hθdef]; push_cast; ring
    have hLθ : 0 ≤ (L - θ).re := by
      rw [hθ']; exact (hp₁ (τ / 2) ⟨by linarith, by linarith⟩).2
    have hcθ : 0 ≤ (c * θ).re := by
      have e : c * θ = c * θ₁ + c * (θ - θ₁) := by ring
      rw [e, Complex.add_re]; linarith
    have hexp : ‖Complex.exp ((-x.1 + x.2.1) * θ)‖ ≤ 65 / 64 :=
      (ftT_norm_exp_lin_le c β θ hcθ).trans (ftExp_small_le (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left hθn' hbβ]))
    have hexpΔ : ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₁))‖ ≤ 65 / 64 :=
      (ftT_norm_exp_lin_le c β (θ - θ₁) hcΔ).trans (ftExp_small_le (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left hΔn hbβ]))
    have hlater := ftRes_later h Φ hN hM hx hη hm0 hm1 hmIm hβm4 hD₀0 hcD (L := L) (θ₀ := θ₁) (θ := θ) hpt hθ0
      hΔre0 hLθ hcΔ
    have hbΔ : Real.exp (‖x.2.1‖ * ‖θ - θ₁‖) ≤ 65 / 64 :=
      ftExp_small_le (by positivity) (by
        show ‖β‖ * ‖θ - θ₁‖ ≤ 3 / 512
        linarith [mul_le_mul_of_nonneg_left hΔn hbβ])
    have hlater' : ‖Complex.exp ((-x.1 + x.2.1) * (θ - θ₁)) * ftF χ x (ftW S L θ₁ pt) -
        ftF χ x (ftW S L θ pt)‖ ≤ 65 / 64 * (sr / 16) := by
      refine hlater.trans ?_
      have hm2 : 2 / m * ftCf S = 2 * PL * ftCf S := by rw [hmdef, one_div, div_inv_eq_mul]
      have hin : (ftCf S / D₀ + 2 / m * ftCf S * Real.exp (-(‖x.1‖ / 2 * θ₁.re))) * ftKgeo S ≤ sr / 32 := by
        show (ftCf S / D₀ + 2 / m * ftCf S * Real.exp (-(‖c‖ / 2 * θ₁.re))) * ftKgeo S ≤ sr / 32
        rw [hm2]
        have e : (ftCf S / D₀ + 2 * PL * ftCf S * Real.exp (-(‖c‖ / 2 * θ₁.re))) * ftKgeo S =
            (2 * ftCf S * ftKgeo S / D₀) / 2 + 2 * PL * ftCf S * ftKgeo S * Real.exp (-(‖c‖ / 2 * θ₁.re)) := by
          ring
        rw [e]; linarith
      calc 2 * Real.exp (‖x.2.1‖ * ‖θ - θ₁‖) * (ftCf S / D₀ + 2 / m * ftCf S *
            Real.exp (-(‖x.1‖ / 2 * θ₁.re))) * ftKgeo S =
          2 * Real.exp (‖x.2.1‖ * ‖θ - θ₁‖) * ((ftCf S / D₀ + 2 / m * ftCf S *
            Real.exp (-(‖x.1‖ / 2 * θ₁.re))) * ftKgeo S) := by ring
        _ ≤ 2 * (65 / 64) * (sr / 32) := by gcongr
        _ = 65 / 64 * (sr / 16) := by ring
    show ‖Complex.exp ((-x.1 + x.2.1) * θ) * u₀ - ftF χ x (ftW S L θ pt)‖ ≤ Sb₁
    rw [ftSb_split3 (-x.1 + x.2.1) u₀ F0 (ftF χ x (ftW S L θ₁ pt)) (ftF χ x (ftW S L θ pt)) θ θ₁]
    refine norm_add₃_le.trans ?_
    rw [norm_mul, norm_mul]
    have t1 := mul_le_mul hexp huF (norm_nonneg _) (by norm_num)
    have t2 := mul_le_mul hexpΔ hstart₁ (norm_nonneg _) (by norm_num)
    rw [hSb₁def]; linarith
  have hsm₀ : 8 / 7 * (err₀ + Sb₀) < 2 * Φ.stateRadius := by
    show 8 / 7 * (err₀ + Sb₀) < 2 * sr
    rw [hSb₀def]; linarith
  have hsm₁ : 8 / 7 * (err₁ + Real.exp (‖x.2.1‖ * ‖(L - θ₁ - θ₁) / 2‖) * err₀ + Sb₁) < 2 * Φ.stateRadius := by
    have h1 : Real.exp (‖β‖ * ‖(L - θ₁ - θ₁) / 2‖) * err₀ ≤ 65 / 64 * (sr / 32) :=
      mul_le_mul hE2 (by linarith) herr₀0 (by norm_num)
    show 8 / 7 * (err₁ + Real.exp (‖β‖ * ‖(L - θ₁ - θ₁) / 2‖) * err₀ + Sb₁) < 2 * sr
    rw [hSb₁def]; linarith
  -- the fiber variable at the midpoint
  set qb := 2 * (‖Complex.exp ((-x.1 + x.2.1) * (θ₁ + (L - θ₁ - θ₁) / 2)) * ftPhi χ x (ftW S L 0 pt) (ζ₀ 0) / κ‖ *
      Real.exp (‖x.2.1‖ * (‖(L - θ₁ - θ₁) / 2‖ + ‖L - (L - θ₁)‖))) / Φ.amplitude with hqbdef
  have hqb0 : 0 ≤ qb := by positivity
  have hβLre : (β * L).re ≤ ‖β‖ * ‖L‖ := (Complex.re_le_norm _).trans (norm_mul _ _).le
  have hqb_le : qb ≤ Cq * P ^ (pK + 1) * Real.exp (-((c * L).re / 2)) := by
    have hmid : θ₁ + (L - θ₁ - θ₁) / 2 = L / 2 := by ring
    have hexp : ‖Complex.exp ((-c + β) * (L / 2))‖ ≤ Real.exp (-((c * L).re / 2)) * (65 / 64) := by
      rw [Complex.norm_exp]
      have e : ((-c + β) * (L / 2)).re = -((c * L).re / 2) + (β * L).re / 2 := by
        rw [show (-c + β) * (L / 2) = -(c * L) / 2 + (β * L) / 2 by ring, Complex.add_re, Complex.div_ofNat_re,
          Complex.div_ofNat_re, Complex.neg_re]; ring
      rw [e, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (Real.exp_le_exp.2 (by linarith)).trans (ftExp_small_le (y := ‖β‖ * ‖L‖ / 2) (by positivity) (by linarith))
    have hY : ‖Complex.exp ((-c + β) * (L / 2))‖ * ‖u₀‖ *
        Real.exp (‖β‖ * (‖(L - θ₁ - θ₁) / 2‖ + ‖L - (L - θ₁)‖)) ≤
        Real.exp (-((c * L).re / 2)) * (65 / 64) * (Cu * PL) * (65 / 64) := by
      have := mul_le_mul hexp hu₀ (norm_nonneg _) (by positivity)
      exact mul_le_mul this hE3 (Real.exp_pos _).le (by positivity)
    have e : qb = 2 * (‖Complex.exp ((-c + β) * (L / 2))‖ * ‖u₀‖ *
        Real.exp (‖β‖ * (‖(L - θ₁ - θ₁) / 2‖ + ‖L - (L - θ₁)‖))) / t := by
      rw [hqbdef]
      change 2 * (‖Complex.exp ((-c + β) * (θ₁ + (L - θ₁ - θ₁) / 2)) * ftPhi χ x (ftW S L 0 pt) (ζ₀ 0) / κ‖ *
        Real.exp (‖β‖ * (‖(L - θ₁ - θ₁) / 2‖ + ‖L - (L - θ₁)‖))) / Φ.amplitude = _
      rw [hz, hmid, ← hw0def, ← hu₀def, norm_div, norm_mul, ← hκa]
      field_simp
    rw [e, div_le_iff₀ ht0]
    have hW2 := Real.exp_pos (-((c * L).re / 2))
    have h1 : 2 * (‖Complex.exp ((-c + β) * (L / 2))‖ * ‖u₀‖ *
        Real.exp (‖β‖ * (‖(L - θ₁ - θ₁) / 2‖ + ‖L - (L - θ₁)‖))) ≤ 3 * Cu * PL * Real.exp (-((c * L).re / 2)) := by
      have : 0 ≤ Cu * PL * Real.exp (-((c * L).re / 2)) := by positivity
      linarith
    have hPP : PL * P ^ pK ≤ P ^ (pK + 1) := by
      rw [pow_succ]; have := mul_le_mul_of_nonneg_left hPLP (pow_nonneg hP0.le pK); linarith
    calc _ ≤ 3 * Cu * PL * Real.exp (-((c * L).re / 2)) := h1
      _ ≤ 3 * Cu * PL * Real.exp (-((c * L).re / 2)) * (t * (Ct * P ^ pK)) := by
          have : 0 ≤ 3 * Cu * PL * Real.exp (-((c * L).re / 2)) := by positivity
          exact le_mul_of_one_le_right this hinvt
      _ = 3 * Cu * Ct * (PL * P ^ pK) * Real.exp (-((c * L).re / 2)) * t := by ring
      _ ≤ 3 * Cu * Ct * P ^ (pK + 1) * Real.exp (-((c * L).re / 2)) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP (by positivity))
            (Real.exp_pos _).le) ht0.le
      _ = Cq * P ^ (pK + 1) * Real.exp (-((c * L).re / 2)) * t := by rw [hCq]
  have hqb1 : qb ≤ 1 := by
    refine hqb_le.trans ?_
    have h1 : Cq * P ^ (pK + 1) ≤ Real.exp ((c * L).re / 4) * Real.exp ((c * L).re / 4) :=
      mul_le_mul hCq_W hP_p (by positivity) (Real.exp_pos _).le
    calc Cq * P ^ (pK + 1) * Real.exp (-((c * L).re / 2)) ≤
        Real.exp ((c * L).re / 4) * Real.exp ((c * L).re / 4) * Real.exp (-((c * L).re / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num; ring
  -- the integrated layer sizes
  have hLf : ‖L‖ * Real.exp (-(S.fastLower * L.re / 2)) ≤ 1 := by
    have h1 : ‖L‖ ≤ Real.exp (S.fastLower * L.re / 2) := by linarith
    calc ‖L‖ * Real.exp (-(S.fastLower * L.re / 2)) ≤ Real.exp (S.fastLower * L.re / 2) *
        Real.exp (-(S.fastLower * L.re / 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hI₁ := ftSym_mid_integral hf hθ0 hθ1 hd1 hLf hI₁'
  have hI₂ : ∫ τ in (0 : ℝ)..1, ‖L - (L - θ₁)‖ * (Real.exp (-(S.fastLower * (L - θ₁ + (τ : ℂ) * (L - (L - θ₁))).re)) +
      Real.exp (-(S.fastLower * (L - (L - θ₁ + (τ : ℂ) * (L - (L - θ₁)))).re))) ≤ 64 / S.fastLower := by
    simp only [sub_sub_cancel]; exact hI₂'
  have hz₀ : ‖ζ₀ 0‖ < 2 * Φ.stateRadius := by rw [hz]; linarith
  have hmid₁ : Lr ≤ (θ₁ + (L - θ₁ - θ₁) / 2).re := by
    rw [show θ₁ + (L - θ₁ - θ₁) / 2 = L / 2 by ring, Complex.div_ofNat_re]; rw [hLrdef]; linarith
  have hmid₂ : Lr ≤ (L - (s : ℂ) - (θ₁ + (L - θ₁ - θ₁) / 2)).re := by
    rw [show L - (s : ℂ) - (θ₁ + (L - θ₁ - θ₁) / 2) = L / 2 - (s : ℂ) by ring, Complex.sub_re,
      Complex.div_ofNat_re, Complex.ofReal_re]; rw [hLrdef]; linarith
  -- the transition along the path
  have hcore := ftCore_pathR h Φ hN hM hx hη hm0 hm1 hmIm hs0 hsm hfib hCf0' hfb hκ0 hT hTs hpt rfl hβe hs₀ hs₁ hs₂
    hj₁ hj₂ hz₀ hLr hp₀ hp₁ hp₁a hp₁b hp₂ hm₀ hm₁' hm₂' (err₀ := err₀) (err₁ := err₁) le_rfl le_rfl hSb₀ hSb₁
    hsm₀ hsm₁ hLr hmid₁ hmid₂ hqb1 le_rfl (Iw₁ := 4) (Iw₂ := 64 / S.fastLower) hI₁ hI₂
  rw [hz] at hcore
  have hTeq : ftTout χ x κ (Fin.snoc (ftW S L L pt) (Complex.exp ((-x.1 + x.2.1) * L) *
      ftPhi χ x (ftW S L 0 pt) pt.2.2.1 / κ)) = ∑ j ∈ Finset.range (M + 1), ftChargeAt Φ Nc hN j c L pt :=
    ftTout_eq_chargesM h Φ hN hM hx₀ hm0 hm1 hmIm hEm hs0 hsm hsL hη hpt hv4 hL0 hκ0
  rw [hTeq] at hcore
  -- the size of the error along the path
  have hHb0 : 0 ≤ ftHboundM S Φ κ m := by
    unfold ftHboundM; have := ftCPM_nonneg S hsr.le hm0; positivity
  have hHbH : ftHboundM S Φ κ m ≤ CH * PL := by
    unfold ftHboundM ftCPM
    rw [hκn]
    have e : t / Φ.amplitude * (9 * Φ.amplitude / 16) = 9 * t / 16 := by field_simp
    have e2 : 2 / m = 2 * PL := by rw [hmdef, one_div, div_inv_eq_mul]
    rw [e, e2, hCH]
    have h34 := ftCg34_nonneg S
    have hA : 0 ≤ (2 * ftCf S * ftCg34 S + 4 * sr * Real.exp (1 / 16)) * ftCg38 S := by positivity
    have hB' : (2 * PL * ftCf S * ftCg34 S + 4 * sr * Real.exp (1 / 16)) * ftCg38 S ≤
        (2 * ftCf S * ftCg34 S + 4 * sr * Real.exp (1 / 16)) * ftCg38 S * PL := by
      have h4 : 0 ≤ 4 * sr * Real.exp (1 / 16) * ftCg38 S := by positivity
      have h5 : 4 * sr * Real.exp (1 / 16) * ftCg38 S ≤ 4 * sr * Real.exp (1 / 16) * ftCg38 S * PL :=
        le_mul_of_one_le_right h4 (by linarith)
      linarith
    linarith
  have hTbsr : ftTbound Φ χ x κ ≤ sr := by linarith
  have hQb0 : 0 ≤ ftQbound S x (ftTbound Φ χ x κ) := by
    unfold ftQbound
    exact add_nonneg (mul_nonneg (by positivity) hTb0) hB.le
  have hQbQ : ftQbound S x (ftTbound Φ χ x κ) ≤ CQ * Pc := by
    unfold ftQbound
    have hsum : ∑ i, ‖ftLamOut S x.1 x.2.1 i‖ = ftLamBound S + ‖-c + β‖ := by
      unfold ftLamOut ftLamBound
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    rw [hsum]
    have hβ4 : ‖β‖ ≤ 1 / 4 := by linarith
    have hcb : ‖-c + β‖ ≤ ‖c‖ + 1 / 4 := by
      have := norm_add_le (-c) β; rw [norm_neg] at this; linarith
    have hcoef : 24 * (ftLamBound S + ‖-c + β‖ + 1) + ‖x.1‖ + 2 * (‖x.2.1‖ + 1 / 4) ≤
        (24 * ftLamBound S + 74) * Pc := by
      show 24 * (ftLamBound S + ‖-c + β‖ + 1) + ‖c‖ + 2 * (‖β‖ + 1 / 4) ≤ (24 * ftLamBound S + 74) * Pc
      rw [hPc]
      have hc0 := norm_nonneg c
      have : 0 ≤ ftLamBound S * ‖c‖ := mul_nonneg hlamB hc0
      linarith
    have hcoef0 : 0 ≤ 24 * (ftLamBound S + ‖-c + β‖ + 1) + ‖x.1‖ + 2 * (‖x.2.1‖ + 1 / 4) := by positivity
    have h1 := mul_le_mul hcoef hTbsr hTb0 (by positivity)
    have h2 : S.field.bound ≤ S.field.bound * Pc := le_mul_of_one_le_right hB.le (by linarith)
    rw [hCQ]
    have e : ((24 * ftLamBound S + 74) * sr + S.field.bound) * Pc =
        (24 * ftLamBound S + 74) * Pc * sr + S.field.bound * Pc := by ring
    rw [e]
    linarith
  have hd1D : ‖(L - θ₁ - θ₁) / 2‖ ≤ 2 * PL := by linarith
  have hd2D : ‖L - (L - θ₁)‖ ≤ 2 * PL := by rw [hd2]; linarith
  have hG1g : Real.exp (4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) * 4) ≤ g := by
    rw [hg]; refine Real.exp_le_exp.2 ?_
    show G * 4 ≤ G * (4 + 64 / S.fastLower)
    have : 0 ≤ 64 / S.fastLower := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hG0
  have hG2g : Real.exp (4 * S.field.bound * (Φ.amplitude / 2) / (S.profileRadius * S.stateRadius) *
      (64 / S.fastLower)) ≤ g := by
    rw [hg]; refine Real.exp_le_exp.2 ?_
    show G * (64 / S.fastLower) ≤ G * (4 + 64 / S.fastLower)
    exact mul_le_mul_of_nonneg_left (by linarith) hG0
  have hR := ftRHS_le (a := 4 * Kin * PL) (H := CH * PL) (D := 2 * PL) (Qm := CQ * Pc) (g := g)
    (x1 := Real.exp (‖β‖ * ‖(L - θ₁ - θ₁) / 2‖)) hE₁0
    (pow_nonneg hqb0 (M + 1)) hCg89 hCgeo hHb0 hQb0 (norm_nonneg _) (norm_nonneg _) (Real.exp_pos _).le
    (Real.exp_pos _).le herr₀0 herr₁0 (Real.exp_pos _).le (by positivity) herr₀ herr₁ (by linarith [hE2]) hHbH hd1D
    hd2D hQbQ hG1g hG2g
  have hg0 : 0 ≤ g := (Real.exp_pos _).le
  have hRA : ((8 / 7 * (3 * (4 * Kin * PL) + 2 * (CH * PL) * ftCg89 S) + 2 * PL * (CQ * Pc) * ftCgeo S) * g +
      2 * PL * (CQ * Pc) * ftCgeo S) * g ≤ CA * P := by
    have key : 3 * (4 * Kin * PL) + 2 * (CH * PL) * ftCg89 S ≤ (12 * Kin + 2 * CH * ftCg89 S) * P := by
      have h1 : 12 * Kin * PL ≤ 12 * Kin * P := mul_le_mul_of_nonneg_left hPLP (by positivity)
      have h2 : 2 * CH * ftCg89 S * PL ≤ 2 * CH * ftCg89 S * P := mul_le_mul_of_nonneg_left hPLP (by positivity)
      linarith
    have e1 : ((8 / 7 * (3 * (4 * Kin * PL) + 2 * (CH * PL) * ftCg89 S) + 2 * PL * (CQ * Pc) * ftCgeo S) * g +
        2 * PL * (CQ * Pc) * ftCgeo S) * g = ((8 / 7 * (3 * (4 * Kin * PL) + 2 * (CH * PL) * ftCg89 S) +
        2 * CQ * ftCgeo S * P) * g + 2 * CQ * ftCgeo S * P) * g := by rw [hPdef]; ring
    rw [e1, hCA]
    calc _ ≤ ((8 / 7 * ((12 * Kin + 2 * CH * ftCg89 S) * P) + 2 * CQ * ftCgeo S * P) * g +
          2 * CQ * ftCgeo S * P) * g := by gcongr
      _ = _ := by ring
  have hmain : ‖ζ₂ 1 - ∑ j ∈ Finset.range (M + 1), ftChargeAt Φ Nc hN j c L pt‖ ≤
      CA * P * (E₁ + qb ^ (M + 1)) :=
    (hcore.trans hR).trans (mul_le_mul_of_nonneg_right hRA (by positivity))
  -- the two small quantities
  have hE₁N : PL * E₁ ≤ Real.exp (-(N * (c * L).re)) := by
    have h1 : E₁ ≤ Real.exp (-(N * (c * L).re + L.re / 4)) := by
      rw [hE₁def]; refine Real.exp_le_exp.2 ?_
      have h2 : L.re ≤ (Nc : ℝ) * L.re := le_mul_of_one_le_left hL0 hNc1
      rw [hLrdef]; linarith
    calc PL * E₁ ≤ Real.exp (L.re / 4) * Real.exp (-(N * (c * L).re + L.re / 4)) :=
          mul_le_mul hPL_L4 h1 hE₁0 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hqbM : qb ^ (M + 1) ≤ Cq ^ (M + 1) * P ^ ((pK + 1) * (M + 1)) *
      Real.exp (-(((M + 1 : ℕ) : ℝ) * ((c * L).re / 2))) := by
    calc qb ^ (M + 1) ≤ (Cq * P ^ (pK + 1) * Real.exp (-((c * L).re / 2))) ^ (M + 1) :=
          pow_le_pow_left₀ hqb0 hqb_le _
      _ = _ := by
          rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
          congr 2; ring
  have hhalf : Real.exp (-(((M + 1 : ℕ) : ℝ) * ((c * L).re / 2))) ≤ Real.exp (-(N * (c * L).re)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hMN hW0
    have e : ((M + 1 : ℕ) : ℝ) * ((c * L).re / 2) = ((M + 1 : ℕ) : ℝ) / 2 * (c * L).re := by ring
    rw [e]; linarith
  have hPQ : P * P ^ ((pK + 1) * (M + 1)) = P ^ Q := by rw [hQ, pow_succ]; ring
  have heN := Real.exp_pos (-(N * (c * L).re))
  have hPcQ : Pc ≤ P ^ Q := hPcP.trans (by
    calc P = P ^ 1 := (pow_one _).symm
      _ ≤ P ^ Q := pow_le_pow_right₀ hP1 hQ1)
  clear hcore hR
  have hb1 : Pc * (PL * E₁) ≤ P ^ Q * Real.exp (-(N * (c * L).re)) :=
    mul_le_mul hPcQ hE₁N (by positivity) (by positivity)
  have hb2 : P * qb ^ (M + 1) ≤ Cq ^ (M + 1) * P ^ Q * Real.exp (-(N * (c * L).re)) :=
    ftMulBound hP0.le hqbM hhalf (by positivity) hPQ
  have hbody : ‖ζ₂ 1 - ∑ j ∈ Finset.range (M + 1), ftChargeAt Φ Nc hN j c L pt‖ ≤
      CA * (1 + Cq ^ (M + 1)) * P ^ Q * Real.exp (-(N * (c * L).re)) :=
    hmain.trans (ftBody_le hCA0 hPdef hb1 hb2)
  clear hmain
  -- the charge terms above the depth
  have hU : ‖Complex.exp ((-c + β) * L) * u₀‖ ≤ CU * PL * Real.exp (-(c * L).re) := by
    rw [norm_mul, Complex.norm_exp]
    have e : ((-c + β) * L).re = -(c * L).re + (β * L).re := by
      rw [show (-c + β) * L = -(c * L) + β * L by ring, Complex.add_re, Complex.neg_re]
    rw [e, Real.exp_add]
    have h1 : Real.exp ((β * L).re) ≤ 65 / 64 :=
      (Real.exp_le_exp.2 hβLre).trans (ftExp_small_le (by positivity) (by linarith))
    have h2 : Real.exp (-(c * L).re) * Real.exp ((β * L).re) * ‖u₀‖ ≤
        Real.exp (-(c * L).re) * (65 / 64) * (Cu * PL) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hu₀ (norm_nonneg _) (by positivity)
    have h3 := Real.exp_pos (-(c * L).re)
    rw [hCUdef]
    have h4 : 0 ≤ PL * Real.exp (-(c * L).re) := by positivity
    linarith [mul_nonneg hCu0 h4]
  have hWexp : Real.exp (-(c * L).re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hCUPL : 1 ≤ CU * PL := one_le_mul_of_one_le_of_one_le hCU1 (by linarith)
  have htail : ∀ j ∈ Finset.Ico n₀ (M + 1), ‖ftChargeAt Φ Nc hN j c L pt‖ ≤
      Kf2 * CU ^ M * P ^ Q * Real.exp (-(N * (c * L).re)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hcj := ftChargeAt_norm_leM h Φ hN hM hx₀ hm0 hm1 hmIm hEm hs0 hsm hsL hη hpt hv4 hL0 (j := j)
      (by omega) (by omega)
    have hcj' : ‖ftChargeAt Φ Nc hN j c L pt‖ ≤ Kfib * ‖Complex.exp ((-c + β) * L) * u₀‖ ^ j := hcj
    have hUj : ‖Complex.exp ((-c + β) * L) * u₀‖ ^ j ≤ CU ^ M * PL ^ M * Real.exp (-(N * (c * L).re)) := by
      calc ‖Complex.exp ((-c + β) * L) * u₀‖ ^ j ≤ (CU * PL * Real.exp (-(c * L).re)) ^ j :=
            pow_le_pow_left₀ (norm_nonneg _) hU _
        _ = (CU * PL) ^ j * Real.exp (-(c * L).re) ^ j := mul_pow _ _ _
        _ ≤ (CU * PL) ^ M * Real.exp (-(c * L).re) ^ n₀ :=
            mul_le_mul (pow_le_pow_right₀ hCUPL (by omega)) (pow_le_pow_of_le_one (Real.exp_pos _).le hWexp hj1)
              (by positivity) (by positivity)
        _ ≤ _ := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hNn₀ hW0; linarith)
    have hPM : P ^ pK * PL ^ M ≤ P ^ Q := by
      calc P ^ pK * PL ^ M ≤ P ^ pK * P ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPL0.le hPLP M)
            (by positivity)
        _ = P ^ (pK + M) := (pow_add _ _ _).symm
        _ ≤ P ^ Q := pow_le_pow_right₀ hP1 hpKQ
    calc ‖ftChargeAt Φ Nc hN j c L pt‖ ≤ Kfib * (CU ^ M * PL ^ M * Real.exp (-(N * (c * L).re))) :=
          hcj'.trans (mul_le_mul_of_nonneg_left hUj hKfib0)
      _ ≤ Kf2 * P ^ pK * (CU ^ M * PL ^ M * Real.exp (-(N * (c * L).re))) :=
          mul_le_mul_of_nonneg_right hKfibP (by positivity)
      _ ≤ Kf2 * CU ^ M * P ^ Q * Real.exp (-(N * (c * L).re)) :=
          ftTailAlg hKf2pos.le (by positivity) heN.le hPM
  have hsumtail : ‖∑ j ∈ Finset.Ico n₀ (M + 1), ftChargeAt Φ Nc hN j c L pt‖ ≤
      (M + 1) * Kf2 * CU ^ M * P ^ Q * Real.exp (-(N * (c * L).re)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ htail).trans ?_)
    rw [nsmul_eq_mul, Nat.card_Ico]
    have hc : ((M + 1 - n₀ : ℕ) : ℝ) ≤ (M + 1 : ℝ) := by
      have : M + 1 - n₀ ≤ M + 1 := Nat.sub_le _ _
      exact_mod_cast this
    have : 0 ≤ Kf2 * CU ^ M * P ^ Q * Real.exp (-(N * (c * L).re)) := by positivity
    calc ((M + 1 - n₀ : ℕ) : ℝ) * (Kf2 * CU ^ M * P ^ Q * Real.exp (-(N * (c * L).re))) ≤
        (M + 1 : ℝ) * (Kf2 * CU ^ M * P ^ Q * Real.exp (-(N * (c * L).re))) := mul_le_mul_of_nonneg_right hc this
      _ = _ := by simp only [mul_assoc]
  -- the assembly
  have hsplit : ζ₂ 1 - ∑ j ∈ Finset.range n₀, ftChargeAt Φ Nc hN j c L pt =
      (ζ₂ 1 - ∑ j ∈ Finset.range (M + 1), ftChargeAt Φ Nc hN j c L pt) +
        ∑ j ∈ Finset.Ico n₀ (M + 1), ftChargeAt Φ Nc hN j c L pt := by
    rw [← Finset.sum_range_add_sum_Ico _ hn₀M]; ring
  rw [hsplit]
  have hRe : P ^ Q * Real.exp (-(N * (c * L).re)) ≤ Real.exp (-((N - δ) * (c * L).re)) := by
    calc P ^ Q * Real.exp (-(N * (c * L).re)) ≤ Real.exp (δ * (c * L).re) * Real.exp (-(N * (c * L).re)) :=
          mul_le_mul_of_nonneg_right hP_Q heN.le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact (norm_add_le _ _).trans (ftFinal hbody hsumtail (by positivity) (by positivity) hRe)

end CoreExplicitR

/-! ### Library part PK: the transition along the straight path -/

section StraightR

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S)

/-- The integrated layer size along the last quarter of the straight path. -/
private theorem ftStraight_integral {f : ℝ} (hf : 0 < f) {L : ℂ} (hL1 : 0 < L.re) (hLn : ‖L‖ ≤ 19 * L.re) :
    (∫ τ in (0 : ℝ)..1, ‖L / 4‖ * (Real.exp (-(f * ((L - L / 4) + (τ : ℂ) * (L / 4)).re)) +
        Real.exp (-(f * (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re)))) ≤ 64 / f := by
  set a := ‖L / 4‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have han : a ≤ 19 / 4 * L.re := by
    rw [ha, norm_div, Complex.norm_ofNat]; linarith
  set b := f * L.re / 4 with hb
  have hb0 : 0 < b := by positivity
  have hre1 : ∀ τ : ℝ, ((L - L / 4) + (τ : ℂ) * (L / 4)).re = 3 / 4 * L.re + τ * (L.re / 4) := by
    intro τ
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofNat_re]; ring
  have hre2 : ∀ τ : ℝ, (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re = (1 - τ) * (L.re / 4) := by
    intro τ
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofNat_re]; ring
  have hc1 : Continuous (fun τ : ℝ => ((L - L / 4) + (τ : ℂ) * (L / 4)).re) := by
    have : (fun τ : ℝ => ((L - L / 4) + (τ : ℂ) * (L / 4)).re) = fun τ => 3 / 4 * L.re + τ * (L.re / 4) :=
      funext hre1
    rw [this]; fun_prop
  have hc2 : Continuous (fun τ : ℝ => (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re) := by
    have : (fun τ : ℝ => (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re) = fun τ => (1 - τ) * (L.re / 4) :=
      funext hre2
    rw [this]; fun_prop
  have hFc : Continuous (fun τ : ℝ => a * (Real.exp (-(f * ((L - L / 4) + (τ : ℂ) * (L / 4)).re)) +
      Real.exp (-(f * (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re)))) := by
    have h1 : Continuous (fun τ : ℝ => Real.exp (-(f * ((L - L / 4) + (τ : ℂ) * (L / 4)).re))) :=
      (continuous_const.mul hc1).neg.rexp
    have h2 : Continuous (fun τ : ℝ => Real.exp (-(f * (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re))) :=
      (continuous_const.mul hc2).neg.rexp
    exact continuous_const.mul (h1.add h2)
  have hec : Continuous (fun τ : ℝ => Real.exp (-(b * (1 - τ)))) := by fun_prop
  have hle : ∀ τ ∈ Icc (0 : ℝ) 1, a * (Real.exp (-(f * ((L - L / 4) + (τ : ℂ) * (L / 4)).re)) +
      Real.exp (-(f * (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re))) ≤
      a * (Real.exp (-b) + Real.exp (-(b * (1 - τ)))) := by
    intro τ hτ
    obtain ⟨h0, h1⟩ := hτ
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ha0
    · refine Real.exp_le_exp.2 ?_
      rw [hre1, hb]
      have : 0 ≤ τ * (L.re / 4) := by positivity
      nlinarith
    · refine le_of_eq ?_
      rw [hre2, hb]; ring_nf
  have hmono : (∫ τ in (0 : ℝ)..1, a * (Real.exp (-(f * ((L - L / 4) + (τ : ℂ) * (L / 4)).re)) +
        Real.exp (-(f * (L - ((L - L / 4) + (τ : ℂ) * (L / 4))).re)))) ≤
      ∫ τ in (0 : ℝ)..1, a * (Real.exp (-b) + Real.exp (-(b * (1 - τ)))) := intervalIntegral.integral_mono_on zero_le_one (hFc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((continuous_const.mul (continuous_const.add hec)).intervalIntegrable (μ := MeasureTheory.volume) 0 1) hle
  have hcalc : ∫ τ in (0 : ℝ)..1, a * (Real.exp (-b) + Real.exp (-(b * (1 - τ)))) =
      a * Real.exp (-b) + a * ∫ τ in (0 : ℝ)..1, Real.exp (-(b * (1 - τ))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (hec.intervalIntegrable 0 1), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]; ring
  have hI := integral_exp_neg_mul_one_sub_le hb0
  have hEb : Real.exp (-b) ≤ 1 / b := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hb0 (by linarith [Real.add_one_le_exp b])
  have hab : a / b ≤ 19 / f := by
    rw [div_le_div_iff₀ hb0 (by positivity), hb]
    nlinarith
  have h1 : a * Real.exp (-b) ≤ a / b := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hEb ha0
  have h2 : a * ∫ τ in (0 : ℝ)..1, Real.exp (-(b * (1 - τ))) ≤ a / b := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hI ha0
  have h3 : 19 / f + 19 / f ≤ 64 / f := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hf.le
  linarith [hmono, hcalc]

set_option maxHeartbeats 4000000 in
include h in
/-- The transition along the straight path (`lem:mixed-fast-transition`, `08-mixed.tex:931–1006`, straight clocks
`08-mixed.tex:282–284`): the continued passage is within `K e^{-(N - δ) Re W}` of the charge terms below `N`. -/
private theorem ftStraightR (P : MixedFastPassage S) (N δ : ℝ) (hN0 : 0 < N) (hδ : 0 < δ) :
    ∃ K₀ K : ℝ, 6 ≤ K₀ ∧ 0 ≤ K ∧ ∀ (Nc : ℕ) (hN : 1 ≤ Nc) (L W : ℂ) (pt : MixedCoefficientPoint S),
      ((W / L, 0, pt.2.2.2) : MixedChartParameter S) ∈
        mixedFastChartDomain S Nc (3 * ⌈N⌉₊ + 3) (4 * Φ.parameterRadius) →
      1 ≤ (2 + ‖L‖) * |(W / L).im| → K₀ ≤ ‖W / L‖ →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius →
      ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 → ‖pt.2.2.1‖ ≤ Φ.stateRadius → pt ∈ mixedFastOuterBox S →
      ‖L‖ < 19 * L.re →
      K₀ * Real.log (2 + ‖L‖) ≤ L.re → K₀ * Real.log (2 + ‖W / L‖) ≤ W.re →
      K₀ * Real.log (2 + ‖L‖) ≤ W.re → N * W.re ≤ Nc * L.re / 8 →
      ‖P.output (L, W) pt - ∑ j ∈ Finset.range ⌈N⌉₊, ftChargeAt Φ Nc hN j (W / L) L pt‖ ≤
        K * Real.exp (-((N - δ) * W.re)) := by
  obtain ⟨K₁, K, hK₁, hK, hcore⟩ := ftCore_symR h Φ N δ hN0 hδ
  have hf := S.fastLower_positive
  have hT := P.threshold_large
  have hoff := P.offset_large
  set K₀ := K₁ + 8 / S.fastLower + 2 * P.threshold with hK₀
  have hf8 : 0 ≤ 8 / S.fastLower := by positivity
  refine ⟨K₀, K, by linarith, hK, ?_⟩
  intro Nc hN L W pt hx₀ hIm hcK hη hpt hv hbox hLn hLlog hWc hWL hdepth
  have hlPL : 1 / 2 ≤ Real.log (2 + ‖L‖) := ftLog_ge_half (by have := norm_nonneg L; linarith)
  have hlPL0 : 0 ≤ Real.log (2 + ‖L‖) := by linarith
  have hK₀0 : 0 ≤ K₀ := by linarith
  have hReL : K₀ / 2 ≤ L.re := by have := mul_le_mul_of_nonneg_left hlPL hK₀0; linarith
  have hReW : K₀ / 2 ≤ W.re := by have := mul_le_mul_of_nonneg_left hlPL hK₀0; linarith
  have hL0 : 0 < L.re := by linarith
  have hLne : L ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hL0; exact lt_irrefl _ hL0
  have hcL : W / L * L = W := div_mul_cancel₀ W hLne
  -- the straight solution
  have hclk : (L, W) ∈ mixedFastStraightClocks (P.threshold / 2) 17 := by
    refine ⟨by show P.threshold / 2 < L.re; linarith, by show ‖L‖ < (2 + 17) * L.re; linarith,
      by show P.threshold / 2 < W.re; linarith⟩
  obtain ⟨z, hz0, hz1, hzs⟩ := P.straight_solution (L, W) hclk pt hbox
  have hseg := ftSegment_of_real_time h hLne hzs
  obtain ⟨ζ₀, ζ₁, ζ₂, hs₀, hs₁, hs₂, he₀, hj₁, hj₂, he₂⟩ := ftStraight_split hseg
  -- the path data
  have hθre : (L / 4).re = L.re / 4 := Complex.div_ofNat_re L 4
  have hθn : ‖L / 4‖ = ‖L‖ / 4 := by rw [norm_div, Complex.norm_ofNat]
  have hm₀ : 0 ≤ (W / L * (L / 4)).re := by
    rw [show W / L * (L / 4) = W / L * L / 4 by ring, hcL, Complex.div_ofNat_re]; linarith
  have hm₁ : 0 ≤ (W / L * (L - 2 * (L / 4))).re := by
    rw [show W / L * (L - 2 * (L / 4)) = W / L * L / 2 by ring, hcL, Complex.div_ofNat_re]; linarith
  have hexpL : ‖L‖ * Real.exp (-(S.fastLower * (L / 4).re)) ≤ 1 := by
    rw [hθre]
    have hln : ‖L‖ ≤ Real.exp (S.fastLower * (L.re / 4)) := by
      have h1 : Real.log (2 + ‖L‖) ≤ S.fastLower * (L.re / 4) := by
        have h2 : 8 ≤ K₀ * S.fastLower := by
          have : 8 / S.fastLower ≤ K₀ := by linarith
          rwa [div_le_iff₀ hf] at this
        have h3 := mul_le_mul_of_nonneg_right h2 hlPL0
        have h4 := mul_le_mul_of_nonneg_left hLlog hf.le
        nlinarith
      calc ‖L‖ ≤ 2 + ‖L‖ := by linarith
        _ = Real.exp (Real.log (2 + ‖L‖)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h1
    calc ‖L‖ * Real.exp (-(S.fastLower * (L.re / 4))) ≤ Real.exp (S.fastLower * (L.re / 4)) *
        Real.exp (-(S.fastLower * (L.re / 4))) := mul_le_mul_of_nonneg_right hln (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hI := ftStraight_integral hf hL0 hLn.le
  have hcLre : (W / L * L).re = W.re := by rw [hcL]
  have hlc0 : 0 ≤ Real.log (2 + ‖W / L‖) := Real.log_nonneg (by have := norm_nonneg (W / L); linarith)
  have hK₁₀ : K₁ ≤ K₀ := by linarith
  have hA := mul_le_mul_of_nonneg_right hK₁₀ hlPL0
  have hB := mul_le_mul_of_nonneg_right hK₁₀ hlc0
  have hmain := hcore Nc hN (W / L) L (L / 4) pt ζ₀ ζ₁ ζ₂ hx₀ hIm (by linarith) hη hpt hv hs₀ hs₁ hs₂
    (by rw [he₀, hz0]) hj₁ hj₂ (by rw [hθre]; linarith) (by rw [hθre]) (by rw [hθn]; linarith [norm_nonneg L])
    (by rw [hθn, hθre]; linarith) hm₀ hm₁ hexpL hI (by linarith) (by rw [hcLre]; linarith)
    (by rw [hcLre]; linarith) (by rw [hcLre]; exact hdepth)
  rw [he₂, hz1, hcLre] at hmain
  exact hmain

end StraightR

/-! ### Library part PL: the transition along the polygon -/

section PolygonR

variable (h : S.damped = true) (Φ : MixedFastChartLibrary S)

include h in
/-- A solution in complex time along a segment is a solution in fast time along the image segment. -/
private theorem ftSegment_of_complex_time {L W : ℂ} (hL : L ≠ 0) {pt : MixedCoefficientPoint S} {ta tb : ℂ}
    {z : ℝ → ℂ} (hz : ∀ τ ∈ Icc (0 : ℝ) 1, ‖z τ‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt z ((tb - ta) * mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) (z τ) pt) (Icc 0 1) τ) :
    FtSegment S L (W / L) pt (L * ta) (L * tb) z := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := hz τ hτ
  refine ⟨h1, ?_⟩
  have e : (L * tb - L * ta) * (-(W / L) * z τ +
      ftG S pt.2.2.2 (ftW S L (L * ta + (τ : ℂ) * (L * tb - L * ta)) pt) (z τ)) =
      (tb - ta) * mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) (z τ) pt := by
    unfold mixedFastFieldC ftG
    rw [ftW_profiles S h L W (ta + (τ : ℂ) * (tb - ta)) pt]
    have e2 : L * ta + (τ : ℂ) * (L * tb - L * ta) = L * (ta + (τ : ℂ) * (tb - ta)) := by ring
    rw [e2]
    field_simp
  rw [e]; exact h2

/-- The integrated layer size along the last side of the polygon. -/
private theorem ftPolygon_integral {f : ℝ} (hf : 0 < f) {L : ℂ} {s : ℝ} (hs : 0 < s) (hsL : 4 * s ≤ L.re) :
    (∫ τ in (0 : ℝ)..1, ‖(s : ℂ)‖ * (Real.exp (-(f * ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re)) +
        Real.exp (-(f * (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re)))) ≤ 64 / f := by
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [hsn]
  set b := f * s with hb
  have hb0 : 0 < b := by positivity
  have hre1 : ∀ τ : ℝ, ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re = L.re - s + τ * s := by
    intro τ
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre2 : ∀ τ : ℝ, (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re = (1 - τ) * s := by
    intro τ
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hc1 : Continuous (fun τ : ℝ => ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re) := by
    have : (fun τ : ℝ => ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re) = fun τ => L.re - s + τ * s := funext hre1
    rw [this]; fun_prop
  have hc2 : Continuous (fun τ : ℝ => (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re) := by
    have : (fun τ : ℝ => (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re) = fun τ => (1 - τ) * s := funext hre2
    rw [this]; fun_prop
  have hFc : Continuous (fun τ : ℝ => s * (Real.exp (-(f * ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re)) +
      Real.exp (-(f * (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re)))) := by
    have h1 : Continuous (fun τ : ℝ => Real.exp (-(f * ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re))) :=
      (continuous_const.mul hc1).neg.rexp
    have h2 : Continuous (fun τ : ℝ => Real.exp (-(f * (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re))) :=
      (continuous_const.mul hc2).neg.rexp
    exact continuous_const.mul (h1.add h2)
  set E := Real.exp (-(f * (3 * L.re / 4))) with hE
  have hec : Continuous (fun τ : ℝ => Real.exp (-(b * (1 - τ)))) := by fun_prop
  have hle : ∀ τ ∈ Icc (0 : ℝ) 1, s * (Real.exp (-(f * ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re)) +
      Real.exp (-(f * (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re))) ≤
      s * (E + Real.exp (-(b * (1 - τ)))) := by
    intro τ hτ
    obtain ⟨h0, h1⟩ := hτ
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hs.le
    · refine Real.exp_le_exp.2 ?_
      rw [hre1]
      have : 0 ≤ τ * s := by positivity
      have h3 : 3 * L.re / 4 ≤ L.re - s + τ * s := by linarith
      have := mul_le_mul_of_nonneg_left h3 hf.le
      linarith
    · refine le_of_eq ?_
      rw [hre2, hb]; ring_nf
  have hmono : (∫ τ in (0 : ℝ)..1, s * (Real.exp (-(f * ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ)).re)) +
        Real.exp (-(f * (L - ((L - (s : ℂ)) + (τ : ℂ) * (s : ℂ))).re)))) ≤
      ∫ τ in (0 : ℝ)..1, s * (E + Real.exp (-(b * (1 - τ)))) := intervalIntegral.integral_mono_on zero_le_one (hFc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((continuous_const.mul (continuous_const.add hec)).intervalIntegrable (μ := MeasureTheory.volume) 0 1) hle
  have hcalc : ∫ τ in (0 : ℝ)..1, s * (E + Real.exp (-(b * (1 - τ)))) =
      s * E + s * ∫ τ in (0 : ℝ)..1, Real.exp (-(b * (1 - τ))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (hec.intervalIntegrable 0 1), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]; ring
  have hI := integral_exp_neg_mul_one_sub_le hb0
  have hLre : 0 < L.re := by linarith
  have hy : 0 < f * (3 * L.re / 4) := by positivity
  have hEb : E ≤ 1 / (f * (3 * L.re / 4)) := by
    rw [hE, Real.exp_neg, one_div]
    exact inv_anti₀ hy (by linarith [Real.add_one_le_exp (f * (3 * L.re / 4))])
  have h1 : s * E ≤ 1 / f := by
    have h2 : s * E ≤ s * (1 / (f * (3 * L.re / 4))) := mul_le_mul_of_nonneg_left hEb hs.le
    have h3 : s * (1 / (f * (3 * L.re / 4))) ≤ 1 / f := by
      rw [mul_one_div, div_le_div_iff₀ hy hf]; nlinarith
    linarith
  have h2 : s * ∫ τ in (0 : ℝ)..1, Real.exp (-(b * (1 - τ))) ≤ 1 / f := by
    calc s * ∫ τ in (0 : ℝ)..1, Real.exp (-(b * (1 - τ))) ≤ s * (1 / b) := mul_le_mul_of_nonneg_left hI hs.le
      _ = 1 / f := by rw [hb]; field_simp
  have h3 : 1 / f + 1 / f ≤ 64 / f := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hf.le
  linarith [hmono, hcalc]

set_option maxHeartbeats 8000000 in
include h in
/-- The transition along the polygon with symmetric real offsets (`lem:mixed-fast-transition`,
`08-mixed.tex:931–1006`; the polygon `0, s, L - s, L`, `08-mixed.tex:261–297`). -/
private theorem ftPolygonR (P : MixedFastPassage S) (N δ : ℝ) (hN0 : 0 < N) (hδ : 0 < δ) :
    ∃ K₀ K : ℝ, 6 ≤ K₀ ∧ 0 ≤ K ∧ ∀ (Nc : ℕ) (hN : 1 ≤ Nc) (L W : ℂ) (pt : MixedCoefficientPoint S),
      ((W / L, 0, pt.2.2.2) : MixedChartParameter S) ∈
        mixedFastChartDomain S Nc (3 * ⌈N⌉₊ + 3) (4 * Φ.parameterRadius) →
      1 ≤ (2 + ‖L‖) * |(W / L).im| → K₀ ≤ ‖W / L‖ →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius →
      ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 → ‖pt.2.2.1‖ ≤ Φ.stateRadius → pt ∈ mixedFastOuterBox S →
      0 < (W * (starRingEnd ℂ) L).re → K₀ * Real.log (2 + ‖L‖) * ‖W‖ ≤ ‖L‖ * W.re →
      K₀ * Real.log (2 + ‖L‖) ≤ L.re → K₀ * Real.log (2 + ‖W / L‖) ≤ W.re →
      K₀ * Real.log (2 + ‖L‖) ≤ W.re → N * W.re ≤ Nc * L.re / 8 →
      ‖P.output (L, W) pt - ∑ j ∈ Finset.range ⌈N⌉₊, ftChargeAt Φ Nc hN j (W / L) L pt‖ ≤
        K * Real.exp (-((N - δ) * W.re)) := by
  obtain ⟨K₁, K, hK₁, hK, hcore⟩ := ftCore_symR h Φ N δ hN0 hδ
  have hf := S.fastLower_positive
  have hT := P.threshold_large
  have hoff := P.offset_large
  set K₀ := K₁ + 64 / S.fastLower + 2 * S.fastLower + 2 * P.threshold + 2 * P.offset with hK₀
  have hf64 : 0 ≤ 64 / S.fastLower := by positivity
  refine ⟨K₀, K, by linarith, hK, ?_⟩
  intro Nc hN L W pt hx₀ hIm hcK hη hpt hv hbox hpos hang hLlog hWc hWL hdepth
  set ls := Real.log (2 + ‖L‖) with hls
  have hlPL : 1 / 2 ≤ ls := ftLog_ge_half (by have := norm_nonneg L; linarith)
  have hlPL0 : 0 ≤ ls := by linarith
  have hK₀0 : 0 ≤ K₀ := by linarith
  have hReL : K₀ / 2 ≤ L.re := by have := mul_le_mul_of_nonneg_left hlPL hK₀0; linarith
  have hReW : K₀ / 2 ≤ W.re := by have := mul_le_mul_of_nonneg_left hlPL hK₀0; linarith
  have hL0 : 0 < L.re := by linarith
  have hnL : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hnL0 : 0 < ‖L‖ := by linarith
  have hLne : L ≠ 0 := norm_pos_iff.mp hnL0
  have hcL : W / L * L = W := div_mul_cancel₀ W hLne
  have hcLre : (W / L * L).re = W.re := by rw [hcL]
  -- the homogeneous action
  have hcre : 0 < (W / L).re := by
    have hns : 0 < Complex.normSq L := Complex.normSq_pos.2 hLne
    have e : (W / L).re = (W * (starRingEnd ℂ) L).re / Complex.normSq L := by
      rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, ← add_div]; ring
    rw [e]; exact div_pos hpos hns
  have hcn : ‖W / L‖ = ‖W‖ / ‖L‖ := norm_div W L
  have hcren : (W / L).re ≤ ‖W‖ / ‖L‖ := hcn ▸ Complex.re_le_norm _
  -- the offsets
  set s : ℝ := 8 / S.fastLower * ls with hsdef
  have hs0 : 0 < s := by
    have : 0 < ls := by linarith
    positivity
  have hf8 : S.fastLower * (8 / S.fastLower) = 8 := by field_simp [hf.ne']
  have hfs : S.fastLower * s = 8 * ls := by rw [hsdef, ← mul_assoc, hf8]
  have h4s : 4 * s < L.re := by
    have e : 4 * s = 32 / S.fastLower * ls := by rw [hsdef]; ring
    have h1 : 32 / S.fastLower * ls < 64 / S.fastLower * ls := by
      have : 32 / S.fastLower < 64 / S.fastLower := div_lt_div_of_pos_right (by norm_num) hf
      exact mul_lt_mul_of_pos_right this (by linarith)
    have h2 : 64 / S.fastLower * ls ≤ K₀ * ls := mul_le_mul_of_nonneg_right (by linarith) hlPL0
    linarith
  have h2sc : 2 * s * (W / L).re ≤ W.re / 2 := by
    have hW0 : 0 ≤ ‖W‖ := norm_nonneg W
    have h1 : 2 * s * (W / L).re ≤ 2 * s * (‖W‖ / ‖L‖) := mul_le_mul_of_nonneg_left hcren (by positivity)
    have h2 : ls * ‖W‖ ≤ W.re / K₀ * ‖L‖ := by
      have hK₀p : 0 < K₀ := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hK₀p]; linarith
    have h3 : 2 * s * (‖W‖ / ‖L‖) = 16 / S.fastLower * (ls * ‖W‖) / ‖L‖ := by rw [hsdef]; ring
    have h4 : 16 / S.fastLower * (ls * ‖W‖) / ‖L‖ ≤ 16 / S.fastLower * (W.re / K₀) := by
      rw [div_le_iff₀ hnL0]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 / S.fastLower)
      linarith
    have h5 : 16 / S.fastLower * (W.re / K₀) ≤ W.re / 2 := by
      have hK₀p : 0 < K₀ := by linarith
      have hWre : 0 ≤ W.re := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ hK₀p (by norm_num)]
      have h6 : 16 / S.fastLower * 2 ≤ K₀ := by
        have : 16 / S.fastLower * 2 = 32 / S.fastLower := by ring
        rw [this]
        have : 32 / S.fastLower ≤ 64 / S.fastLower := div_le_div_of_nonneg_right (by norm_num) hf.le
        linarith
      have := mul_le_mul_of_nonneg_right h6 hWre
      linarith
    linarith
  have hσ : MixedFastPolygonOK S L W ((s : ℂ), (s : ℂ)) := by
    refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 0 < (W / L * (s : ℂ)).re
      rw [Complex.re_mul_ofReal]; positivity
    · show 0 < (W / L * (s : ℂ)).re
      rw [Complex.re_mul_ofReal]; positivity
    · show 0 < (W - W / L * ((s : ℂ) + (s : ℂ))).re
      rw [Complex.sub_re, show (s : ℂ) + (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
      linarith
    · show 2 * |(s : ℂ).im| < (s : ℂ).re
      simp [hs0]
    · show 2 * |(s : ℂ).im| < (s : ℂ).re
      simp [hs0]
    · show 4 / S.fastLower * Real.log (‖L‖ + 2) < (s : ℂ).re
      rw [Complex.ofReal_re, hsdef, add_comm ‖L‖ 2, ← hls]
      have : 4 / S.fastLower < 8 / S.fastLower := div_lt_div_of_pos_right (by norm_num) hf
      exact mul_lt_mul_of_pos_right this (by linarith)
    · show 4 / S.fastLower * Real.log (‖L‖ + 2) < (s : ℂ).re
      rw [Complex.ofReal_re, hsdef, add_comm ‖L‖ 2, ← hls]
      have : 4 / S.fastLower < 8 / S.fastLower := div_lt_div_of_pos_right (by norm_num) hf
      exact mul_lt_mul_of_pos_right this (by linarith)
    · show 2 * ((s : ℂ).re + (s : ℂ).re) < L.re
      rw [Complex.ofReal_re]; linarith
  -- the clocks of the polygon
  have hlogL : Real.log ‖L‖ + 1 ≤ 3 * ls := by
    have := Real.log_le_log hnL0 (by linarith : ‖L‖ ≤ 2 + ‖L‖)
    linarith
  have hclk : (L, W) ∈ mixedFastPolygonClocks (P.threshold / 2) (P.offset / 2) 17 := by
    have hTp : 0 < P.threshold := by linarith
    refine ⟨by show P.threshold / 2 < L.re; linarith, by show P.threshold / 2 < W.re; linarith, ?_, ?_, ?_⟩
    · show P.offset / 2 * (Real.log ‖L‖ + 1) < L.re
      have h1 : P.offset / 2 * (Real.log ‖L‖ + 1) ≤ P.offset / 2 * (3 * ls) :=
        mul_le_mul_of_nonneg_left hlogL (by linarith)
      have h2 : 2 * P.offset * ls ≤ K₀ * ls := mul_le_mul_of_nonneg_right (by linarith) hlPL0
      have h3 : 0 < P.offset * ls := mul_pos (by linarith) (by linarith)
      linarith
    · show -17 * (‖(L, W).1‖ + ‖(L, W).2‖) < ((L, W).2 * (starRingEnd ℂ) (L, W).1).re
      have := norm_nonneg W
      show -17 * (‖L‖ + ‖W‖) < (W * (starRingEnd ℂ) L).re
      linarith
    · show P.offset / 2 * (Real.log ‖L‖ + 1) * ‖W‖ < ‖L‖ * W.re + 17 * (‖L‖ + ‖W‖)
      have hW0 := norm_nonneg W
      have h1 : P.offset / 2 * (Real.log ‖L‖ + 1) * ‖W‖ ≤ P.offset / 2 * (3 * ls) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL (by linarith)) hW0
      have h2 : 3 / 2 * P.offset * ls * ‖W‖ ≤ K₀ * ls * ‖W‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlPL0) hW0
      linarith
  -- the polygon solution and the output
  obtain ⟨E, -, hE⟩ := mixedFast_polygon_frozen h
  obtain ⟨z, hz, -⟩ := hE (((L, W), pt), ((s : ℂ), (s : ℂ))) hσ hbox
  have hout := mixedFast_output_eq_polygon h P hclk hbox hσ hpos (by linarith) hz
  obtain ⟨hz0, hj₁, hj₂, hzs⟩ := hz
  have hseg : ∀ i : Fin 3, FtSegment S L (W / L) pt
      (L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) i.castSucc)
      (L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) i.succ) (z i) :=
    fun i => ftSegment_of_complex_time h hLne (hzs i)
  have v0 : L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) (Fin.castSucc (0 : Fin 3)) = 0 := by
    show L * 0 = 0; ring
  have v1 : L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) (Fin.succ (0 : Fin 3)) = (s : ℂ) := by
    show L * ((s : ℂ) / L) = (s : ℂ); rw [mul_div_assoc', mul_div_right_comm, div_self hLne, one_mul]
  have v1' : L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) (Fin.castSucc (1 : Fin 3)) = (s : ℂ) := by
    show L * ((s : ℂ) / L) = (s : ℂ); rw [mul_div_assoc', mul_div_right_comm, div_self hLne, one_mul]
  have v2 : L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) (Fin.succ (1 : Fin 3)) = L - (s : ℂ) := by
    show L * (1 - (s : ℂ) / L) = L - (s : ℂ)
    rw [mul_sub, mul_one, mul_div_assoc', mul_div_right_comm, div_self hLne, one_mul]
  have v2' : L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) (Fin.castSucc (2 : Fin 3)) = L - (s : ℂ) := by
    show L * (1 - (s : ℂ) / L) = L - (s : ℂ)
    rw [mul_sub, mul_one, mul_div_assoc', mul_div_right_comm, div_self hLne, one_mul]
  have v3 : L * mixedFastPolygonVertex L ((s : ℂ), (s : ℂ)) (Fin.succ (2 : Fin 3)) = L := by
    show L * 1 = L; ring
  have hs₀ := hseg 0
  have hs₁ := hseg 1
  have hs₂ := hseg 2
  rw [v0, v1] at hs₀
  rw [v1', v2] at hs₁
  rw [v2', v3] at hs₂
  -- the path data
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hm₀ : 0 ≤ (W / L * (s : ℂ)).re := by rw [Complex.re_mul_ofReal]; positivity
  have hm₁ : 0 ≤ (W / L * (L - 2 * (s : ℂ))).re := by
    rw [show W / L * (L - 2 * (s : ℂ)) = W / L * L - W / L * ((2 * s : ℝ) : ℂ) by push_cast; ring,
      Complex.sub_re, hcLre, Complex.re_mul_ofReal]
    linarith
  have hexpL : ‖L‖ * Real.exp (-(S.fastLower * (s : ℂ).re)) ≤ 1 := by
    rw [Complex.ofReal_re, hfs]
    have hln : ‖L‖ ≤ Real.exp (8 * ls) := by
      calc ‖L‖ ≤ 2 + ‖L‖ := by linarith
        _ = Real.exp ls := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc ‖L‖ * Real.exp (-(8 * ls)) ≤ Real.exp (8 * ls) * Real.exp (-(8 * ls)) :=
          mul_le_mul_of_nonneg_right hln (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hI := ftPolygon_integral hf hs0 h4s.le
  have hlc0 : 0 ≤ Real.log (2 + ‖W / L‖) := Real.log_nonneg (by have := norm_nonneg (W / L); linarith)
  have hK₁₀ : K₁ ≤ K₀ := by linarith
  have hA := mul_le_mul_of_nonneg_right hK₁₀ hlPL0
  have hB := mul_le_mul_of_nonneg_right hK₁₀ hlc0
  have hmain := hcore Nc hN (W / L) L (s : ℂ) pt (z 0) (z 1) (z 2) hx₀ hIm (by linarith) hη hpt hv hs₀ hs₁ hs₂
    hz0 hj₁ hj₂ (by rw [Complex.ofReal_re]; exact hs0.le) (by rw [Complex.ofReal_re]; linarith)
    (by rw [hsn]; linarith) (by rw [hsn, Complex.ofReal_re]; linarith) hm₀ hm₁ hexpL hI
    (show K₁ * ls ≤ L.re by linarith) (by rw [hcLre]; linarith) (show K₁ * ls ≤ (W / L * L).re by rw [hcLre]; linarith)
    (by rw [hcLre]; exact hdepth)
  rw [← hout, hcLre] at hmain
  exact hmain

end PolygonR

/-! ### Library part QB: the clocks at the far fringe -/

/-- The phases of the leading band and of a later node at a fringe point: the later phase lags behind by the gap of the
rates, so the two phases differ by less than a right angle and the later cosine is at least a fixed multiple of the
height times the rate gap. -/
private theorem ftPhase_gap {s v θi θn Λi Λn e : ℝ} (hs : s = 1 ∨ s = -1) (hsv : 0 < s * v)
    (hΛn : 0 < Λn) (hΛ : Λn < Λi) (he0 : 0 ≤ e) (he : e ≤ 1 / 4)
    (hi : |θi - v * Λi| ≤ e * |v| * Λi) (hn : |θn - v * Λn| ≤ e * |v| * Λn)
    (hg : |(θi - θn) - v * (Λi - Λn)| ≤ e * |v| * (Λi - Λn))
    (hpi : |θi| < Real.pi / 2) (hpn : |θn| < Real.pi / 2) :
    0 ≤ Real.cos (θi - θn) ∧ (3 / 8 : ℝ) * |v| * (Λi - Λn) ≤ Real.cos θn := by
  have hv : |v| = s * v := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hsv ⊢; exact abs_of_pos hsv
    · have : v < 0 := by linarith
      rw [abs_of_neg this]; ring
  have hsabs : ∀ x : ℝ, |s * x| = |x| := by
    intro x; rcases hs with rfl | rfl <;> simp
  have hslow : ∀ x : ℝ, -|x| ≤ s * x := by
    intro x; have := neg_abs_le (s * x); rw [hsabs] at this; exact this
  have hsup : ∀ x : ℝ, s * x ≤ |x| := by
    intro x; have := le_abs_self (s * x); rw [hsabs] at this; exact this
  have hcos_s : ∀ x : ℝ, Real.cos (s * x) = Real.cos x := by
    intro x; rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hvpos : 0 < |v| := by rw [hv]; exact hsv
  have hgap0 : 0 < Λi - Λn := by linarith
  -- the signed phases
  have hxi : (3 / 4 : ℝ) * |v| * Λi ≤ s * θi := by
    have h1 := hslow (θi - v * Λi)
    have h2 : s * θi = s * (θi - v * Λi) + (s * v) * Λi := by ring
    have h3 : e * |v| * Λi ≤ (1 / 4) * |v| * Λi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) (by linarith)
    rw [h2, ← hv]; linarith
  have hxn : (3 / 4 : ℝ) * |v| * Λn ≤ s * θn := by
    have h1 := hslow (θn - v * Λn)
    have h2 : s * θn = s * (θn - v * Λn) + (s * v) * Λn := by ring
    have h3 : e * |v| * Λn ≤ (1 / 4) * |v| * Λn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hΛn.le
    rw [h2, ← hv]; linarith
  have hxd : (3 / 4 : ℝ) * |v| * (Λi - Λn) ≤ s * θi - s * θn := by
    have h1 := hslow ((θi - θn) - v * (Λi - Λn))
    have h2 : s * θi - s * θn = s * ((θi - θn) - v * (Λi - Λn)) + (s * v) * (Λi - Λn) := by ring
    have h3 : e * |v| * (Λi - Λn) ≤ (1 / 4) * |v| * (Λi - Λn) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hgap0.le
    rw [h2, ← hv]; linarith
  have hxi_up : s * θi < Real.pi / 2 := (hsup θi).trans_lt hpi
  have hxn_pos : 0 < s * θn := lt_of_lt_of_le (by have := mul_pos hvpos hΛn; linarith) hxn
  have hxi_pos : 0 < s * θi := lt_of_lt_of_le (by have := mul_pos hvpos (hΛn.trans hΛ); linarith) hxi
  have hxn_up : s * θn < Real.pi / 2 := (hsup θn).trans_lt hpn
  constructor
  · rw [← hcos_s (θi - θn), mul_sub]
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  · set y : ℝ := (3 / 4 : ℝ) * |v| * (Λi - Λn) with hy
    have hy0 : 0 ≤ y := by positivity
    have hyle : y ≤ Real.pi / 2 := by linarith
    have hcos1 : Real.cos (Real.pi / 2 - y) ≤ Real.cos (s * θn) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hxn_pos.le (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_two_sub, hcos_s] at hcos1
    have hsin := Real.mul_le_sin hy0 hyle
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    have : (3 / 8 : ℝ) * |v| * (Λi - Λn) = (1 / 2) * y := by rw [hy]; ring
    rw [this]
    have h3 : (1 / 2 : ℝ) * y ≤ 2 / Real.pi * y := mul_le_mul_of_nonneg_right h2pi hy0
    linarith

/-- A clock near `A₁ e^f` whose real part is at most `3/2` times `A₁ Re e^f` has cosine at most twice that of `f`. -/
private theorem ftCosW_le {W f : ℂ} {A₁ c : ℝ} (hA₁ : 0 < A₁)
    (hW : ‖W - (A₁ : ℂ) * Complex.exp f‖ ≤ (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f‖)
    (hre : W.re ≤ (3 / 2 : ℝ) * A₁ * (Complex.exp f).re) (hcos : Real.cos f.im ≤ c) (hc : 0 ≤ c) :
    W.re ≤ 2 * c * ‖W‖ := by
  have hnorm : ‖(A₁ : ℂ) * Complex.exp f‖ = A₁ * Real.exp f.re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hWlow : (31 / 32 : ℝ) * (A₁ * Real.exp f.re) ≤ ‖W‖ := by
    have h := norm_sub_norm_le ((A₁ : ℂ) * Complex.exp f) W
    rw [norm_sub_rev] at h
    rw [hnorm] at h hW
    linarith
  have hexpre : (Complex.exp f).re = Real.exp f.re * Real.cos f.im := Complex.exp_re f
  have hE : 0 < Real.exp f.re := Real.exp_pos _
  have h1 : (Complex.exp f).re ≤ Real.exp f.re * c := by
    rw [hexpre]; exact mul_le_mul_of_nonneg_left hcos hE.le
  have h2 : W.re ≤ (3 / 2 : ℝ) * A₁ * (Real.exp f.re * c) :=
    hre.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 : (3 / 2 : ℝ) * A₁ * (Real.exp f.re * c) ≤ 2 * c * ((31 / 32 : ℝ) * (A₁ * Real.exp f.re)) := by
    have : 0 ≤ c * (A₁ * Real.exp f.re) := mul_nonneg hc (by positivity)
    nlinarith
  have h4 : 2 * c * ((31 / 32 : ℝ) * (A₁ * Real.exp f.re)) ≤ 2 * c * ‖W‖ :=
    mul_le_mul_of_nonneg_left hWlow (by positivity)
  linarith

/-- A clock near `A₀ e^g` with real part at least `A₀/2 Re e^g - R₀` has cosine at least `q / 5` when `cos (Im g) ≥ q`
and `R₀ ≤ A₀/4 e^{Re g} q`. -/
private theorem ftCosL_ge {L g : ℂ} {A₀ q R₀ : ℝ} (hA₀ : 0 < A₀)
    (hL : ‖L - (A₀ : ℂ) * Complex.exp g‖ ≤ (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp g‖)
    (hre : A₀ / 2 * (Complex.exp g).re - R₀ ≤ L.re) (hcos : q ≤ Real.cos g.im)
    (hR₀ : R₀ ≤ A₀ / 4 * Real.exp g.re * q) (hq : 0 ≤ q) :
    q * ‖L‖ ≤ 5 * L.re := by
  have hnorm : ‖(A₀ : ℂ) * Complex.exp g‖ = A₀ * Real.exp g.re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hLup : ‖L‖ ≤ (33 / 32 : ℝ) * (A₀ * Real.exp g.re) := by
    have h := norm_le_insert' L ((A₀ : ℂ) * Complex.exp g)
    rw [hnorm] at h hL
    linarith
  have hexpre : (Complex.exp g).re = Real.exp g.re * Real.cos g.im := Complex.exp_re g
  have hE : 0 < Real.exp g.re := Real.exp_pos _
  have h1 : Real.exp g.re * q ≤ (Complex.exp g).re := by
    rw [hexpre]; exact mul_le_mul_of_nonneg_left hcos hE.le
  have h2 : A₀ / 4 * Real.exp g.re * q ≤ L.re := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ A₀ / 2)
    nlinarith
  have h3 : q * ‖L‖ ≤ q * ((33 / 32 : ℝ) * (A₀ * Real.exp g.re)) := mul_le_mul_of_nonneg_left hLup hq
  have h4 : 0 ≤ q * (A₀ * Real.exp g.re) := mul_nonneg hq (by positivity)
  nlinarith

/-- The cosine gap from the two cosine bounds. -/
private theorem ftGap_final {L W : ℂ} {K₁ η c q : ℝ} (hK : 0 ≤ K₁) (hη : 0 ≤ η)
    (hW : W.re ≤ 2 * c * ‖W‖) (hL : q * ‖L‖ ≤ 5 * L.re) (hcq : 10 * K₁ * c ≤ η * q) :
    K₁ * ‖L‖ * W.re ≤ η * ‖W‖ * L.re := by
  have hL0 := norm_nonneg L
  have hW0 := norm_nonneg W
  have h1 : K₁ * ‖L‖ * W.re ≤ K₁ * ‖L‖ * (2 * c * ‖W‖) :=
    mul_le_mul_of_nonneg_left hW (mul_nonneg hK hL0)
  have h2 : K₁ * ‖L‖ * (2 * c * ‖W‖) = (10 * K₁ * c) * (‖L‖ * ‖W‖) / 5 := by ring
  have h3 : (10 * K₁ * c) * (‖L‖ * ‖W‖) ≤ (η * q) * (‖L‖ * ‖W‖) :=
    mul_le_mul_of_nonneg_right hcq (mul_nonneg hL0 hW0)
  have h4 : (η * q) * (‖L‖ * ‖W‖) = (η * ‖W‖) * (q * ‖L‖) := by ring
  have h5 : (η * ‖W‖) * (q * ‖L‖) ≤ (η * ‖W‖) * (5 * L.re) :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg hη hW0)
  nlinarith

/-- The arithmetic of the non-straight case: the rate gap pays the cosine bound of `W`, and the cosine lower bound of
`L` is at least `1 / (4 Λ_n)`. -/
private theorem ftNonStraight_q {v Λi Λn K' E' η εi : ℝ} (hη : 0 < η) (hΛn : 0 < Λn) (hΛ : Λn < Λi)
    (hvΛn : 4 * Real.pi / 15 < |v| * Λn) (hgap : 1 + 100 * K' * E' / η ≤ Λi - Λn)
    (hε : εi ≤ E') (hK' : 0 ≤ K') (hE' : 0 ≤ E') :
    10 * K' * (2 * εi / Λi) ≤ η * ((3 / 8 : ℝ) * |v| * (Λi - Λn)) ∧
      1 / (5 * Λn) ≤ (3 / 8 : ℝ) * |v| * (Λi - Λn) := by
  have hΛi : 0 < Λi := hΛn.trans hΛ
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hvi : 4 * Real.pi / 15 ≤ |v| * Λi :=
    hvΛn.le.trans (mul_le_mul_of_nonneg_left hΛ.le hv0)
  have h08 : (8 / 15 : ℝ) ≤ |v| * Λi := by linarith
  have hE80 : 100 * K' * E' / η ≤ Λi - Λn := by linarith
  have hE80' : 100 * K' * E' ≤ η * (Λi - Λn) := by
    have := (div_le_iff₀ hη).mp hE80; linarith
  have hgap1 : 1 ≤ Λi - Λn := by
    have : 0 ≤ 100 * K' * E' / η := by positivity
    linarith
  constructor
  · rw [show 10 * K' * (2 * εi / Λi) = 20 * K' * εi / Λi by ring, div_le_iff₀ hΛi]
    have h1 : 20 * K' * εi ≤ 20 * K' * E' := by nlinarith
    have h2 : η * ((3 / 8 : ℝ) * |v| * (Λi - Λn)) * Λi = (3 / 8 : ℝ) * η * (|v| * Λi) * (Λi - Λn) := by ring
    rw [h2]
    have h3 : (3 / 8 : ℝ) * η * (8 / 15) * (Λi - Λn) ≤ (3 / 8 : ℝ) * η * (|v| * Λi) * (Λi - Λn) := by
      have hgp : 0 ≤ Λi - Λn := by linarith
      have := mul_le_mul_of_nonneg_right h08 (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 / 8 * η) hgp)
      nlinarith
    nlinarith
  · have hvn : 4 * Real.pi / 15 / Λn < |v| := (div_lt_iff₀ hΛn).mpr hvΛn
    have h1 : 1 / (5 * Λn) ≤ (3 / 8 : ℝ) * (4 * Real.pi / 15 / Λn) := by
      rw [show (3 / 8 : ℝ) * (4 * Real.pi / 15 / Λn) = (Real.pi / 10) / Λn by ring,
        show 1 / (5 * Λn) = (1 / 5) / Λn by ring]
      exact div_le_div_of_nonneg_right (by linarith) hΛn.le
    have h2 : (3 / 8 : ℝ) * (4 * Real.pi / 15 / Λn) ≤ (3 / 8 : ℝ) * |v| := by linarith
    have h3 : (3 / 8 : ℝ) * |v| ≤ (3 / 8 : ℝ) * |v| * (Λi - Λn) := by
      have := mul_le_mul_of_nonneg_left hgap1 (by positivity : (0 : ℝ) ≤ 3 / 8 * |v|)
      linarith
    linarith

/-- The logarithmic sizes of the clocks are paid by the real part of `W`. -/
private theorem ftLogs_le_re {ℓ K' Clog A₁ Wre : ℝ} {p : ℕ} (hℓ : 1 ≤ ℓ) (hK' : 0 ≤ K') (hClog : 0 ≤ Clog)
    (hA₁ : 0 < A₁)
    (hexp : 4 * K' * (2 + Clog) * 2 ^ p / A₁ * ℓ ^ (p + 1) ≤ Real.exp ℓ)
    (hW : A₁ * Real.exp ℓ ≤ 4 * (1 + ℓ) ^ p * Wre) :
    K' * (2 * ℓ + Clog) ≤ Wre := by
  have hpow : (1 + ℓ) ^ p ≤ (2 * ℓ) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
  have hpow' : (2 * ℓ) ^ p = 2 ^ p * ℓ ^ p := mul_pow 2 ℓ p
  have hlin : 2 * ℓ + Clog ≤ (2 + Clog) * ℓ := by nlinarith
  have hden : 0 < 4 * (1 + ℓ) ^ p := by positivity
  have hℓp : 0 ≤ ℓ ^ p := by positivity
  have h1 : K' * (2 * ℓ + Clog) * (4 * (1 + ℓ) ^ p) ≤ K' * ((2 + Clog) * ℓ) * (4 * (2 ^ p * ℓ ^ p)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hlin hK') _ (by positivity) (by positivity)
    rw [← hpow']; linarith
  have h2 : K' * ((2 + Clog) * ℓ) * (4 * (2 ^ p * ℓ ^ p)) =
      A₁ * (4 * K' * (2 + Clog) * 2 ^ p / A₁ * ℓ ^ (p + 1)) := by
    field_simp; ring
  have h3 : A₁ * (4 * K' * (2 + Clog) * 2 ^ p / A₁ * ℓ ^ (p + 1)) ≤ A₁ * Real.exp ℓ :=
    mul_le_mul_of_nonneg_left hexp hA₁.le
  have h4 : K' * (2 * ℓ + Clog) * (4 * (1 + ℓ) ^ p) ≤ Wre * (4 * (1 + ℓ) ^ p) := by
    nlinarith
  exact le_of_mul_le_mul_right h4 hden

/-- The exact row tie of the three leading logarithms. -/
private theorem ftLog_tie {P : FreePath F} (B : BandDetermination P) {z : ℂ} (hz : z ∈ B.domain)
    {i nn kk : Fin m} (hi : i ∉ Set.range F.freeNode) (hn : nn ∉ Set.range F.freeNode)
    (hk : kk ∉ Set.range F.freeNode) (htie : F.coefficient i = F.coefficient nn + F.coefficient kk) :
    B.logarithm i z - B.logarithm nn z - B.logarithm kk z =
      B.background z i - B.background z nn - B.background z kk := by
  rw [B.dependency_identity z hz i hi, B.dependency_identity z hz nn hn, B.dependency_identity z hz kk hk, htie]
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The real part of a clock with leading node `lead` from below on the fringe of an earlier band: the later nodes are
small by `later_ratio`. -/
private theorem fringe_clock_re_lower_later {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j lead : Fin m}
    {z : ℂ} (hjl : j < lead) (hz : z ∈ (G.room sign j).fringe)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    (herr : G.error.value z.re * (∑ q : Fin m, |c q|) ≤ c lead / 2)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀) :
    c lead / 2 * ((G.determination sign j).scale lead z).re - R₀ ≤
      (∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem).re := by
  classical
  let Z : Fin m → ℂ := fun l => (G.determination sign j).scale l z
  have hz_dom : z ∈ (G.room sign j).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hz
  have hZre_nn : ∀ l, j ≤ l → 0 ≤ (Z l).re := by
    intro l hl
    have href := G.reference_positive sign j l z.re hz_dom.1
    have hden : 0 < (1 + P.referenceLog l z.re) ^ G.bufferPower := pow_pos (by linarith) _
    exact (div_pos (Real.exp_pos _) hden).le.trans (G.retained_buffer sign j l z hl hz_dom)
  have herr0 : 0 ≤ G.error.value z.re := G.error.nonnegative _
  have hlead_nn : 0 ≤ (Z lead).re := hZre_nn lead hjl.le
  have hterm : ∀ l ∈ Finset.univ.filter (lead < ·),
      -(|c l| * (G.error.value z.re * (Z lead).re)) ≤ ((c l : ℂ) * Z l).re := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hlat : (Z l).re ≤ G.error.value z.re * (Z lead).re := G.later_ratio sign j lead l z hjl hl hz
    have hnn : 0 ≤ (Z l).re := hZre_nn l (hjl.le.trans hl.le)
    rw [Complex.re_ofReal_mul]
    have h1 : -|c l| * (Z l).re ≤ c l * (Z l).re :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) hnn
    have h2 : |c l| * (Z l).re ≤ |c l| * (G.error.value z.re * (Z lead).re) :=
      mul_le_mul_of_nonneg_left hlat (abs_nonneg _)
    linarith
  have hsum_le : ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * (G.error.value z.re * (Z lead).re) ≤
      (∑ q : Fin m, |c q|) * (G.error.value z.re * (Z lead).re) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_univ_sum_of_nonneg (fun l => mul_nonneg (abs_nonneg _) (mul_nonneg herr0 hlead_nn))
  have hsum_re : -((∑ q : Fin m, |c q|) * (G.error.value z.re * (Z lead).re)) ≤
      (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l).re := by
    rw [Complex.re_sum]
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib] at this
    linarith
  have hprod : (∑ q : Fin m, |c q|) * (G.error.value z.re * (Z lead).re) ≤ c lead / 2 * (Z lead).re := by
    have := mul_le_mul_of_nonneg_right herr hlead_nn
    nlinarith
  have hrem_re : -R₀ ≤ rem.re := (neg_le_neg hrem).trans (neg_le_of_abs_le (Complex.abs_re_le_norm rem))
  have hsplit := sum_leading_split_local c lead hlow Z
  change c lead / 2 * (Z lead).re - R₀ ≤ (∑ l : Fin m, (c l : ℂ) * Z l + rem).re
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  nlinarith

/-- The real part of a clock from above by its leading and later real parts. -/
private theorem ftSum_re_le (c : Space m) (lead : Fin m) (hlow : ∀ l, l < lead → c l = 0) (Z : Fin m → ℂ)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀) (hZ : ∀ l, lead < l → 0 ≤ (Z l).re) :
    (∑ l : Fin m, (c l : ℂ) * Z l + rem).re ≤
      c lead * (Z lead).re + ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * (Z l).re + R₀ := by
  classical
  have hsplit := sum_leading_split_local c lead hlow Z
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  have h1 : ∑ l ∈ Finset.univ.filter (lead < ·), ((c l : ℂ) * Z l).re ≤
      ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * (Z l).re := by
    apply Finset.sum_le_sum
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hZ l hl)
  have h2 : rem.re ≤ R₀ := (Complex.re_le_norm rem).trans hrem
  linarith

/-! ### Library part QC: the cosine gap at the far fringe -/

/-- Off the straight sector the two leading phases differ by at most sixty degrees. -/
private theorem ftPhase_half {s v θi θn Λi Λn e : ℝ} (hs : s = 1 ∨ s = -1) (hsv : 0 < s * v)
    (hΛn : 0 < Λn) (hΛ : Λn < Λi) (he : e ≤ 1 / 4)
    (hn : |θn - v * Λn| ≤ e * |v| * Λn)
    (hg : |(θi - θn) - v * (Λi - Λn)| ≤ e * |v| * (Λi - Λn))
    (hpi : |θi| < Real.pi / 2) (hvΛn : 4 * Real.pi / 15 < |v| * Λn) :
    1 / 2 ≤ Real.cos (θi - θn) := by
  have hv : |v| = s * v := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hsv ⊢; exact abs_of_pos hsv
    · have : v < 0 := by linarith
      rw [abs_of_neg this]; ring
  have hsabs : ∀ x : ℝ, |s * x| = |x| := by
    intro x; rcases hs with rfl | rfl <;> simp
  have hslow : ∀ x : ℝ, -|x| ≤ s * x := by
    intro x; have := neg_abs_le (s * x); rw [hsabs] at this; exact this
  have hsup : ∀ x : ℝ, s * x ≤ |x| := by
    intro x; have := le_abs_self (s * x); rw [hsabs] at this; exact this
  have hcos_s : ∀ x : ℝ, Real.cos (s * x) = Real.cos x := by
    intro x; rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hvpos : 0 < |v| := by rw [hv]; exact hsv
  have hgap0 : 0 < Λi - Λn := by linarith
  have hxn : (3 / 4 : ℝ) * |v| * Λn ≤ s * θn := by
    have h1 := hslow (θn - v * Λn)
    have h2 : s * θn = s * (θn - v * Λn) + (s * v) * Λn := by ring
    have h3 : e * |v| * Λn ≤ (1 / 4) * |v| * Λn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hΛn.le
    rw [h2, ← hv]; linarith
  have hxd : (3 / 4 : ℝ) * |v| * (Λi - Λn) ≤ s * θi - s * θn := by
    have h1 := hslow ((θi - θn) - v * (Λi - Λn))
    have h2 : s * θi - s * θn = s * ((θi - θn) - v * (Λi - Λn)) + (s * v) * (Λi - Λn) := by ring
    have h3 : e * |v| * (Λi - Λn) ≤ (1 / 4) * |v| * (Λi - Λn) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hvpos.le) hgap0.le
    rw [h2, ← hv]; linarith
  have hxi_up : s * θi < Real.pi / 2 := (hsup θi).trans_lt hpi
  have hd0 : 0 ≤ s * θi - s * θn := le_trans (by positivity) hxd
  have hd_up : s * θi - s * θn ≤ Real.pi / 3 := by
    have : (3 / 4 : ℝ) * (4 * Real.pi / 15) ≤ (3 / 4 : ℝ) * |v| * Λn := by
      have := mul_le_mul_of_nonneg_left hvΛn.le (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
    have hpi0 := Real.pi_pos
    linarith
  rw [← hcos_s (θi - θn), mul_sub, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos]) hd_up

/-- The clock facts at a far fringe point of the leading band: the two clocks lie within a right angle and a quarter,
the cosine of `W` is at most `η / K₁` times that of `L`, the ratio is large and comparable to the bin modulus, and the
logarithmic sizes of the clocks are paid by `Re W`. Source: `08-mixed.tex:100–160,918–1006`. -/
private def FastFringeClocks {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) (K₁ η : ℝ) (x : ComplexSpace (n + k)) : Prop :=
  -(‖((fastChartData A).point x).1.2‖ * ‖((fastChartData A).point x).1.1‖ / 4) ≤
      (((fastChartData A).point x).1.2 * (starRingEnd ℂ) ((fastChartData A).point x).1.1).re ∧
    K₁ * ‖((fastChartData A).point x).1.1‖ * ((fastChartData A).point x).1.2.re ≤
      η * ‖((fastChartData A).point x).1.2‖ * ((fastChartData A).point x).1.1.re ∧
    K₁ ≤ ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ ∧
    K₁ * (Real.log (2 + ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖) +
        Real.log (2 + ‖((fastChartData A).point x).1.1‖)) ≤ ((fastChartData A).point x).1.2.re ∧
    (31 / 33 : ℝ) * (g.leadingCoeff 1 / g.leadingCoeff 0) * Real.exp (-(3 * κ.backgroundBound)) *
        binModulus (fastExtension D) g.ratioNode x ≤
      ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ ∧
    ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ ≤
      (33 / 31 : ℝ) * (g.leadingCoeff 1 / g.leadingCoeff 0) * Real.exp (3 * κ.backgroundBound) *
        binModulus (fastExtension D) g.ratioNode x ∧
    (‖((fastChartData A).point x).1.1‖ < (5 / 2 : ℝ) * ((fastChartData A).point x).1.1.re ∨
      ‖((fastChartData A).point x).1.2‖ * ‖((fastChartData A).point x).1.1‖ / 4 ≤
        (((fastChartData A).point x).1.2 * (starRingEnd ℂ) ((fastChartData A).point x).1.1).re)

set_option maxHeartbeats 4000000 in
/-- The fringe cosine gap: far ready fringe points of the leading band satisfy the clock facts `FastFringeClocks` for
any fixed `K₁` and `η > 0`. Source: `08-mixed.tex:146–149,995–1001` (eq. mixed-cos-gap). -/
private theorem fastFringe_clock_gap {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (K₁ η : ℝ) (hη : 0 < η) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (z : ℂ),
                              z ∈ (T.geometry.room sign (g.leadingNode 1)).fringe → H.Ready T.path z.re →
                                FastFringeClocks g κ K₁ η (T.input z) := by
  intro W hw_extra M p ε
  let i : Fin m := g.leadingNode 1
  let n₀ : Fin m := g.leadingNode 0
  let kk : Fin m := g.ratioNode
  have hm : 0 < m := i.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  have hi_lt_n : i < n₀ := by
    simpa [i, n₀, otherMixedClock] using g.dominant_earlier
  have hi_lt_k : i < kk := g.leading_lt_ratio
  let c₀ : Space m := g.clockRow 0
  let c₁ : Space m := g.clockRow 1
  let A₀ : ℝ := c₀ n₀
  let A₁ : ℝ := c₁ i
  have hA₀_pos : 0 < A₀ := g.leading_pos 0
  have hA₁_pos : 0 < A₁ := g.leading_pos 1
  have hlow₀ : ∀ l, l < n₀ → c₀ l = 0 := g.leading_before 0
  have hlow₁ : ∀ l, l < i → c₁ l = 0 := g.leading_before 1
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_clock_box_bound_local κ
  let M' : ℝ := max M 1
  have hM'1 : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  let K' : ℝ := max K₁ 1
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK₁K' : K₁ ≤ K' := le_max_left _ _
  let E' : ℝ := max (W.maximumJoinEpsilon i) 1
  have hE'1 : 1 ≤ E' := le_max_right _ _
  let Bk : ℝ := κ.backgroundBound
  let Sc₀ : ℝ := ∑ q : Fin m, |c₀ q|
  have hSc₀ : 0 ≤ Sc₀ := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  let e₀ : ℝ := min (1 / 4) (A₀ / (2 * (1 + Sc₀)))
  have he₀_pos : 0 < e₀ := lt_min (by norm_num) (by positivity)
  have hvanishing : ∀ᶠ u : ℝ in atTop, ε.value u < e₀ :=
    ε.tends_zero.eventually (isOpen_Iio.mem_nhds he₀_pos)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanishing
  obtain ⟨H_dom, hH_dom_chart, hH_dom⟩ :=
    chart_primary_dominance (n := n) (k := k) (b := b) (C := D) c₁ i hA₁_pos hlow₁ M' p ε
  let g₀ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₀ q|) / A₀))
  let g₁b : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁))
  let g₁ : ℝ := max g₁b (M' * (1 + 100 * K' * E' / η) + 2)
  let H_gap₀ : RateThreshold m := ⟨laterGapComparisons_local m n₀ g₀⟩
  let H_gap₁ : RateThreshold m := ⟨laterGapComparisons_local m i g₁⟩
  obtain ⟨x_buf, _, hx_buf⟩ := exp_div_one_add_pow_eventually_ge_local' p (4 * R₀ / A₁)
  let Cc : ℝ := (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp (3 * Bk)
  have hBk0 : 0 ≤ Bk := by
    have := κ.box_background _ κ.germ_mem_box i
    exact (norm_nonneg _).trans this
  have hCc_pos : 0 < Cc := by positivity
  let Clog : ℝ := Real.log (2 + Cc * Real.exp 1) + Real.log (2 + 2 * A₀ * Real.exp 1)
  have hClog0 : 0 ≤ Clog := by
    have h1 : 0 ≤ Real.log (2 + Cc * Real.exp 1) := Real.log_nonneg (by
      have : 0 < Cc * Real.exp 1 := by positivity
      linarith)
    have h2 : 0 ≤ Real.log (2 + 2 * A₀ * Real.exp 1) := Real.log_nonneg (by
      have : 0 < 2 * A₀ * Real.exp 1 := by positivity
      linarith)
    linarith
  obtain ⟨x_W, _, hx_W⟩ := exp_ge_mul_pow_eventually_local (p + 1) (4 * K' * (2 + Clog) * 2 ^ p / A₁)
  obtain ⟨x_R, _, hx_R⟩ := exp_ge_mul_pow_eventually_local (p + 1) (20 * Real.exp 1 * R₀ * M' / A₀)
  let x_i : ℝ := max (max (1 + Real.log (max 1 (64 * R₀ / A₁))) x_buf)
    (max x_W (10 * K' * E' * M' / η))
  let x_n : ℝ := max (1 + Real.log (max 1 (64 * R₀ / A₀))) x_R
  let x_k : ℝ := 1 + Real.log (max 1 (K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk))))
  let H_logs : RateThreshold m :=
    ⟨[(RateExpression.logarithm last, Real.exp u₀),
      (RateExpression.logarithm i, x_i),
      (RateExpression.logarithm n₀, x_n),
      (RateExpression.logarithm kk, x_k)]⟩
  have hH_logs_chart : ∀ e ∈ H_logs.comparisons, ChartComparison e := by
    intro e he
    simp only [H_logs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨n₀, rfl⟩
    · exact Or.inl ⟨kk, rfl⟩
  refine ⟨thresholdJoin H_dom (thresholdJoin H_gap₀ (thresholdJoin H_gap₁ H_logs)),
    thresholdJoin_comparisons hH_dom_chart
      (thresholdJoin_comparisons laterGapComparisons_chart_local
        (thresholdJoin_comparisons laterGapComparisons_chart_local hH_logs_chart)), ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign z hzf hready
  simp only [ready_thresholdJoin] at hready
  rcases hready with ⟨hr_dom, hr_gap₀, hr_gap₁, hr_logs⟩
  have hz : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hzf
  let G := T.geometry
  let B := G.determination sign i
  let u := z.re
  have hji : i ≤ i := le_rfl
  have hjn : i ≤ n₀ := hi_lt_n.le
  have hjk : i ≤ kk := hi_lt_k.le
  have hroomstart : (G.room sign i).start < u := hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign i]
    exact hroomstart
  have hpathstart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last u :=
    hr_logs (RateExpression.logarithm last, Real.exp u₀) (by simp [H_logs])
  have hlast_eq : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  rw [← hlast_eq, T.path.smallest_log u hpathstart] at hready_last
  have hu₀_le : u₀ ≤ u := Real.exp_le_exp.mp hready_last
  have herror_e₀ : G.error.value u ≤ e₀ := (herr u).trans (hu₀ u hu₀_le).le
  have herror_quarter : G.error.value u ≤ (1 / 4 : ℝ) := herror_e₀.trans (min_le_left _ _)
  have herror_one : G.error.value u ≤ 1 := herror_quarter.trans (by norm_num)
  have herror0 : 0 ≤ G.error.value u := G.error.nonnegative _
  have hready_i : x_i ≤ T.path.referenceLog i u :=
    hr_logs (RateExpression.logarithm i, x_i) (by simp [H_logs])
  have hready_n : x_n ≤ T.path.referenceLog n₀ u :=
    hr_logs (RateExpression.logarithm n₀, x_n) (by simp [H_logs])
  have hready_k : x_k ≤ T.path.referenceLog kk u :=
    hr_logs (RateExpression.logarithm kk, x_k) (by simp [H_logs])
  have hgap₀ := ready_laterGapComparisons_local hr_gap₀
  have hgap₁ := ready_laterGapComparisons_local hr_gap₁
  have hgap₁b : ∀ l : Fin m, i < l → g₁b ≤ T.path.referenceLog i u - T.path.referenceLog l u :=
    fun l hl => (le_max_left _ _).trans (hgap₁ l hl)
  let L_clk : ℂ := ((fastChartData A).point (T.input z)).1.1
  let W_clk : ℂ := ((fastChartData A).point (T.input z)).1.2
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign i z hz
  have hscale_eq : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  let rem₀ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  have hL_clk_eq : L_clk = ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z + rem₀ := by
    dsimp [L_clk, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscale_eq l]
    rfl
  have hW_clk_eq : W_clk = ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z + rem₁ := by
    dsimp [W_clk, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscale_eq l]
    rfl
  have hw_box : T.ordinary.value z ∈ κ.box := hbox sign i z hz
  have hw_cb2 : T.ordinary.value z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hw_box).2)
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hR₀ _ hw_cb2 0
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hR₀ _ hw_cb2 1
  have hxi_norm : 1 + Real.log (max 1 (64 * R₀ / A₁)) ≤ T.path.referenceLog i u :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hready_i
  have hxn_norm : 1 + Real.log (max 1 (64 * R₀ / A₀)) ≤ T.path.referenceLog n₀ u :=
    (le_max_left _ _).trans hready_n
  have hL_approx : ‖L_clk - (A₀ : ℂ) * B.scale n₀ z‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * B.scale n₀ z‖ := by
    rw [hL_clk_eq]
    exact clock_norm_approx_local G hjn hz herror_one hA₀_pos hlow₀ hrem₀_norm hxn_norm hgap₀
  have hW_approx : ‖W_clk - (A₁ : ℂ) * B.scale i z‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * B.scale i z‖ := by
    rw [hW_clk_eq]
    exact clock_norm_approx_local G hji hz herror_one hA₁_pos hlow₁ hrem₁_norm hxi_norm hgap₁b
  -- reference logarithms and rates
  have href_i : 1 < T.path.referenceLog i u := G.reference_positive sign i i u hroomstart
  have href_n : 1 < T.path.referenceLog n₀ u := G.reference_positive sign i n₀ u hroomstart
  have href_k : 1 < T.path.referenceLog kk u := G.reference_positive sign i kk u hroomstart
  have hΛn_pos : 0 < T.path.rate n₀ u :=
    lt_of_lt_of_le (div_pos (by linarith) G.constant_positive)
      (G.real_rate_bounds sign i n₀ u hroomstart).1
  have hΛ_lt : T.path.rate n₀ u < T.path.rate i u :=
    G.real_rate_order sign i i n₀ u hroomstart hi_lt_n
  have hΛi_pos : 0 < T.path.rate i u := lt_trans hΛn_pos hΛ_lt
  have hM_le : G.constant ≤ M' := hM.trans (le_max_left M 1)
  -- the phases
  have hθi : (B.logarithm i z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    retained_phase_principal_on_band G hji hz herror_quarter
  have hθn : (B.logarithm n₀ z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    retained_phase_principal_on_band G hjn hz herror_quarter
  have habs_of_Ioo : ∀ θ : ℝ, θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) → |θ| < Real.pi / 2 :=
    fun θ hθ => abs_lt.mpr hθ
  have hsign : lateralSign sign = 1 ∨ lateralSign sign = -1 := by
    cases sign <;> simp [lateralSign]
  have hsv : 0 < lateralSign sign * z.im := by
    have h1 : (G.room sign i).good z.re - (G.room sign i).collarWidth z.re < signedHeight sign z := hzf.2.1
    have h2 := (G.room sign i).collar_small z.re hroomstart
    change 0 < signedHeight sign z
    linarith [h2.1, h2.2]
  have hphase := ftPhase_gap hsign hsv hΛn_pos hΛ_lt herror0 herror_quarter
    (G.angular_imaginary sign i i z hji hz) (G.angular_imaginary sign i n₀ z hjn hz)
    (by have h := G.angular_gap sign i i n₀ z hji hi_lt_n hz; rw [Complex.sub_im] at h; exact h)
    (habs_of_Ioo _ hθi) (habs_of_Ioo _ hθn)
  obtain ⟨hcos_diff, hcos_n⟩ := hphase
  -- fact 1: the half-plane product
  have hfact1 : -(‖W_clk‖ * ‖L_clk‖ / 4) ≤ (W_clk * (starRingEnd ℂ) L_clk).re :=
    neg_quarter_le_re_mul_conj_of_near_exp hA₁_pos hA₀_pos hW_approx hL_approx hcos_diff
  -- the tie and the ratio modulus
  have hz_det : z ∈ B.domain := G.domain_inside sign i hz
  have htie := ftLog_tie B hz_det (g.leading_dependent 1) (g.leading_dependent 0) g.ratio_dependent
    g.log_row_tie
  have hbgB : ∀ l, ‖B.background z l‖ ≤ Bk := fun l => by
    rw [hbg l]; exact κ.box_background _ hw_box l
  have htie_re : |(B.logarithm i z - B.logarithm n₀ z - B.logarithm kk z).re| ≤ 3 * Bk := by
    rw [htie]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h1 := norm_sub_le (B.background z i - B.background z n₀) (B.background z kk)
    have h2 := norm_sub_le (B.background z i) (B.background z n₀)
    linarith [hbgB i, hbgB n₀, hbgB kk]
  have hratio := norm_div_near_exp_bounds hA₁_pos hA₀_pos hW_approx hL_approx htie_re
  have hbinmod : binModulus (fastExtension D) g.ratioNode (T.input z) = Real.exp (B.logarithm kk z).re := by
    show ‖flagScales (fastExtension D) (T.input z) kk‖ = _
    rw [hscale_eq kk]
    show ‖Complex.exp (B.logarithm kk z)‖ = _
    rw [Complex.norm_exp]
  have hA_eq₁ : A₁ = g.leadingCoeff 1 := rfl
  have hA_eq₀ : A₀ = g.leadingCoeff 0 := rfl
  -- angular-real bounds
  have hre_i_upper : (B.logarithm i z).re ≤ T.path.referenceLog i u + 1 := by
    have := (abs_le.mp (G.angular_real sign i i z hji hz)).2
    linarith
  have hre_n_lower : T.path.referenceLog n₀ u - 1 ≤ (B.logarithm n₀ z).re := by
    have := (abs_le.mp (G.angular_real sign i n₀ z hjn hz)).1
    linarith
  have hre_n_upper : (B.logarithm n₀ z).re ≤ T.path.referenceLog n₀ u + 1 := by
    have := (abs_le.mp (G.angular_real sign i n₀ z hjn hz)).2
    linarith
  have hre_k_lower : T.path.referenceLog kk u - 1 ≤ (B.logarithm kk z).re := by
    have := (abs_le.mp (G.angular_real sign i kk z hjk hz)).1
    linarith
  have hre_k_upper : (B.logarithm kk z).re ≤ T.path.referenceLog kk u + 1 := by
    have := (abs_le.mp (G.angular_real sign i kk z hjk hz)).2
    linarith
  have hgap_ik : 0 ≤ T.path.referenceLog i u - T.path.referenceLog kk u := by
    have := hgap₁b kk hi_lt_k
    have : 0 ≤ g₁b := by
      have : 0 ≤ Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁)) := Real.log_nonneg (le_max_left _ _)
      linarith
    linarith
  have hgap_in : 0 ≤ T.path.referenceLog i u - T.path.referenceLog n₀ u := by
    have := hgap₁b n₀ hi_lt_n
    have : 0 ≤ g₁b := by
      have : 0 ≤ Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁)) := Real.log_nonneg (le_max_left _ _)
      linarith
    linarith
  -- fact 3: the ratio is large
  have hfact3 : K₁ ≤ ‖W_clk / L_clk‖ := by
    have hmax_pos : 0 < max 1 (K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk))) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hk_exp : K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk)) ≤
        Real.exp (B.logarithm kk z).re := by
      refine (le_max_right 1 _).trans ?_
      rw [← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr (by dsimp [x_k] at hready_k; linarith)
    have hlow := hratio.1
    have hkey : K' ≤ (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-(3 * Bk)) * Real.exp (B.logarithm kk z).re := by
      have hpos : 0 < (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-(3 * Bk)) := by positivity
      have h1 : (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-(3 * Bk)) *
          (K' * ((33 / 31 : ℝ) * (A₀ / A₁) * Real.exp (3 * Bk))) = K' := by
        have hE := Real.exp_pos (3 * Bk)
        rw [Real.exp_neg]
        first | (field_simp; done) | (field_simp; ring)
      calc K' = _ := h1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hk_exp hpos.le
    linarith
  -- the real part of W from below (dominance) and the buffer
  have hside_w : 2 + 4 * ∑ l : Fin m, |if l = i then 0 else c₁ l / c₁ i| ≤ G.sideWeight := by
    have hextra := charge_sideWeight_le_fastExtraWeight_local g
    linarith [hw_extra, T.side_weight_guard]
  have hdom_i : c₁ i / 2 * (B.scale i z).re ≤
      (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re :=
    hH_dom ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside_w hM_le
      hbuf hpoly herr sign i z hji hz hr_dom
  let ℓ_i : ℝ := T.path.referenceLog i u
  have hxbuf_le : x_buf ≤ ℓ_i := ((le_max_right _ _).trans (le_max_left _ _)).trans hready_i
  have hbuf_pow_le : (1 + ℓ_i) ^ G.bufferPower ≤ (1 + ℓ_i) ^ p :=
    pow_le_pow_right₀ (by linarith [href_i]) hbuf
  have hscale_i_buf : Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ (B.scale i z).re := by
    have hden_pos : 0 < (1 + ℓ_i) ^ G.bufferPower := pow_pos (by linarith [href_i]) _
    calc
      Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ Real.exp ℓ_i / (1 + ℓ_i) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hbuf_pow_le
      _ = T.path.scale i u / (1 + ℓ_i) ^ G.bufferPower := rfl
      _ ≤ (B.scale i z).re := G.retained_buffer sign i i z hji hz
  have hR₀_le_scale : 4 * R₀ / A₁ ≤ (B.scale i z).re :=
    (hx_buf ℓ_i hxbuf_le).trans hscale_i_buf
  have hR₀_quarter : R₀ ≤ A₁ / 4 * (B.scale i z).re := by
    have := (div_le_iff₀ hA₁_pos).mp hR₀_le_scale
    linarith
  have hW_re_lower : A₁ / 4 * (B.scale i z).re ≤ W_clk.re := by
    have hrem₁_re : -R₀ ≤ rem₁.re :=
      (neg_le_neg hrem₁_norm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm rem₁))
    have hW_re_eq : W_clk.re = (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re + rem₁.re := by
      rw [hW_clk_eq, Complex.add_re]
    have hc₁_eq : c₁ i = A₁ := rfl
    linarith [hdom_i, hrem₁_re, hR₀_quarter, hc₁_eq]
  have hA₁_exp_le : A₁ * Real.exp ℓ_i ≤ 4 * (1 + ℓ_i) ^ p * W_clk.re := by
    have hden_pos : 0 < (1 + ℓ_i) ^ p := pow_pos (by linarith [href_i]) _
    have h1 : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) ≤ W_clk.re :=
      (mul_le_mul_of_nonneg_left hscale_i_buf (by positivity)).trans hW_re_lower
    have h2 : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) * (1 + ℓ_i) ^ p = A₁ / 4 * Real.exp ℓ_i := by
      first | (field_simp; done) | (field_simp; ring)
    have h3 := mul_le_mul_of_nonneg_right h1 hden_pos.le
    rw [h2] at h3
    linarith
  have hWre_nn : 0 ≤ W_clk.re := by
    have : 0 ≤ (B.scale i z).re := (div_pos (Real.exp_pos ℓ_i)
      (pow_pos (by linarith [href_i] : (0 : ℝ) < 1 + ℓ_i) p)).le.trans hscale_i_buf
    exact (mul_nonneg (by positivity) this).trans hW_re_lower
  -- fact 4: the logarithmic sizes
  have hfact4 : K₁ * (Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖)) ≤ W_clk.re := by
    have hE1 : 1 ≤ Real.exp ℓ_i := Real.one_le_exp (by linarith [href_i])
    have hc_up : ‖W_clk / L_clk‖ ≤ Cc * Real.exp 1 * Real.exp ℓ_i := by
      have h1 := hratio.2
      have h2 : Real.exp (B.logarithm kk z).re ≤ Real.exp 1 * Real.exp ℓ_i := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc ‖W_clk / L_clk‖ ≤ _ := h1
        _ ≤ (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp (3 * Bk) * (Real.exp 1 * Real.exp ℓ_i) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Cc * Real.exp 1 * Real.exp ℓ_i := by dsimp [Cc]; ring
    have hL_up : ‖L_clk‖ ≤ 2 * A₀ * Real.exp 1 * Real.exp ℓ_i := by
      have hnorm : ‖(A₀ : ℂ) * B.scale n₀ z‖ = A₀ * Real.exp (B.logarithm n₀ z).re := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀_pos.le]
        simp [B, BandDetermination.scale, Complex.norm_exp]
      have h1 := norm_le_insert' L_clk ((A₀ : ℂ) * B.scale n₀ z)
      have hLa := hL_approx
      rw [hnorm] at h1 hLa
      have h2 : Real.exp (B.logarithm n₀ z).re ≤ Real.exp 1 * Real.exp ℓ_i := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [ℓ_i]; linarith)
      have h4 : A₀ * Real.exp (B.logarithm n₀ z).re ≤ A₀ * (Real.exp 1 * Real.exp ℓ_i) :=
        mul_le_mul_of_nonneg_left h2 hA₀_pos.le
      have h5 : 0 ≤ A₀ * (Real.exp 1 * Real.exp ℓ_i) := by positivity
      linarith
    have hlogc : Real.log (2 + ‖W_clk / L_clk‖) ≤ Real.log (2 + Cc * Real.exp 1) + ℓ_i := by
      rw [← Real.log_exp ℓ_i, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      apply Real.log_le_log (by positivity)
      have he : (2 + Cc * Real.exp 1) * Real.exp ℓ_i = 2 * Real.exp ℓ_i + Cc * Real.exp 1 * Real.exp ℓ_i := by ring
      rw [he]; linarith
    have hlogL : Real.log (2 + ‖L_clk‖) ≤ Real.log (2 + 2 * A₀ * Real.exp 1) + ℓ_i := by
      rw [← Real.log_exp ℓ_i, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      apply Real.log_le_log (by positivity)
      have he : (2 + 2 * A₀ * Real.exp 1) * Real.exp ℓ_i = 2 * Real.exp ℓ_i + 2 * A₀ * Real.exp 1 * Real.exp ℓ_i := by ring
      rw [he]; linarith
    have hxW : x_W ≤ ℓ_i := ((le_max_left _ _).trans (le_max_right _ _)).trans hready_i
    have hmain := ftLogs_le_re (le_of_lt href_i) (by linarith : (0 : ℝ) ≤ K') hClog0 hA₁_pos
      (hx_W ℓ_i hxW) hA₁_exp_le
    have hsum_le : Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖) ≤ 2 * ℓ_i + Clog := by
      dsimp [Clog]; linarith
    have hsum_nn : 0 ≤ Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖) := by
      have h1 : 0 ≤ Real.log (2 + ‖W_clk / L_clk‖) := Real.log_nonneg (by linarith [norm_nonneg (W_clk / L_clk)])
      have h2 : 0 ≤ Real.log (2 + ‖L_clk‖) := Real.log_nonneg (by linarith [norm_nonneg L_clk])
      linarith
    rcases le_or_gt K₁ 0 with hK0 | hK0
    · have : K₁ * (Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 hsum_nn
      linarith
    · calc K₁ * (Real.log (2 + ‖W_clk / L_clk‖) + Real.log (2 + ‖L_clk‖)) ≤ K' * (2 * ℓ_i + Clog) :=
            mul_le_mul hK₁K' hsum_le hsum_nn (by linarith)
        _ ≤ W_clk.re := hmain
  -- the cosine of W
  have hcos_i : Real.cos (B.logarithm i z).im ≤ 2 * G.epsilon i / T.path.rate i u :=
    fringe_cos_phase_le G hzf herror_quarter hθi
  have hεi_pos : 0 < G.epsilon i := G.epsilon_positive i
  have hεi_le : G.epsilon i ≤ E' := (T.join_epsilon_guard i).trans (le_max_left _ _)
  have hW_re_upper : W_clk.re ≤ (3 / 2 : ℝ) * A₁ * (B.scale i z).re := by
    have hZnn : ∀ l, i < l → 0 ≤ (B.scale l z).re := by
      intro l hl
      have href := G.reference_positive sign i l u hroomstart
      have hden : 0 < (1 + T.path.referenceLog l u) ^ G.bufferPower := pow_pos (by linarith) _
      exact (div_pos (Real.exp_pos _) hden).le.trans (G.retained_buffer sign i l z hl.le hz)
    have h1 := ftSum_re_le c₁ i hlow₁ (fun l => B.scale l z) hrem₁_norm hZnn
    have hW1 : max 1 (1 / 1) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight := by
      simpa using hw_extra
    have h2 := fastSideWeight_later_scales_bound g one_pos one_pos hW1 T hzf hbg
    simp only [hscale_eq] at h2
    have h2' : ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |c₁ l| * (B.scale l z).re ≤
        1 / (4 * 1) * A₁ * (B.scale i z).re := h2
    have h1' : W_clk.re ≤ A₁ * (B.scale i z).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), |c₁ l| * (B.scale l z).re + R₀ := by
      rw [hW_clk_eq]; exact h1
    linarith
  have hcW : W_clk.re ≤ 2 * (2 * G.epsilon i / T.path.rate i u) * ‖W_clk‖ :=
    ftCosW_le hA₁_pos hW_approx hW_re_upper hcos_i (by positivity)
  have hang_n : |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
      (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by
    have h := G.angular_imaginary sign i n₀ z hjn hz
    calc
      |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
          G.error.value u * |z.im| * T.path.rate n₀ u := h
      _ = G.error.value u * (|z.im| * T.path.rate n₀ u) := by ring
      _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate n₀ u) :=
        mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛn_pos.le)
      _ = (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by ring
  have hang_i : |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
      (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by
    have h := G.angular_imaginary sign i i z hji hz
    calc
      |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
          G.error.value u * |z.im| * T.path.rate i u := h
      _ = G.error.value u * (|z.im| * T.path.rate i u) := by ring
      _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate i u) :=
        mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛi_pos.le)
      _ = (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by ring
  -- fact 7: off the straight sector the clocks are within sixty degrees
  have hfact7 : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re ∨
      ‖W_clk‖ * ‖L_clk‖ / 4 ≤ (W_clk * (starRingEnd ℂ) L_clk).re := by
    by_cases hstraight : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re
    · exact Or.inl hstraight
    · right
      obtain ⟨hvΛ_lower, _⟩ :=
        not_straight_phase_and_angle_strong hA₁_pos hA₀_pos hW_approx hL_approx
          (le_of_not_gt hstraight) hθi hθn hΛn_pos hΛ_lt hang_n hang_i
      have hhalf := ftPhase_half hsign hsv hΛn_pos hΛ_lt herror_quarter
        (G.angular_imaginary sign i n₀ z hjn hz)
        (by have h := G.angular_gap sign i i n₀ z hji hi_lt_n hz; rw [Complex.sub_im] at h; exact h)
        (habs_of_Ioo _ hθi) hvΛ_lower
      exact quarter_le_re_mul_conj_of_near_exp hA₁_pos hA₀_pos hW_approx hL_approx hhalf
  -- fact 2: the cosine gap
  have hfact2 : K₁ * ‖L_clk‖ * W_clk.re ≤ η * ‖W_clk‖ * L_clk.re := by
    have hK'case : K' * ‖L_clk‖ * W_clk.re ≤ η * ‖W_clk‖ * L_clk.re := by
      by_cases hstraight : ‖L_clk‖ < (5 / 2 : ℝ) * L_clk.re
      · have hq : (2 : ℝ) * ‖L_clk‖ ≤ 5 * L_clk.re := by linarith
        refine ftGap_final (by linarith) hη.le hcW hq ?_
        -- Λ_i ≥ 10 K' E' / η
        have hxΛ : 10 * K' * E' * M' / η ≤ ℓ_i := ((le_max_right _ _).trans (le_max_right _ _)).trans hready_i
        have hrb := (G.real_rate_bounds sign i i u hroomstart).1
        have hΛi_ge : ℓ_i / M' ≤ T.path.rate i u :=
          (div_le_div_of_nonneg_left (by linarith [href_i]) G.constant_positive hM_le).trans hrb
        have hΛi_ge' : 10 * K' * E' / η ≤ T.path.rate i u := by
          refine le_trans ?_ hΛi_ge
          rw [le_div_iff₀ hM'_pos]
          have : 10 * K' * E' / η * M' = 10 * K' * E' * M' / η := by ring
          linarith
        rw [show 10 * K' * (2 * G.epsilon i / T.path.rate i u) = 20 * K' * G.epsilon i / T.path.rate i u by ring,
          div_le_iff₀ hΛi_pos]
        have h1 : 20 * K' * G.epsilon i ≤ 20 * K' * E' := mul_le_mul_of_nonneg_left hεi_le (by linarith)
        have h2 : 10 * K' * E' ≤ η * T.path.rate i u := by
          have := (div_le_iff₀ hη).mp hΛi_ge'; linarith
        linarith
      · have hnot_straight : (5 / 2 : ℝ) * L_clk.re ≤ ‖L_clk‖ := le_of_not_gt hstraight
        obtain ⟨hvΛ_lower, _⟩ :=
          not_straight_phase_and_angle_strong hA₁_pos hA₀_pos hW_approx hL_approx
            hnot_straight hθi hθn hΛn_pos hΛ_lt hang_n hang_i
        -- the rate gap
        have hgapΛ : 1 + 100 * K' * E' / η ≤ T.path.rate i u - T.path.rate n₀ u := by
          have hrg := (G.real_gap_bounds sign i i n₀ u hroomstart hi_lt_n).1
          have hg1 : M' * (1 + 100 * K' * E' / η) + 2 ≤ ℓ_i - T.path.referenceLog n₀ u :=
            (le_max_right _ _).trans (hgap₁ n₀ hi_lt_n)
          have hpos : 0 ≤ ℓ_i - T.path.referenceLog n₀ u := by linarith [hgap_in]
          have h1 : (ℓ_i - T.path.referenceLog n₀ u) / M' ≤ T.path.rate i u - T.path.rate n₀ u :=
            (div_le_div_of_nonneg_left hpos G.constant_positive hM_le).trans hrg
          have h2 : 1 + 100 * K' * E' / η ≤ (ℓ_i - T.path.referenceLog n₀ u) / M' := by
            rw [le_div_iff₀ hM'_pos]; linarith
          linarith
        obtain ⟨hcq, hq_low⟩ := ftNonStraight_q hη hΛn_pos hΛ_lt hvΛ_lower hgapΛ hεi_le
          (by linarith) (by linarith)
        set q : ℝ := (3 / 8 : ℝ) * |z.im| * (T.path.rate i u - T.path.rate n₀ u) with hq_def
        have hq0 : 0 ≤ q := le_trans (div_nonneg zero_le_one (by linarith)) hq_low
        -- the real part of L from below
        have herr₀ : G.error.value z.re * (∑ q : Fin m, |c₀ q|) ≤ c₀ n₀ / 2 := by
          have h1 : G.error.value u ≤ A₀ / (2 * (1 + Sc₀)) := herror_e₀.trans (min_le_right _ _)
          have h2 : G.error.value u * Sc₀ ≤ A₀ / (2 * (1 + Sc₀)) * Sc₀ :=
            mul_le_mul_of_nonneg_right h1 hSc₀
          have h3 : A₀ / (2 * (1 + Sc₀)) * Sc₀ ≤ A₀ / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          change G.error.value u * Sc₀ ≤ A₀ / 2
          linarith
        have hLre : A₀ / 2 * (B.scale n₀ z).re - R₀ ≤ L_clk.re := by
          have h := fringe_clock_re_lower_later G hi_lt_n hzf hA₀_pos hlow₀ herr₀ hrem₀_norm
          rw [hL_clk_eq]; exact h
        have hR₀q : R₀ ≤ A₀ / 4 * Real.exp (B.logarithm n₀ z).re * q := by
          have hΛn_le : T.path.rate n₀ u ≤ M' * T.path.referenceLog n₀ u ^ (p + 1) := by
            have hrb := (G.real_rate_bounds sign i n₀ u hroomstart).2
            have hlog_pos : 0 < Real.log (T.path.referenceLog n₀ u) := Real.log_pos href_n
            have hpow1 : (1 + Real.log (T.path.referenceLog n₀ u)) ^ G.polylogPower ≤
                (1 + Real.log (T.path.referenceLog n₀ u)) ^ p := pow_le_pow_right₀ (by linarith) hpoly
            have hlog_le : 1 + Real.log (T.path.referenceLog n₀ u) ≤ T.path.referenceLog n₀ u := by
              linarith [Real.log_le_sub_one_of_pos (show 0 < T.path.referenceLog n₀ u by linarith)]
            have hpow2 : (1 + Real.log (T.path.referenceLog n₀ u)) ^ p ≤ T.path.referenceLog n₀ u ^ p :=
              pow_le_pow_left₀ (by linarith) hlog_le p
            calc
              T.path.rate n₀ u ≤ G.constant * T.path.referenceLog n₀ u *
                  (1 + Real.log (T.path.referenceLog n₀ u)) ^ G.polylogPower := hrb
              _ ≤ M' * T.path.referenceLog n₀ u * (1 + Real.log (T.path.referenceLog n₀ u)) ^ G.polylogPower := by
                gcongr
              _ ≤ M' * T.path.referenceLog n₀ u * T.path.referenceLog n₀ u ^ p :=
                mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (by positivity)
              _ = M' * T.path.referenceLog n₀ u ^ (p + 1) := by rw [pow_succ']; ring
          have hxR : x_R ≤ T.path.referenceLog n₀ u := (le_max_right _ _).trans hready_n
          have hR := hx_R _ hxR
          have hexpn : Real.exp (T.path.referenceLog n₀ u) ≤ Real.exp 1 * Real.exp (B.logarithm n₀ z).re := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          -- 16 R₀ Λ_n ≤ A₀ e^{ρ_n}
          have h16 : 20 * R₀ * T.path.rate n₀ u ≤ A₀ * Real.exp (B.logarithm n₀ z).re := by
            have h1 : 20 * R₀ * T.path.rate n₀ u ≤ 20 * R₀ * (M' * T.path.referenceLog n₀ u ^ (p + 1)) :=
              mul_le_mul_of_nonneg_left hΛn_le (by positivity)
            have h2 : 20 * R₀ * (M' * T.path.referenceLog n₀ u ^ (p + 1)) =
                A₀ / Real.exp 1 * (20 * Real.exp 1 * R₀ * M' / A₀ * T.path.referenceLog n₀ u ^ (p + 1)) := by
              have := Real.exp_pos 1
              first | (field_simp; done) | (field_simp; ring)
            have h3 : A₀ / Real.exp 1 * (20 * Real.exp 1 * R₀ * M' / A₀ * T.path.referenceLog n₀ u ^ (p + 1)) ≤
                A₀ / Real.exp 1 * Real.exp (T.path.referenceLog n₀ u) :=
              mul_le_mul_of_nonneg_left hR (by positivity)
            have h4 : A₀ / Real.exp 1 * Real.exp (T.path.referenceLog n₀ u) ≤
                A₀ / Real.exp 1 * (Real.exp 1 * Real.exp (B.logarithm n₀ z).re) :=
              mul_le_mul_of_nonneg_left hexpn (by positivity)
            have h5 : A₀ / Real.exp 1 * (Real.exp 1 * Real.exp (B.logarithm n₀ z).re) =
                A₀ * Real.exp (B.logarithm n₀ z).re := by
              have := Real.exp_pos 1
              first | (field_simp; done) | (field_simp; ring)
            linarith
          have hq1 : 1 / (5 * T.path.rate n₀ u) ≤ q := hq_low
          have hstep : R₀ ≤ A₀ / 4 * Real.exp (B.logarithm n₀ z).re * (1 / (5 * T.path.rate n₀ u)) := by
            have he : A₀ / 4 * Real.exp (B.logarithm n₀ z).re * (1 / (5 * T.path.rate n₀ u)) =
                A₀ * Real.exp (B.logarithm n₀ z).re / (20 * T.path.rate n₀ u) := by ring
            rw [he, le_div_iff₀ (by linarith)]
            linarith
          exact hstep.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))
        have hcL : q * ‖L_clk‖ ≤ 5 * L_clk.re :=
          ftCosL_ge hA₀_pos hL_approx hLre hcos_n hR₀q hq0
        exact ftGap_final (by linarith) hη.le hcW hcL hcq
    have hLn : 0 ≤ ‖L_clk‖ * W_clk.re := mul_nonneg (norm_nonneg _) hWre_nn
    calc K₁ * ‖L_clk‖ * W_clk.re = K₁ * (‖L_clk‖ * W_clk.re) := by ring
      _ ≤ K' * (‖L_clk‖ * W_clk.re) := mul_le_mul_of_nonneg_right hK₁K' hLn
      _ = K' * ‖L_clk‖ * W_clk.re := by ring
      _ ≤ _ := hK'case
  -- assemble
  refine ⟨hfact1, hfact2, hfact3, hfact4, ?_, ?_, hfact7⟩
  · rw [hbinmod]; exact hratio.1
  · rw [hbinmod]; exact hratio.2

/-! ### Library part QD: the transition at points near a fringe clock pair -/

/-- The logarithm of the modulus of a clock moved by at most `1`. -/
private theorem ftLog_shift {L₀ L : ℂ} (hL : ‖L - L₀‖ ≤ 1) (hL₀ : 4 ≤ ‖L₀‖) :
    Real.log (2 + ‖L‖) ≤ Real.log ‖L₀‖ + 1 := by
  have hL0 : 0 < ‖L₀‖ := by linarith
  have hnorm : ‖L‖ ≤ ‖L₀‖ + 1 := by
    have := norm_le_insert' L L₀; linarith
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : 2 + ‖L‖ ≤ ‖L₀‖ * Real.exp 1 := by nlinarith
  calc Real.log (2 + ‖L‖) ≤ Real.log (‖L₀‖ * Real.exp 1) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log ‖L₀‖ + 1 := by rw [Real.log_mul hL0.ne' (Real.exp_pos 1).ne', Real.log_exp]

/-- The ratio of clocks moved by at most `1` is within a factor two of the ratio. -/
private theorem ftRatio_near {L₀ W₀ L W : ℂ} (hL : ‖L - L₀‖ ≤ 1) (hW : ‖W - W₀‖ ≤ 1)
    (hL₀ : 3 ≤ ‖L₀‖) (hW₀ : 3 ≤ ‖W₀‖) :
    ‖W₀ / L₀‖ / 2 ≤ ‖W / L‖ ∧ ‖W / L‖ ≤ 2 * ‖W₀ / L₀‖ := by
  have hLu : ‖L‖ ≤ ‖L₀‖ + 1 := by have := norm_le_insert' L L₀; linarith
  have hLl : ‖L₀‖ - 1 ≤ ‖L‖ := by have := norm_le_insert' L₀ L; rw [norm_sub_rev] at this; linarith
  have hWu : ‖W‖ ≤ ‖W₀‖ + 1 := by have := norm_le_insert' W W₀; linarith
  have hWl : ‖W₀‖ - 1 ≤ ‖W‖ := by have := norm_le_insert' W₀ W; rw [norm_sub_rev] at this; linarith
  have hL0 : 0 < ‖L₀‖ := by linarith
  have hL1 : 0 < ‖L‖ := by linarith
  rw [norm_div, norm_div]
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) hL1]
    nlinarith
  · rw [mul_div_assoc', div_le_div_iff₀ hL1 hL0]
    nlinarith

set_option maxHeartbeats 4000000 in
/-- The transition at a clock pair near a fringe clock pair: the clock facts at the fringe pair (from the fringe cosine
gap, the cover of the clocks and the angles) persist to the moved pair and give the hypotheses of `ftStraightR` or
`ftPolygonR`. -/
private theorem ftShifted_transition (h : S.damped = true) (Φ : MixedFastChartLibrary S) (P : MixedFastPassage S)
    (N δ : ℝ) (hN0 : 0 < N) (hδ : 0 < δ) :
    ∃ K₀ K : ℝ, 6 ≤ K₀ ∧ 0 ≤ K ∧ ∀ (Nc : ℕ) (hN : 1 ≤ Nc) (ηd : ℝ) (L₀ W₀ L W : ℂ)
      (pt : MixedCoefficientPoint S),
      16 ≤ ‖L₀‖ → 16 ≤ ‖W₀‖ → 4 ≤ W₀.re → (K₀ + 1) * (Real.log ‖L₀‖ + 1) ≤ L₀.re →
      -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re →
      64 * ‖L₀‖ * W₀.re ≤ ‖W₀‖ * L₀.re →
      0 ≤ ηd → 16 * ‖L₀‖ * W₀.re ≤ ηd * ‖W₀‖ * L₀.re →
      2 * K₀ + 128 * ((Nc : ℝ) + 1) ≤ ‖W₀ / L₀‖ →
      (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) ≤ W₀.re →
      2 * N * ηd * ‖W₀ / L₀‖ ≤ Nc / 8 →
      (‖L₀‖ < (5 / 2 : ℝ) * L₀.re ∨ (‖W₀‖ * ‖L₀‖ / 4 ≤ (W₀ * (starRingEnd ℂ) L₀).re ∧
        8 * K₀ * (Real.log ‖L₀‖ + 1) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re)) →
      ‖L - L₀‖ ≤ 1 → ‖W - W₀‖ ≤ 1 →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < Φ.parameterRadius →
      ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 → ‖pt.2.2.1‖ ≤ Φ.stateRadius → pt ∈ mixedFastOuterBox S →
      ‖P.output (L, W) pt - ∑ j ∈ Finset.range ⌈N⌉₊, ftChargeAt Φ Nc hN j (W / L) L pt‖ ≤
        K * Real.exp (-((N - δ) * W.re)) := by
  obtain ⟨K₀s, Ks, hK₀s, hKs, hS⟩ := ftStraightR h Φ P N δ hN0 hδ
  obtain ⟨K₀p, Kp, hK₀p, hKp, hPg⟩ := ftPolygonR h Φ P N δ hN0 hδ
  refine ⟨max K₀s K₀p, max Ks Kp, le_trans hK₀s (le_max_left _ _), le_trans hKs (le_max_left _ _), ?_⟩
  intro Nc hN ηd L₀ W₀ L W pt hL₀16 hW₀16 hW₀4 hLre₀ hf1 hgap64 hηd hgapd hc₀ hlogs₀ hdepth₀ hang₀
    hL hW hpar hamp hst hbox
  set K₀ := max K₀s K₀p with hK₀
  have hK₀6 : 6 ≤ K₀ := le_trans hK₀s (le_max_left _ _)
  have hlogL₀ : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg (by linarith)
  have hLre₀7 : 7 ≤ L₀.re := by
    have h1 : (7 : ℝ) * 1 ≤ (K₀ + 1) * (Real.log ‖L₀‖ + 1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hLre : L₀.re - 1 ≤ L.re := by
    have := Complex.abs_re_le_norm (L - L₀); rw [Complex.sub_re] at this
    linarith [(abs_le.mp this).1]
  have hWre : W₀.re - 1 ≤ W.re := by
    have := Complex.abs_re_le_norm (W - W₀); rw [Complex.sub_re] at this
    linarith [(abs_le.mp this).1]
  have hLnorm : 15 ≤ ‖L‖ := by have := norm_le_insert' L₀ L; rw [norm_sub_rev] at this; linarith
  have hLne : L ≠ 0 := by intro h0; rw [h0, norm_zero] at hLnorm; linarith
  have hReL0 : 0 < L.re := by linarith
  have hReW0 : 0 ≤ W.re := by linarith
  have hq4 : 4 * ‖L‖ * W.re ≤ 1 * ‖W‖ * L.re :=
    cosGap_of_near (by norm_num) (by norm_num) hL hW (by linarith) (by linarith) (by linarith)
  have hqd : 1 * ‖L‖ * W.re ≤ ηd * ‖W‖ * L.re :=
    cosGap_of_near (by norm_num) hηd hL hW (by linarith) (by linarith) (by linarith)
  have hIm := abs_im_div_ge_of_cosGap hReL0 hReW0 (by linarith)
  obtain ⟨hc_lo, hc_hi⟩ := ftRatio_near hL hW (by linarith) (by linarith)
  have hc_big : K₀ + 64 * ((Nc : ℝ) + 1) ≤ ‖W / L‖ := by linarith
  have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  have hcK : K₀ ≤ ‖W / L‖ := by linarith
  have hc1 : 1 ≤ ‖W / L‖ := by linarith
  -- the imaginary part of the ratio
  have hIm_pos : 0 < |(W / L).im| := by
    refine lt_of_lt_of_le ?_ hIm
    have : 0 < ‖W / L‖ * L.re := mul_pos (by linarith) hReL0
    positivity
  have hIm1 : 1 ≤ (2 + ‖L‖) * |(W / L).im| := by
    have h1 : ‖W / L‖ * L.re / 2 ≤ ‖L‖ * |(W / L).im| := by
      have := mul_le_mul_of_nonneg_left hIm (norm_nonneg L)
      have e : ‖L‖ * (‖W / L‖ * L.re / (2 * ‖L‖)) = ‖W / L‖ * L.re / 2 := by
        field_simp
      linarith
    have h2 : 1 ≤ ‖W / L‖ * L.re / 2 := by
      have := mul_le_mul hc1 (show (6 : ℝ) ≤ L.re by linarith) (by norm_num) (by linarith)
      linarith
    have h3 : ‖L‖ * |(W / L).im| ≤ (2 + ‖L‖) * |(W / L).im| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  -- the chart domain
  have hpolefree : ∀ M : ℕ, mixedChartPoleFree S M (W / L) 0 := by
    intro M μ l hl _ hzero
    have him := congrArg Complex.im hzero
    simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      sub_zero, zero_mul, add_zero, Complex.zero_im, zero_add] at him
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    rcases mul_eq_zero.mp him with h0 | h0
    · exact hl' h0
    · rw [h0, abs_zero] at hIm_pos; exact lt_irrefl _ hIm_pos
  have hpar4 : ‖pt.2.2.2 - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius := by
    linarith [Φ.parameter_positive]
  have hparS : ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
    linarith [Φ.parameter_inside, Φ.parameter_positive]
  have hx₀ : ((W / L, 0, pt.2.2.2) : MixedChartParameter S) ∈
      mixedFastChartDomain S Nc (3 * ⌈N⌉₊ + 3) (4 * Φ.parameterRadius) :=
    ⟨by show 64 * ((Nc : ℝ) + 1) < ‖W / L‖; linarith,
      neg_half_lt_re_div_of_near hL hW hL₀16 hW₀16 hf1,
      by show ‖(0 : ℂ)‖ < 1; simp, hpar4, hpolefree _, hpolefree _⟩
  -- the logarithmic sizes
  have hlogL : Real.log (2 + ‖L‖) ≤ Real.log ‖L₀‖ + 1 := ftLog_shift hL (by linarith)
  have hlc₀ : 0 ≤ Real.log (2 + ‖W₀ / L₀‖) := Real.log_nonneg (by linarith [norm_nonneg (W₀ / L₀)])
  have hlL₀ : 1 ≤ Real.log (2 + ‖L₀‖) := by
    have h4 : Real.log 4 ≤ Real.log (2 + ‖L₀‖) := Real.log_le_log (by norm_num) (by linarith)
    have h22 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [ftLog_two_half]
  have hlL₀' : Real.log ‖L₀‖ ≤ Real.log (2 + ‖L₀‖) := Real.log_le_log (by linarith) (by linarith)
  have hlogc : Real.log (2 + ‖W / L‖) ≤ 1 + Real.log (2 + ‖W₀ / L₀‖) := by
    have h1 : Real.log (2 + ‖W / L‖) ≤ Real.log (2 * (2 + ‖W₀ / L₀‖)) :=
      Real.log_le_log (by positivity) (by linarith [norm_nonneg (W₀ / L₀)])
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hlogsum : 4 * K₀ + 4 ≤ (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) := by
    have h1 : 1 ≤ Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖) := by linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * K₀ + 4)
    linarith
  have hWc0 : K₀ * Real.log (2 + ‖W / L‖) ≤ W.re := by
    have h1 : K₀ * Real.log (2 + ‖W / L‖) ≤ K₀ * (1 + Real.log (2 + ‖W₀ / L₀‖)) :=
      mul_le_mul_of_nonneg_left hlogc (by linarith)
    have h2 : K₀ * (1 + Real.log (2 + ‖W₀ / L₀‖)) + 1 ≤
        (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) := by
      have ha : 0 ≤ (3 * K₀ + 4) * Real.log (2 + ‖W₀ / L₀‖) := mul_nonneg (by linarith) hlc₀
      have hb : (4 * K₀ + 4) * 1 ≤ (4 * K₀ + 4) * Real.log (2 + ‖L₀‖) :=
        mul_le_mul_of_nonneg_left hlL₀ (by linarith)
      have e : (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) =
          (4 * K₀ + 4) * Real.log (2 + ‖W₀ / L₀‖) + (4 * K₀ + 4) * Real.log (2 + ‖L₀‖) := by ring
      linarith
    linarith
  have hWL0 : K₀ * Real.log (2 + ‖L‖) ≤ W.re := by
    have h1 : K₀ * Real.log (2 + ‖L‖) ≤ K₀ * (Real.log (2 + ‖L₀‖) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : K₀ * (Real.log (2 + ‖L₀‖) + 1) + 1 ≤
        (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) := by
      have ha : 0 ≤ (4 * K₀ + 4) * Real.log (2 + ‖W₀ / L₀‖) := mul_nonneg (by linarith) hlc₀
      have hb : (3 * K₀ + 4) * 1 ≤ (3 * K₀ + 4) * Real.log (2 + ‖L₀‖) :=
        mul_le_mul_of_nonneg_left hlL₀ (by linarith)
      have e : (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) =
          (4 * K₀ + 4) * Real.log (2 + ‖W₀ / L₀‖) + (4 * K₀ + 4) * Real.log (2 + ‖L₀‖) := by ring
      linarith
    linarith
  have hLlog0 : K₀ * Real.log (2 + ‖L‖) ≤ L.re := by
    have h1 : K₀ * Real.log (2 + ‖L‖) ≤ K₀ * (Real.log ‖L₀‖ + 1) :=
      mul_le_mul_of_nonneg_left hlogL (by linarith)
    have h2 : K₀ * (Real.log ‖L₀‖ + 1) + 1 ≤ (K₀ + 1) * (Real.log ‖L₀‖ + 1) := by
      have e : (K₀ + 1) * (Real.log ‖L₀‖ + 1) = K₀ * (Real.log ‖L₀‖ + 1) + (Real.log ‖L₀‖ + 1) := by ring
      linarith
    linarith
  have hlogL0 : 0 ≤ Real.log (2 + ‖L‖) := Real.log_nonneg (by linarith [norm_nonneg L])
  have hlogc0 : 0 ≤ Real.log (2 + ‖W / L‖) := Real.log_nonneg (by linarith [norm_nonneg (W / L)])
  -- the depth
  have hdepth : N * W.re ≤ Nc * L.re / 8 := by
    have hLp : 0 < ‖L‖ := by linarith
    have h1 : W.re ≤ ηd * ‖W / L‖ * L.re := by
      rw [norm_div]
      have : ‖L‖ * W.re ≤ ‖L‖ * (ηd * (‖W‖ / ‖L‖) * L.re) := by
        have e : ‖L‖ * (ηd * (‖W‖ / ‖L‖) * L.re) = ηd * ‖W‖ * L.re := by field_simp
        rw [e]; linarith
      exact le_of_mul_le_mul_left this hLp
    have h2 : ηd * ‖W / L‖ * L.re ≤ ηd * (2 * ‖W₀ / L₀‖) * L.re :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_hi hηd) hReL0.le
    have h3 : N * W.re ≤ N * (ηd * (2 * ‖W₀ / L₀‖) * L.re) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hN0.le
    have h4 : N * (ηd * (2 * ‖W₀ / L₀‖) * L.re) = (2 * N * ηd * ‖W₀ / L₀‖) * L.re := by ring
    have h5 : (2 * N * ηd * ‖W₀ / L₀‖) * L.re ≤ (Nc / 8) * L.re :=
      mul_le_mul_of_nonneg_right hdepth₀ hReL0.le
    have h6 : (Nc / 8 : ℝ) * L.re = Nc * L.re / 8 := by ring
    linarith
  -- the two branches
  have hKs_le : Ks ≤ max Ks Kp := le_max_left _ _
  have hKp_le : Kp ≤ max Ks Kp := le_max_right _ _
  have hE : 0 ≤ Real.exp (-((N - δ) * W.re)) := (Real.exp_pos _).le
  rcases hang₀ with hstr | ⟨hquarter, hangle⟩
  · have hLn : ‖L‖ < 19 * L.re := by
      have := norm_le_insert' L L₀
      linarith
    have hs := hS Nc hN L W pt hx₀ hIm1 ((le_max_left _ _).trans hcK) hparS hamp hst hbox hLn
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL0) hLlog0)
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogc0) hWc0)
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL0) hWL0) hdepth
    exact hs.trans (mul_le_mul_of_nonneg_right hKs_le hE)
  · have hpos := re_mul_conj_pos_of_near hL hW hL₀16 hW₀16 hquarter
    have hang8 : 8 * K₀p * (Real.log ‖L₀‖ + 1) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re := by
      have h1 : 0 ≤ (Real.log ‖L₀‖ + 1) * ‖W₀‖ := by positivity
      have h2 : 8 * K₀p * ((Real.log ‖L₀‖ + 1) * ‖W₀‖) ≤ 8 * K₀ * ((Real.log ‖L₀‖ + 1) * ‖W₀‖) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right K₀s K₀p]) h1
      have e1 : 8 * K₀p * (Real.log ‖L₀‖ + 1) * ‖W₀‖ = 8 * K₀p * ((Real.log ‖L₀‖ + 1) * ‖W₀‖) := by ring
      have e2 : 8 * K₀ * (Real.log ‖L₀‖ + 1) * ‖W₀‖ = 8 * K₀ * ((Real.log ‖L₀‖ + 1) * ‖W₀‖) := by ring
      linarith
    have hangq := polygon_angle_of_near (by linarith) hL hW (by linarith) (by linarith) hang8
    have hp := hPg Nc hN L W pt hx₀ hIm1 ((le_max_right _ _).trans hcK) hparS hamp hst hbox hpos hangq
      (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL0) hLlog0)
      (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogc0) hWc0)
      (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL0) hWL0) hdepth
    exact hp.trans (mul_le_mul_of_nonneg_right hKp_le hE)

/-! ### Library part QE: the transition on balls about far fringe points -/

/-- The depth `(N - δ) Re W` at a shifted point pays `(N - ε) A_W Re Z_i` at a ball point, up to a constant factor. -/
private theorem ftExp_convert {N ε A₁ s₀ t Wre R₀ Kt : ℝ} (hN : 0 < N) (hε : 0 < ε) (hA₁ : 0 < A₁)
    (hs₀ : 0 ≤ s₀) (ht : t ≤ s₀ + 1) (ht' : s₀ - 1 ≤ t) (hR₀ : 0 ≤ R₀) (hKt : 0 ≤ Kt) (hW0 : 0 ≤ Wre)
    (hW : A₁ * s₀ * (1 - ε / (4 * N)) - R₀ - 1 ≤ Wre) :
    Kt * Real.exp (-((N - min (ε / 2) (N / 2)) * Wre)) ≤
      Kt * Real.exp (N * (R₀ + 1) + |N - ε| * A₁) * Real.exp (-((N - ε) * A₁ * t)) := by
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hKt
  apply Real.exp_le_exp.mpr
  rcases le_or_gt N ε with hNε | hNε
  · have hδ : 0 ≤ N - min (ε / 2) (N / 2) := by have := min_le_right (ε / 2) (N / 2); linarith
    have h1 : 0 ≤ (N - min (ε / 2) (N / 2)) * Wre := mul_nonneg hδ hW0
    have habs : |N - ε| = ε - N := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have h2 : 0 ≤ (ε - N) * A₁ * (1 + t) := mul_nonneg (mul_nonneg (by linarith) hA₁.le) (by linarith)
    have h3 : 0 ≤ N * (R₀ + 1) := mul_nonneg hN.le (by linarith)
    have e : (ε - N) * A₁ * (1 + t) = (ε - N) * A₁ + -((N - ε) * A₁ * t) := by ring
    linarith
  · have hmin : min (ε / 2) (N / 2) = ε / 2 := min_eq_left (by linarith)
    rw [hmin]
    have habs : |N - ε| = N - ε := abs_of_pos (by linarith)
    rw [habs]
    have hc : N - ε ≤ (N - ε / 2) * (1 - ε / (4 * N)) := by
      have e : (N - ε / 2) * (1 - ε / (4 * N)) = N - 3 * ε / 4 + ε ^ 2 / (8 * N) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ ε ^ 2 / (8 * N) := by positivity
      linarith
    have hpos : 0 < N - ε / 2 := by linarith
    have h1 : -((N - ε / 2) * Wre) ≤ -((N - ε / 2) * (A₁ * s₀ * (1 - ε / (4 * N)) - R₀ - 1)) := by
      have := mul_le_mul_of_nonneg_left hW hpos.le; linarith
    have h2 : (N - ε) * (A₁ * s₀) ≤ (N - ε / 2) * (1 - ε / (4 * N)) * (A₁ * s₀) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hA₁.le hs₀)
    have h3 : (N - ε) * A₁ * (t - 1) ≤ (N - ε) * A₁ * s₀ :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hA₁.le)
    have h4 : (N - ε / 2) * (R₀ + 1) ≤ N * (R₀ + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

/-- The bin arithmetic at the center: the ratio beats the chart cutoff, and the depth slack `η_d` pays the bin. -/
private theorem ftCenter_bin {c₀ bm r Bk cut K₀ N ηd : ℝ} {p : ℤ} (hcut : 0 < cut) (hr : 0 < r) (hN : 0 < N)
    (hsmall : 4096 * cut ≤ r * Real.exp (-3 * Bk))
    (hbm : bm ∈ Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1)))
    (hlo : (31 / 33 : ℝ) * r * Real.exp (-(3 * Bk)) * bm ≤ c₀)
    (hhi : c₀ ≤ (33 / 31 : ℝ) * r * Real.exp (3 * Bk) * bm)
    (hK : 4 * K₀ + 512 ≤ c₀) (hηd : ηd = cut / (70 * N * r * Real.exp (3 * Bk))) :
    2 * K₀ + 128 * (((fastCutoff cut p : ℕ) : ℝ) + 1) ≤ c₀ ∧
      2 * N * ηd * c₀ ≤ ((fastCutoff cut p : ℕ) : ℝ) / 8 := by
  have hP : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos (by norm_num) p
  have hPm : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hPp : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hPm, hPp] at hbm
  obtain ⟨hbm1, hbm2⟩ := hbm
  have hx0 : 0 ≤ cut * (2 : ℝ) ^ p := by positivity
  have hNc : ((fastCutoff cut p : ℕ) : ℝ) = (⌊cut * (2 : ℝ) ^ p⌋₊ : ℝ) + 1 := by
    unfold fastCutoff; push_cast; ring
  have hfl1 : (⌊cut * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ cut * (2 : ℝ) ^ p := Nat.floor_le hx0
  have hfl2 : cut * (2 : ℝ) ^ p < (⌊cut * (2 : ℝ) ^ p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have he3 : Real.exp (-3 * Bk) = Real.exp (-(3 * Bk)) := by ring_nf
  rw [he3] at hsmall
  constructor
  · have h1 : 4096 * cut * ((2 : ℝ) ^ p / 2) ≤ r * Real.exp (-(3 * Bk)) * bm :=
      mul_le_mul hsmall hbm1 (by positivity) (by positivity)
    have h2 : (31 / 33 : ℝ) * (4096 * cut * ((2 : ℝ) ^ p / 2)) ≤ c₀ := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 31 / 33)
      linarith
    rw [hNc]
    linarith
  · have hE : 0 < Real.exp (3 * Bk) := Real.exp_pos _
    have hηd0 : 0 ≤ ηd := by rw [hηd]; positivity
    have h1 : 2 * N * ηd * c₀ ≤ 2 * N * ηd * ((33 / 31 : ℝ) * r * Real.exp (3 * Bk) * ((2 : ℝ) ^ p * 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hhi.trans (mul_le_mul_of_nonneg_left hbm2 (by positivity))
    have h2 : 2 * N * ηd * ((33 / 31 : ℝ) * r * Real.exp (3 * Bk) * ((2 : ℝ) ^ p * 2)) =
        (132 / 2170 : ℝ) * (cut * (2 : ℝ) ^ p) := by
      rw [hηd]; field_simp; ring
    rw [hNc]
    linarith

/-- The real part of a ratio from the half-plane product. -/
private theorem ftRe_div_ge {W L : ℂ} (hL : L ≠ 0) (h : -(‖W‖ * ‖L‖ / 4) ≤ (W * (starRingEnd ℂ) L).re) :
    -(‖W / L‖ / 4) ≤ (W / L).re := by
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have e : (W / L).re = (W * (starRingEnd ℂ) L).re / ‖L‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [e, norm_div]
  have e2 : -(‖W‖ / ‖L‖ / 4) = (-(‖W‖ * ‖L‖ / 4)) / ‖L‖ ^ 2 := by
    field_simp
  rw [e2]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The side weight of the requests covers the dominance of every slot exponent. -/
private theorem fastExtraWeight_ge_slot {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (s : FastSlotIndex g) (f : Fin m) :
    4 * ∑ l : Fin m, |if l = f then 0 else
      fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l / fastSlotExponent g (fastOmega S : ℝ) 1 s.1 f| ≤
      fastExtraWeight g := by
  unfold fastExtraWeight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  set e : FastSlotIndex g → Fin m → ℝ := fun s l => fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l with he
  have h1 : ∑ l : Fin m, |if l = f then 0 else e s l / e s f| ≤ ∑ l : Fin m, |e s l| / |e s f| := by
    apply Finset.sum_le_sum
    intro l _
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_div]
  have h2 : ∑ l : Fin m, |e s l| / |e s f| ≤ ∑ l : Fin m, ∑ l' : Fin m, |e s l| / |e s l'| := by
    apply Finset.sum_le_sum
    intro l _
    exact Finset.single_le_sum (f := fun l' => |e s l| / |e s l'|) (fun _ _ => by positivity)
      (Finset.mem_univ f)
  have h3 : ∑ l : Fin m, ∑ l' : Fin m, |e s l| / |e s l'| ≤
      ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m, |e s' l| / |e s' l'| :=
    Finset.single_le_sum (f := fun s' => ∑ l : Fin m, ∑ l' : Fin m, |e s' l| / |e s' l'|)
      (fun _ _ => by positivity) (Finset.mem_univ s)
  exact h1.trans (h2.trans h3)

/-- No slot of the unit-factor presentation is early at the leading band. -/
private theorem fastUnit_not_early_leading {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (t : Fin (fastUnitFactorPres g (fastChartData A) (fastOmega_pos S) 1 zero_le_one).count) :
    ¬ (fastUnitFactorPres g (fastChartData A) (fastOmega_pos S) 1 zero_le_one).Early (g.leadingNode 1).val t := by
  unfold FlagPresentation.Early
  rw [not_lt]
  change (g.leadingNode 1).val ≤
    flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 ((fastSlotEquiv g).symm t).1)
  unfold flagFirstIndex
  split_ifs with h
  · obtain ⟨hl, hne⟩ := Nat.find_spec h
    by_contra hlt
    have hlt' : (⟨Nat.find h, hl⟩ : Fin m) < g.leadingNode 1 :=
      Fin.lt_iff_val_lt_val.mpr (Nat.lt_of_not_ge hlt)
    exact hne (fastSlotExponent_zero_of_lt_leading g (fastOmega S : ℝ) 1
      ((fastSlotEquiv g).symm t) hlt')
  · exact le_of_lt (g.leadingNode 1).isLt

/-! ### Library part QF: the assembly of the transition for a positive cutoff -/

/-- The shifted presentation values below `N` are the charge terms of the bin's cutoff charts at the shifted clocks. -/
private theorem ftCharges_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (ε₁ ε₂ N : ℝ) (p : ℤ) (x : ComplexSpace (n + k))
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (hL : ((fastChartData A).point x + v).1.1 ≠ 0) :
    (∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}),
        if hν : 0 ≤ ν then
          fastValueShift g (fastChartData A) Φ ε₁ ε₂ ν false p
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x) v
        else 0) =
      ∑ j ∈ Finset.range ⌈N⌉₊, ftChargeAt Φ (fastCutoff ε₁ p) (Nat.le_add_left 1 _) j
        (((fastChartData A).point x + v).1.2 / ((fastChartData A).point x + v).1.1)
        ((fastChartData A).point x + v).1.1 ((fastChartData A).point x + v).2 := by
  rw [finsum_fastChargeSet_lt N (fun ν hν => fastValueShift g (fastChartData A) Φ ε₁ ε₂ ν false p
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x) v)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hv := fastValueShift_eq_fastChargeTerm g Φ ε₁ ε₂ j p x v
  simp only at hv
  rw [hv]
  unfold ftChargeAt ftDamp
  rw [div_mul_cancel₀ _ hL]
  simp only [neg_mul]

set_option maxHeartbeats 16000000 in
/-- The leading fast-damping transition at shifted points for a positive cutoff. -/
private theorem fastShiftedTransitionBalls_of_pos (h : S.damped = true) (P : MixedFastPassage S)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ K₁ ρ : ℝ, 0 < ρ ∧ FastShiftedTransitionBalls P g Φ κ N ε K₁ ρ := by
  have hδ : 0 < min (ε / 2) (N / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨K₀, Kt, hK₀6, hKt, htrans⟩ := ftShifted_transition h Φ P N (min (ε / 2) (N / 2)) hN hδ
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc_nonneg : 0 ≤ Sc :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  let ε_target : ℝ := min 1 (Real.log 2 / (1 + Sc))
  have hε_tar_pos : 0 < ε_target :=
    lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by positivity))
  have hε_tar_le_1 : ε_target ≤ 1 := min_le_left _ _
  have hε_tar_log : (1 + Sc) * ε_target ≤ Real.log 2 := by
    have h1 : ε_target ≤ Real.log 2 / (1 + Sc) := min_le_right _ _
    have hpos : 0 < 1 + Sc := by positivity
    calc
      (1 + Sc) * ε_target ≤ (1 + Sc) * (Real.log 2 / (1 + Sc)) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
      _ = Real.log 2 := mul_div_cancel₀ _ hpos.ne'
  obtain ⟨C₀, ε₀, hC₀, hε₀, _, _, hmove⟩ :=
    fastCentral_ball_motion_scales g κ hε_tar_pos hε_tar_le_1
  have hω : 0 < (fastOmega S : ℝ) := fastOmega_pos S
  let Mω : ℝ := max (max N 1) (fastOmega S : ℝ)
  have hMω : 0 < Mω := lt_of_lt_of_le one_pos ((le_max_right N 1).trans (le_max_left _ _))
  let ρ_box : ℝ := min (mixedFastPassageAmplitude (mixedRoomData S))
    (min (S.stateRadius / 8) (S.parameterRadius / 4))
  have hρ_box_pos : 0 < ρ_box := lt_min (mixedFastPassageAmplitude_pos S)
    (lt_min (div_pos S.stateRadius_positive (by norm_num))
      (div_pos S.parameterRadius_positive (by norm_num)))
  let ρ_coeff : ℝ := min κ.amplitude (min κ.state κ.parameter)
  have hρ_coeff_pos : 0 < ρ_coeff := lt_min κ.amplitude_pos (lt_min κ.state_pos κ.parameter_pos)
  let ρ : ℝ := min (1 / 4) (min ρ_box (min ρ_coeff (Real.log 2 / Mω)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num)
    (lt_min hρ_box_pos (lt_min hρ_coeff_pos (div_pos (Real.log_pos (by norm_num)) hMω)))
  have hρ_le4 : ρ ≤ 1 / 4 := min_le_left _ _
  have hρ_box : ρ ≤ ρ_box := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_coeff : ρ ≤ ρ_coeff := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_log : ρ ≤ Real.log 2 / Mω :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_slot : (1 + ρ) * Real.exp (max (max N 1) (fastOmega S : ℝ) * ρ) ≤ 3 := by
    have h1 : Mω * ρ ≤ Real.log 2 := by
      have := (le_div_iff₀ hMω).mp hρ_log; linarith
    have h2 : Real.exp (Mω * ρ) ≤ 2 :=
      (Real.exp_le_exp.mpr h1).trans (Real.exp_log (by norm_num)).le
    have h3 : 0 ≤ Real.exp (Mω * ρ) := (Real.exp_pos _).le
    have h4 : (1 + ρ) * Real.exp (Mω * ρ) ≤ (5 / 4) * 2 :=
      mul_le_mul (by linarith) h2 h3 (by norm_num)
    change (1 + ρ) * Real.exp (Mω * ρ) ≤ 3
    linarith
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_clock_box_bound_local κ
  have hA₁ : 0 < g.leadingCoeff 1 := g.leading_pos 1
  refine ⟨Kt * Real.exp (N * (R₀ + 1) + |N - ε| * g.leadingCoeff 1), ρ, hρ_pos, C₀, ε₀, hC₀, hε₀, ?_⟩
  intro W hW_side M pw εm
  have hW_base : 2 + fastExtraWeight g ≤ W.minimumSideWeight := by
    have hEW : 0 ≤ 2 + fastExtraWeight g := by linarith [fastExtraWeight_nonneg g]
    calc
      2 + fastExtraWeight g = 1 * (2 + fastExtraWeight g) := (one_mul _).symm
      _ ≤ max 1 (N / ε) * (2 + fastExtraWeight g) :=
        mul_le_mul_of_nonneg_right (le_max_left 1 (N / ε)) hEW
      _ ≤ W.minimumSideWeight := hW_side
  -- the constants of the fringe
  let r : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0
  have hr : 0 < r := div_pos (g.leading_pos 1) (g.leading_pos 0)
  let ηd : ℝ := κ.cutoff / (70 * N * r * Real.exp (3 * κ.backgroundBound))
  have hηd : 0 < ηd := div_pos κ.cutoff_pos (by positivity)
  let KF : ℝ := max (max 64 (16 / ηd)) (4 * K₀ + 512)
  have hKF64 : 64 ≤ KF := (le_max_left _ _).trans (le_max_left _ _)
  have hKFη : 16 / ηd ≤ KF := (le_max_right _ _).trans (le_max_left _ _)
  have hKFK : 4 * K₀ + 512 ≤ KF := le_max_right _ _
  let Kc : ℝ := max (4 * P.offset) (max (1 / (fastOmega S : ℝ) + 1) (K₀ + 1))
  let Ka : ℝ := max (4 * P.offset) (8 * K₀)
  obtain ⟨Hf, hHf, hf⟩ := fastFringe_clock_gap g κ KF 1 one_pos W hW_base M pw εm
  obtain ⟨H₁, hH₁, h₁⟩ := fastCentral_cover_clocks g κ (2 * P.threshold) Kc W hW_base M pw εm
  obtain ⟨H₂, hH₂, h₂⟩ := fastCentral_cover_angles_strong g κ Ka W hW_base M pw εm
  obtain ⟨K_fac, hK_fac1, hK_fac⟩ := exists_fastSlotFactor_bound g κ 1
  have hδs : 0 < (κ.slot / 2) / (K_fac * Real.exp (∑ s : FastSlotIndex g, ∑ l : Fin m,
      |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l|)) := by
    have := κ.slot_pos; positivity
  obtain ⟨H₃, hH₃, h₃⟩ := presentation_argument_small_box
    (fastUnitFactorPres g (fastChartData A) (fastOmega_pos S) 1 zero_le_one) κ.box W 1
    (fun w _ t => by simp [fastUnitFactorPres])
    (fun t hft => le_trans (add_le_add (le_refl 2) (fastExtraWeight_ge_slot g ((fastSlotEquiv g).symm t) ⟨_, hft⟩))
      hW_base)
    M pw εm hδs
  refine ⟨thresholdJoin Hf (thresholdJoin H₁ (thresholdJoin H₂ H₃)),
    thresholdJoin_comparisons hHf (thresholdJoin_comparisons hH₁ (thresholdJoin_comparisons hH₂ hH₃)), ?_⟩
  intro T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz hready p Wb hWb hbin₀ hsc x hx
  simp only [ready_thresholdJoin] at hready
  obtain ⟨hrf, hr₁, hr₂, hr₃⟩ := hready
  have hz_dom : z ∈ (T.geometry.room sign (g.leadingNode 1)).domain := hz.1
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7⟩ :=
    hf T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz hrf
  obtain ⟨hord_z, hLre_z, hWre_z, hK_z⟩ :=
    h₁ T hT_box hT_rooms hT_M hT_buf hT_poly (fun u _ => hT_err u) sign (g.leadingNode 1) z le_rfl hz_dom hr₁
  have hang_z := h₂ T hT_box hT_rooms hT_M hT_buf hT_poly hT_err sign z hz_dom hr₂
  have harg := h₃ T hT_rooms hT_box hT_M hT_buf hT_poly (fun u _ => hT_err u) sign (g.leadingNode 1) z hz_dom hr₃
  obtain ⟨hord_diff, hord2, hdist_clk, hB_diff, hZ_diff⟩ :=
    hmove Wb hWb (T.input z) hord_z hsc x hx
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hw₀_box : complexOrdinaryPart (T.input z) ∈ κ.box := by
    rw [hord_input]
    exact hT_box sign (g.leadingNode 1) z hz_dom
  obtain ⟨hx_ball1, hx_ball2, _, _, _, _, _⟩ :=
    fastTransition_ordinary_ball g Φ κ hw₀_box hord_diff
  have hbin_x : binModulus (fastExtension D) g.ratioNode x ∈ binRange p :=
    (fastTransition_binModulus_mem_binRange g hε_tar_pos.le hε_tar_log
      (hB_diff g.ratioNode) hZ_diff hbin₀).1
  have hZ1 : ∀ l : Fin m, g.leadingNode 1 ≤ l →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) (T.input z) l‖ ≤ 1 :=
    fun l hl => (hZ_diff l hl).trans hε_tar_le_1
  have hslot1 := fastSlotArgument_ball_bound g κ 1 zero_le_one hK_fac1 hK_fac
    (Metric.ball_subset_closedBall hx_ball2) hZ1 (fun t => harg t (fastUnit_not_early_leading g t))
  -- the center clocks
  set L₀ : ℂ := ((fastChartData A).point (T.input z)).1.1 with hL₀_def
  set W₀ : ℂ := ((fastChartData A).point (T.input z)).1.2 with hW₀_def
  have hT132 : 132 ≤ P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hoff : 1 ≤ P.offset := P.offset_large
  have hL₀n : L₀.re ≤ ‖L₀‖ := Complex.re_le_norm L₀
  have hW₀n : W₀.re ≤ ‖W₀‖ := Complex.re_le_norm W₀
  have hL₀ne : L₀ ≠ 0 := by
    intro h0
    have h1 : (0 : ℝ) < L₀.re := by linarith
    rw [h0, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  have hlogL₀ : 0 ≤ Real.log ‖L₀‖ := Real.log_nonneg (by linarith)
  have hlog1 : 0 ≤ Real.log ‖L₀‖ + 1 := by linarith
  have hK : 4 * P.offset * (Real.log ‖L₀‖ + 1) < L₀.re :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog1) hK_z
  have hL_re_omega : ((1 / (fastOmega S : ℝ)) + 1) * (Real.log ‖L₀‖ + 1) ≤ L₀.re :=
    le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hlog1) hK_z)
  have hKc1 : (K₀ + 1) * (Real.log ‖L₀‖ + 1) ≤ L₀.re :=
    le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hlog1) hK_z)
  have hang : ‖L₀‖ < (5 / 2 : ℝ) * L₀.re ∨
      (0 < (W₀ * (starRingEnd ℂ) L₀).re ∧
        4 * P.offset * (Real.log ‖L₀‖ + 1) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re) := by
    rcases hang_z with hs | ⟨hp, ha⟩
    · exact Or.inl hs
    · refine Or.inr ⟨hp, le_trans ?_ ha⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog1) (norm_nonneg _)
  have hc512 : 512 ≤ ‖W₀ / L₀‖ := le_trans (by linarith) hF3
  have hc_re : -(‖W₀ / L₀‖ / 4) ≤ (W₀ / L₀).re := ftRe_div_ge hL₀ne hF1
  have hLW0 : 0 ≤ ‖L₀‖ * W₀.re := mul_nonneg (norm_nonneg _) (by linarith)
  have hgap4 : 4 * ‖L₀‖ * W₀.re ≤ ‖W₀‖ * L₀.re := by
    have h1 : 4 * (‖L₀‖ * W₀.re) ≤ KF * (‖L₀‖ * W₀.re) := mul_le_mul_of_nonneg_right (by linarith) hLW0
    have e1 : KF * (‖L₀‖ * W₀.re) = KF * ‖L₀‖ * W₀.re := by ring
    have e2 : 1 * ‖W₀‖ * L₀.re = ‖W₀‖ * L₀.re := by ring
    linarith
  have hc_im : 10 * ‖W₀ / L₀‖ / ‖L₀‖ ≤ |(W₀ / L₀).im| := by
    have hIm₀ := abs_im_div_ge_of_cosGap (by linarith : 0 < L₀.re) (by linarith : 0 ≤ W₀.re) hgap4
    refine le_trans ?_ hIm₀
    have hLp : 0 < ‖L₀‖ := by linarith
    rw [div_le_div_iff₀ hLp (by positivity)]
    have : 0 ≤ ‖W₀ / L₀‖ := norm_nonneg _
    have h20 : (20 : ℝ) ≤ L₀.re := by linarith
    have := mul_le_mul_of_nonneg_left h20 (mul_nonneg this hLp.le)
    nlinarith
  have hbox' : ∀ w ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius,
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S :=
    fun w hw => hbox w (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hw)
  have hdist : dist ((fastChartData A).point x).1 (L₀, W₀) < 1 / 2 := hdist_clk
  obtain ⟨hx_base, hroom⟩ := fastExpansionBase_and_shiftedRoom_of_ball P g Φ κ hbox' hρ_pos.le
    (by linarith) hρ_box hρ_coeff hρ_slot hLre_z hWre_z hK hL_re_omega hang hc512 hc_re hc_im
    hx_ball1 hbin_x hdist hslot1
  refine ⟨hx_base, fun v hv => ?_⟩
  obtain ⟨hshift_mem, hroom_ν⟩ := hroom v hv
  refine ⟨hshift_mem, hroom_ν, ?_⟩
  -- the shifted clocks
  have hv1 : ‖v.1‖ < 1 / 4 := lt_of_le_of_lt (norm_fst_le v) (lt_of_lt_of_le hv hρ_le4)
  have hq1 : ‖((fastChartData A).point x + v).1 - (L₀, W₀)‖ ≤ 1 := by
    have e : ((fastChartData A).point x + v).1 - (L₀, W₀) = (((fastChartData A).point x).1 - (L₀, W₀)) + v.1 := by
      simp only [Prod.fst_add]; abel
    rw [e]
    have := norm_add_le (((fastChartData A).point x).1 - (L₀, W₀)) v.1
    rw [dist_eq_norm] at hdist
    linarith
  have hqL : ‖((fastChartData A).point x + v).1.1 - L₀‖ ≤ 1 :=
    (norm_fst_le (((fastChartData A).point x + v).1 - (L₀, W₀))).trans hq1
  have hqW : ‖((fastChartData A).point x + v).1.2 - W₀‖ ≤ 1 :=
    (norm_snd_le (((fastChartData A).point x + v).1 - (L₀, W₀))).trans hq1
  -- the coefficient point
  have hroom0 := hroom_ν 0 le_rfl ⟨0, Nat.cast_zero⟩ hN
  obtain ⟨-, hamp2, hst2, hpar2, -⟩ := hroom0
  have hamp : ‖fastAmplitudes ((fastChartData A).point x + v).2‖ ≤ Φ.amplitude / 2 := by
    have := κ.amplitude_le
    exact le_of_lt (lt_of_lt_of_le hamp2 (by linarith))
  have hst : ‖((fastChartData A).point x + v).2.2.2.1‖ ≤ Φ.stateRadius := by
    have := κ.state_le
    exact le_of_lt (lt_of_lt_of_le hst2 (by linarith))
  have hpar : ‖((fastChartData A).point x + v).2.2.2.2 - complexify S.parameterCenter‖ < Φ.parameterRadius := by
    have := κ.parameter_le
    exact lt_of_lt_of_le hpar2 (by linarith)
  -- the center facts for the transition
  have hL16 : 16 ≤ ‖L₀‖ := by linarith
  have hW16 : 16 ≤ ‖W₀‖ := by linarith
  have h64 : 64 * ‖L₀‖ * W₀.re ≤ ‖W₀‖ * L₀.re := by
    have h1 : 64 * (‖L₀‖ * W₀.re) ≤ KF * (‖L₀‖ * W₀.re) := mul_le_mul_of_nonneg_right hKF64 hLW0
    have e1 : KF * (‖L₀‖ * W₀.re) = KF * ‖L₀‖ * W₀.re := by ring
    have e2 : 1 * ‖W₀‖ * L₀.re = ‖W₀‖ * L₀.re := by ring
    linarith
  have h16 : 16 * ‖L₀‖ * W₀.re ≤ ηd * ‖W₀‖ * L₀.re := by
    have h1 : 16 * (‖L₀‖ * W₀.re) ≤ ηd * (KF * (‖L₀‖ * W₀.re)) := by
      have e : 16 * (‖L₀‖ * W₀.re) = ηd * ((16 / ηd) * (‖L₀‖ * W₀.re)) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKFη hLW0) hηd.le
    have h2 : ηd * (KF * (‖L₀‖ * W₀.re)) ≤ ηd * (1 * ‖W₀‖ * L₀.re) := by
      have e1 : KF * (‖L₀‖ * W₀.re) = KF * ‖L₀‖ * W₀.re := by ring
      rw [e1]; exact mul_le_mul_of_nonneg_left hF2 hηd.le
    have e3 : ηd * (1 * ‖W₀‖ * L₀.re) = ηd * ‖W₀‖ * L₀.re := by ring
    linarith
  obtain ⟨hbinc1, hbinc2⟩ := ftCenter_bin (c₀ := ‖W₀ / L₀‖) κ.cutoff_pos hr hN κ.cutoff_small hbin₀
    hF5 hF6 (le_trans hKFK hF3) rfl
  have hlogs : (4 * K₀ + 4) * (Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖)) ≤ W₀.re := by
    have hl0 : 0 ≤ Real.log (2 + ‖W₀ / L₀‖) + Real.log (2 + ‖L₀‖) := by
      have h1 := Real.log_nonneg (by linarith [norm_nonneg (W₀ / L₀)] : (1 : ℝ) ≤ 2 + ‖W₀ / L₀‖)
      have h2 := Real.log_nonneg (by linarith [norm_nonneg L₀] : (1 : ℝ) ≤ 2 + ‖L₀‖)
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hl0) hF4
  have hang₀ : ‖L₀‖ < (5 / 2 : ℝ) * L₀.re ∨ (‖W₀‖ * ‖L₀‖ / 4 ≤ (W₀ * (starRingEnd ℂ) L₀).re ∧
      8 * K₀ * (Real.log ‖L₀‖ + 1) * ‖W₀‖ ≤ ‖L₀‖ * W₀.re) := by
    rcases hF7 with hs | hq
    · exact Or.inl hs
    · rcases hang_z with hs | ⟨_, ha⟩
      · exact Or.inl hs
      · refine Or.inr ⟨hq, le_trans ?_ ha⟩
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog1)
          (norm_nonneg _)
  have hmain := htrans (fastCutoff κ.cutoff p) (Nat.le_add_left 1 _) ηd L₀ W₀
    ((fastChartData A).point x + v).1.1 ((fastChartData A).point x + v).1.2 ((fastChartData A).point x + v).2
    hL16 hW16 (by linarith) hKc1 hF1 h64 hηd.le h16 hbinc1 hlogs hbinc2 hang₀ hqL hqW hpar hamp hst
    hshift_mem.2
  -- identify the output and the sum
  have hqLne : ((fastChartData A).point x + v).1.1 ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hqL
    linarith
  rw [ftCharges_eq g Φ κ.cutoff κ.gevrey N p x v hqLne]
  change ‖P.output (((fastChartData A).point x + v).1.1, ((fastChartData A).point x + v).1.2)
      ((fastChartData A).point x + v).2 - _‖ ≤ _
  refine hmain.trans ?_
  -- the exponent
  have hbg : ∀ l, (T.geometry.determination sign (g.leadingNode 1)).background z l =
      (fastExtension D).background (T.ordinary.value z) l :=
    hT_rooms.1 sign (g.leadingNode 1) z hz_dom
  have hlow := fastSideWeight_clock_re_lower g hε hN hW_side T hz hbg
  have hrem : ‖((fastChartData A).clock 1).value (complexOrdinaryPart (T.input z))‖ ≤ R₀ := by
    have hcb : complexOrdinaryPart (T.input z) ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hw₀_box).2)
    exact hR₀ _ hcb 1
  have hscale_i_eq : flagScales (fastExtension D) (T.input z) (g.leadingNode 1) =
      (T.geometry.determination sign (g.leadingNode 1)).scale (g.leadingNode 1) z :=
    flagScales_input_eq_scale (fastExtension D) T hz_dom hbg (g.leadingNode 1)
  have hs₀ : 0 ≤ (flagScales (fastExtension D) (T.input z) (g.leadingNode 1)).re := by
    rw [hscale_i_eq]
    have href_pos := T.geometry.reference_positive sign (g.leadingNode 1) (g.leadingNode 1) z.re hz_dom.1
    have hden_pos : 0 < (1 + T.path.referenceLog (g.leadingNode 1) z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    exact (div_pos (Real.exp_pos _) hden_pos).le.trans
      (T.geometry.retained_buffer sign (g.leadingNode 1) (g.leadingNode 1) z le_rfl hz_dom)
  have hZre : |(flagScales (fastExtension D) x (g.leadingNode 1)).re -
      (flagScales (fastExtension D) (T.input z) (g.leadingNode 1)).re| ≤ 1 := by
    have := (Complex.abs_re_le_norm _).trans (hZ1 (g.leadingNode 1) le_rfl)
    rwa [Complex.sub_re] at this
  have hWq : W₀.re - 1 ≤ ((fastChartData A).point x + v).1.2.re := by
    have := Complex.abs_re_le_norm (((fastChartData A).point x + v).1.2 - W₀)
    rw [Complex.sub_re] at this
    linarith [(abs_le.mp this).1]
  exact ftExp_convert hN hε hA₁ hs₀ (by linarith [(abs_le.mp hZre).2]) (by linarith [(abs_le.mp hZre).1])
    (by linarith) hKt (by linarith) (by linarith)

end FtCoreLibrary

/-- The leading fast-damping transition holds on balls about the far fringe points uniformly for shifts of the clocks and
the coefficient point of some fixed size, with some expansion constant. Source: `08-mixed.tex:677–690,918–1006`. -/
theorem fastCentral_transition_shifted (h : S.damped = true) (P : MixedFastPassage S)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ)
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S)
    (N ε : ℝ) (hε : 0 < ε) : ∃ K₁ ρ : ℝ, 0 < ρ ∧ FastShiftedTransitionBalls P g Φ κ N ε K₁ ρ := by
  rcases le_or_gt N 0 with hN | hN
  · exact fastShiftedTransitionBalls_of_nonpos P g Φ κ hbox hN hε
  · exact fastShiftedTransitionBalls_of_pos h P g Φ κ hbox hN hε

end Hilbert16.MixedLayers
