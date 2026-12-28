import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevrey
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.GevreyGrowthAbsorption
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallPrefactorBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallSlotShiftBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallStageBasic
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallTaylorOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Taylor coefficients of the retirement tail are bounded independently of the bin
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A truncated geometric sum is at most the binomial power. -/
private theorem smallBinT_geom_le_pow' (x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    ∑ q ∈ Finset.range (K + 1), x ^ q ≤ (1 + x) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : x ^ K ≤ (1 + x) ^ K := pow_le_pow_left₀ hx (by linarith) K
      have h3 : x ^ (K + 1) ≤ x * (1 + x) ^ K := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 hx
      have h4 : (1 + x) ^ (K + 1) = (1 + x) ^ K + x * (1 + x) ^ K := by ring
      linarith

/-- A truncated geometric sum is at most the binomial power. -/
private theorem smallBinT_geom_le_pow (x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    ∑ q ∈ Finset.range K, x ^ q ≤ (1 + x) ^ K := by
  refine le_trans ?_ (smallBinT_geom_le_pow' x hx K)
  rw [Finset.sum_range_succ]
  have : 0 ≤ x ^ K := pow_nonneg hx K
  linarith

set_option maxHeartbeats 4000000 in
/-- The part of the optimal polynomial of degree `J` beyond a fixed degree `N`, divided by `h^(N+1)`, is bounded
independently of `J` whenever `J ‖h‖` is at most the frozen Gevrey cutoff: each damping series is the sum of the
Taylor coefficients of the actual terms, which obey Cauchy bounds on their mass disks, and the extra powers of the mass
are absorbed by the geometric mass fibers. Source: `08-mixed.tex:737–768,1166–1183`. -/
theorem smallBin_tailPolynomial_norm_le {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (l J : ℕ) (y : ℂ × MixedCoefficientPoint S),
      y ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) → ∀ h : ℂ,
      (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio →
      ‖∑ q ∈ Finset.range (J - N),
          mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) y * h ^ q‖ ≤ Ct := by
  classical
  let lam : ℝ := 64 * mixedContourBase (mixedRoomData S)
  let Dd := mixedSmallGevreyData G lam I.disks I.actual ν
  let ρ : ℝ := Dd.radius
  have hρ : 0 < ρ := Dd.radius_positive
  let η : ℝ := Dd.ratio
  have hη0 : 0 < η := Dd.ratio_positive
  have hη1 : η < 1 := Dd.ratio_small
  have hsq0 : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have hsq1 : Real.sqrt η < 1 := by
    calc Real.sqrt η < Real.sqrt 1 := Real.sqrt_lt_sqrt hη0.le hη1
      _ = 1 := Real.sqrt_one
  let Kgrow : ℝ := 2 * Real.exp ((-Real.log η) / 8)
  have hKgrow : 0 ≤ Kgrow := by positivity
  have hpolySum : Summable (fun M : ℕ => ((M : ℝ) + 1) ^ (N + 1) * Real.sqrt η ^ M) := by
    have h1 : Summable (fun M : ℕ => ((M : ℝ) ^ (N + 1) + 1 * 1) * Real.sqrt η ^ M) := by
      have hA := summable_pow_mul_geometric_of_norm_lt_one (N + 1)
        (show ‖Real.sqrt η‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hsq0]; exact hsq1)
      have hB := summable_geometric_of_lt_one hsq0.le hsq1
      simpa [add_mul] using hA.add hB
    refine Summable.of_nonneg_of_le (fun M => by positivity) (fun M => ?_)
      ((h1.mul_left ((2 : ℝ) ^ (N + 1))))
    have hM : ((M : ℝ) + 1) ^ (N + 1) ≤ 2 ^ (N + 1) * ((M : ℝ) ^ (N + 1) + 1 * 1) := by
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      rcases le_total (M : ℝ) 1 with hle | hle
      · calc ((M : ℝ) + 1) ^ (N + 1) ≤ 2 ^ (N + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ 2 ^ (N + 1) * ((M : ℝ) ^ (N + 1) + 1 * 1) := by
              have : (0 : ℝ) ≤ (M : ℝ) ^ (N + 1) := by positivity
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (N + 1)]
      · calc ((M : ℝ) + 1) ^ (N + 1) ≤ (2 * M) ^ (N + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2 ^ (N + 1) * (M : ℝ) ^ (N + 1) := by rw [mul_pow]
          _ ≤ 2 ^ (N + 1) * ((M : ℝ) ^ (N + 1) + 1 * 1) := by
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (N + 1)]
    calc ((M : ℝ) + 1) ^ (N + 1) * Real.sqrt η ^ M
        ≤ (2 ^ (N + 1) * ((M : ℝ) ^ (N + 1) + 1 * 1)) * Real.sqrt η ^ M :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (N + 1) * (((M : ℝ) ^ (N + 1) + 1 * 1) * Real.sqrt η ^ M) := by ring
  set Spoly : ℝ := ∑' M : ℕ, ((M : ℝ) + 1) ^ (N + 1) * Real.sqrt η ^ M with hSpoly
  refine ⟨ρ⁻¹ ^ (N + 1) * (Dd.fiberConstant * (Kgrow * Spoly)), ?_, ?_⟩
  · have := Dd.fiberConstant_positive
    have : 0 ≤ Spoly := tsum_nonneg (fun M => by positivity)
    positivity
  intro l J y hy h hJ
  let f : MixedSmallActualIndex S → ℂ → ℂ := fun i z => mixedSmallActualTerm S ν l i (z, y)
  let Tcalc : NormalizedTaylorCalculus := normalizedTaylorCalculus
  have hcoef : ∀ e, mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν e) y =
      ∑' i, gevreyTaylorCoefficient (f i) e := by
    intro e
    rw [← I.actual.coefficient_eq ν hν l e y hy]
    simp [mixedSmallActualCoefficient, gevreyTaylorCoefficient, f]
  have hcoefSum : ∀ e, Summable fun i => gevreyTaylorCoefficient (f i) e := by
    intro e
    simpa [f, gevreyTaylorCoefficient] using I.actual.coefficient_summable ν hν l e y hy
  have hcauchy : ∀ i e, ‖gevreyTaylorCoefficient (f i) e‖ ≤
      Dd.majorant i / (ρ / (1 + (Dd.mass i : ℝ))) ^ e := by
    intro i e
    have hR : 0 < ρ / (1 + (Dd.mass i : ℝ)) := div_pos hρ (by positivity)
    exact Tcalc.coefficient (f i) _ (Dd.majorant i) hR (Dd.nonnegative i)
      (I.actual.term_disk ν hν l i y hy).1 (I.actual.term_disk ν hν l i y hy).2 e
  -- the sum as a sum over the actual indices
  have hswap : ∑ q ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) y * h ^ q =
      ∑' i, ∑ q ∈ Finset.range (J - N), gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q := by
    have := Summable.tsum_finsetSum (s := Finset.range (J - N))
      (f := fun q i => gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q)
      (fun q _ => (hcoefSum (N + 1 + q)).mul_right (h ^ q))
    rw [this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hcoef, tsum_mul_right]
  -- a positive radius above `‖h‖` with the same budget
  have hCut : 0 < geometricGevreyCutoff ρ η := by
    unfold geometricGevreyCutoff
    have hlog : 0 < -Real.log η := by
      have := Real.log_neg hη0 hη1
      linarith
    exact lt_min one_pos (by positivity)
  set t : ℝ := max ‖h‖ (geometricGevreyCutoff ρ η / ((J : ℝ) + 1)) with ht
  have htpos : 0 < t := lt_of_lt_of_le (div_pos hCut (by positivity)) (le_max_right _ _)
  have hth : ‖h‖ ≤ t := le_max_left _ _
  have hJt : (J : ℝ) * t ≤ geometricGevreyCutoff ρ η := by
    rcases le_total ‖h‖ (geometricGevreyCutoff ρ η / ((J : ℝ) + 1)) with hle | hle
    · rw [ht, max_eq_right hle, mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [ht, max_eq_left hle]
      exact hJ
  let gM : ℕ → ℝ := fun M => ((M : ℝ) + 1) ^ (N + 1) * (1 + (1 + (1 + (M : ℝ)) * t / ρ) ^ J)
  have hg0 : ∀ M, 0 ≤ gM M := fun M => by positivity
  have hgrow : ∀ M, η ^ M * gM M ≤ Kgrow * (((M : ℝ) + 1) ^ (N + 1) * Real.sqrt η ^ M) := by
    intro M
    have h := gevrey_high_mass_growth ρ η hρ hη0 hη1 M t htpos J hJt
    calc η ^ M * gM M = ((M : ℝ) + 1) ^ (N + 1) * (η ^ M * (1 + (1 + (1 + (M : ℝ)) * t / ρ) ^ J)) := by
          simp only [gM]; ring
      _ ≤ ((M : ℝ) + 1) ^ (N + 1) * (2 * Real.exp ((-Real.log η) / 8) * Real.sqrt η ^ M) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = Kgrow * (((M : ℝ) + 1) ^ (N + 1) * Real.sqrt η ^ M) := by simp only [Kgrow]; ring
  have hscalar : Summable fun M : ℕ => η ^ M * gM M :=
    (hpolySum.mul_left Kgrow).of_nonneg_of_le (fun M => mul_nonneg (pow_nonneg hη0.le _) (hg0 M)) hgrow
  have hweighted := (geometricMassCalculus (I := MixedSmallActualIndex S)).weighted_sum Dd.mass
    Dd.majorant η Dd.fiberConstant Dd.nonnegative Dd.summable hη0 hη1
    Dd.fiberConstant_positive.le Dd.geometric gM hg0 hscalar
  -- the pointwise bound
  have hpoint : ∀ i, ‖∑ q ∈ Finset.range (J - N), gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q‖ ≤
      ρ⁻¹ ^ (N + 1) * (Dd.majorant i * gM (Dd.mass i)) := by
    intro i
    set R : ℝ := ρ / (1 + (Dd.mass i : ℝ)) with hR
    have hRpos : 0 < R := div_pos hρ (by positivity)
    have hRinv : R⁻¹ = (1 + (Dd.mass i : ℝ)) / ρ := by rw [hR, inv_div]
    have hx0 : 0 ≤ ‖h‖ / R := by positivity
    calc ‖∑ q ∈ Finset.range (J - N), gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q‖
        ≤ ∑ q ∈ Finset.range (J - N), Dd.majorant i / R ^ (N + 1) * (‖h‖ / R) ^ q := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [norm_mul, norm_pow]
          have hc : ‖gevreyTaylorCoefficient (f i) (N + 1 + q)‖ ≤ Dd.majorant i / R ^ (N + 1 + q) :=
            hcauchy i (N + 1 + q)
          have hR0 := hRpos.ne'
          calc ‖gevreyTaylorCoefficient (f i) (N + 1 + q)‖ * ‖h‖ ^ q
              ≤ Dd.majorant i / R ^ (N + 1 + q) * ‖h‖ ^ q := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = Dd.majorant i / R ^ (N + 1) * (‖h‖ / R) ^ q := by
                have key : ∀ (a b c : ℝ), a / c ^ (N + 1 + q) * b ^ q = a / c ^ (N + 1) * (b / c) ^ q := by
                  intro a b c
                  rw [div_pow, pow_add]
                  ring
                exact key _ _ _
      _ = Dd.majorant i / R ^ (N + 1) * ∑ q ∈ Finset.range (J - N), (‖h‖ / R) ^ q := by
          rw [Finset.mul_sum]
      _ ≤ Dd.majorant i / R ^ (N + 1) * (1 + ‖h‖ / R) ^ J := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (Dd.nonnegative i) (by positivity))
          calc ∑ q ∈ Finset.range (J - N), (‖h‖ / R) ^ q ≤ (1 + ‖h‖ / R) ^ (J - N) :=
                smallBinT_geom_le_pow _ hx0 _
            _ ≤ (1 + ‖h‖ / R) ^ J := pow_le_pow_right₀ (by linarith) (Nat.sub_le J N)
      _ ≤ Dd.majorant i / R ^ (N + 1) * (1 + (1 + (1 + (Dd.mass i : ℝ)) * t / ρ) ^ J) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (Dd.nonnegative i) (by positivity))
          have hle : 1 + ‖h‖ / R ≤ 1 + (1 + (Dd.mass i : ℝ)) * t / ρ := by
            have : ‖h‖ / R = (1 + (Dd.mass i : ℝ)) * ‖h‖ / ρ := by rw [hR]; field_simp
            rw [this]
            gcongr
          have := pow_le_pow_left₀ (by positivity) hle J
          linarith
      _ = ρ⁻¹ ^ (N + 1) * (Dd.majorant i * gM (Dd.mass i)) := by
          simp only [gM]
          have e : Dd.majorant i / R ^ (N + 1) =
              ρ⁻¹ ^ (N + 1) * (Dd.majorant i * ((Dd.mass i : ℝ) + 1) ^ (N + 1)) := by
            rw [hR, div_pow, div_div_eq_mul_div, inv_pow]
            ring
          rw [e]
          ring
  have hu : Summable (fun i => Dd.majorant i * gM (Dd.mass i)) := hweighted.1
  have hnormSum : Summable fun i =>
      ‖∑ q ∈ Finset.range (J - N), gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q‖ :=
    (hu.mul_left (ρ⁻¹ ^ (N + 1))).of_nonneg_of_le (fun i => norm_nonneg _) hpoint
  rw [hswap]
  calc ‖∑' i, ∑ q ∈ Finset.range (J - N), gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q‖
      ≤ ∑' i, ‖∑ q ∈ Finset.range (J - N), gevreyTaylorCoefficient (f i) (N + 1 + q) * h ^ q‖ :=
        norm_tsum_le_tsum_norm hnormSum
    _ ≤ ∑' i, ρ⁻¹ ^ (N + 1) * (Dd.majorant i * gM (Dd.mass i)) :=
        hnormSum.tsum_le_tsum hpoint (hu.mul_left _)
    _ = ρ⁻¹ ^ (N + 1) * ∑' i, Dd.majorant i * gM (Dd.mass i) := tsum_mul_left
    _ ≤ ρ⁻¹ ^ (N + 1) * (Dd.fiberConstant * ∑' M : ℕ, η ^ M * gM M) :=
        mul_le_mul_of_nonneg_left hweighted.2 (by positivity)
    _ ≤ ρ⁻¹ ^ (N + 1) * (Dd.fiberConstant * (Kgrow * Spoly)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ Dd.fiberConstant_positive.le
        calc ∑' M : ℕ, η ^ M * gM M ≤ ∑' M : ℕ, Kgrow * (((M : ℝ) + 1) ^ (N + 1) * Real.sqrt η ^ M) :=
              hscalar.tsum_le_tsum hgrow (hpolySum.mul_left Kgrow)
          _ = Kgrow * Spoly := by rw [tsum_mul_left]

open Classical

/-- On the doubled chart ball the ratio unit is at least the real leading ratio times `exp(-3B)`.
Source: `08-mixed.tex:120–126,1166–1183`. -/
private theorem smallPrefix_unit_floor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hreal : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    have h0' := (Complex.abs_re_le_norm _).trans hB0
    have h1' := (Complex.abs_re_le_norm _).trans hB1
    have hk' := (Complex.abs_re_le_norm _).trans hBk
    have h0lo : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re :=
      (abs_le.mp h0').1
    have h1hi : ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
      (abs_le.mp h1').2
    have hkhi : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
      (abs_le.mp hk').2
    simp only [Complex.sub_re]
    linarith [h0lo, h1hi, hkhi]
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hreal)
    (div_nonneg h0.le h1.le)

/-- Twice the slot polydisc keeps both clock corrections within `1/4`.
Source: `08-mixed.tex:105–111,1166–1183`. -/
private theorem smallPrefix_theta_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) (c : Fin 2) :
    ‖smallTheta g c z‖ ≤ 1 / 4 := by
  classical
  have hslotSum : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have hnn : 0 ≤ ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    have := κ.slot_small
    nlinarith [κ.slot_pos, hnn]
  have hsum : (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    refine Finset.sum_le_sum fun s _ => ?_
    rcases (show c.val = 0 ∨ c.val = 1 by omega) with hc | hc
    · have hc0 : c = 0 := Fin.ext hc
      subst hc0
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hc1 : c = 1 := Fin.ext hc
      subst hc1
      exact le_add_of_nonneg_left (norm_nonneg _)
  calc
    ‖smallTheta g c z‖ = ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := by
      simp [smallTheta]
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (2 * κ.slot) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz t) (norm_nonneg _)
    _ = (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (2 * κ.slot) := by
      rw [Finset.sum_mul]
    _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) * (2 * κ.slot) := by
      rw [(fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)]
    _ ≤ (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) *
        (2 * κ.slot) := by
      exact mul_le_mul_of_nonneg_right hsum (mul_nonneg (by norm_num) κ.slot_pos.le)
    _ ≤ 1 / 4 := by nlinarith [hslotSum, κ.slot_pos]

/-- The presentation coefficient room sits inside the damping coefficient room.
Source: `08-mixed.tex:306–325,737–753`. -/
private theorem smallPrefix_coeff128_sub_64 (G : MixedTreeCoefficients S)
    {pt : MixedCoefficientPoint S} (hpt : pt ∈ smallCoefficientRoom G) :
    pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  let β := mixedContourBase (mixedRoomData S)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  simp only [smallCoefficientRoom, mixedSmallCoefficientRoom, mixedCoefficientBox,
    Set.mem_setOf_eq] at hpt ⊢
  rcases hpt with ⟨ha, hb, hi, hp⟩
  have hdiv : ∀ c : ℝ, 0 < c → c / (128 * β) < c / (64 * β) := by
    intro c hc
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hβ, hc]
  have ha' : ‖pt.1‖ < 2 * G.amplitude / (64 * β) :=
    lt_trans ha (hdiv _ (mul_pos (by norm_num) G.amplitude_positive))
  have hb' : ‖pt.2.1‖ < 2 * G.amplitude / (64 * β) :=
    lt_trans hb (hdiv _ (mul_pos (by norm_num) G.amplitude_positive))
  have hi' : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius / (64 * β) :=
    lt_trans hi (hdiv _ (mul_pos (by norm_num) G.input_positive))
  have hp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * G.parameterRadius / (64 * β) :=
    lt_trans hp (hdiv _ (mul_pos (by norm_num) G.parameter_positive))
  exact ⟨ha', hb', hi', hp'⟩

/-- With corrections at most `1/4`, the inverse ratio is at most `5/3` times the inverse slot over the unit.
Source: `08-mixed.tex:120–126,755–768`. -/
private theorem smallPrefix_inverseRatio_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) :
    ‖smallInverseRatio g (fastExtension D) (z, w)‖ ≤
      ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) /
        ‖g.ratioUnit (fastExtension D) w‖ := by
  have hθ0 := smallPrefix_theta_le g κ z hz 0
  have hθ1 := smallPrefix_theta_le g κ z hz 1
  have hnumEq : (∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * z t) =
      smallTheta g 0 z := by simp [fastPoleRatio, smallTheta]
  have hdenEq : (∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * z t) =
      smallTheta g 1 z := by simp [fastPoleRatio, smallTheta, otherMixedClock]
  have hlow : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + smallTheta g 0 z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-smallTheta g 0 z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hhigh : ‖(1 : ℂ) + smallTheta g 1 z‖ ≤ 5 / 4 := by
    have h := norm_add_le (1 : ℂ) (smallTheta g 1 z)
    rw [norm_one] at h
    linarith
  have hval : smallInverseRatio g (fastExtension D) (z, w) =
      z (fastPoleRatio g (fastExtension D)).inverseSlot * (1 + smallTheta g 1 z) /
        (g.ratioUnit (fastExtension D) w * (1 + smallTheta g 0 z)) := by
    simp only [smallInverseRatio, hnumEq, hdenEq]
    rw [show (fastPoleRatio g (fastExtension D)).unit =
      g.ratioUnit (fastExtension D) from rfl]
  rw [hval, norm_div, norm_mul, norm_mul]
  have hnumle : ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
      ‖(1 : ℂ) + smallTheta g 1 z‖ ≤
      ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 4) :=
    mul_le_mul_of_nonneg_left hhigh (norm_nonneg _)
  by_cases hzero : ‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖ = 0
  · have hdiv0 : ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
        ‖(1 : ℂ) + smallTheta g 1 z‖ /
        (‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖) = 0 := by
      rw [hzero, div_zero]
    rw [hdiv0]
    positivity
  · have hdenpos : 0 < ‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hzero)
    have hdenle : ‖g.ratioUnit (fastExtension D) w‖ * (3 / 4) ≤
        ‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖ :=
      mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    calc
      ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
          ‖(1 : ℂ) + smallTheta g 1 z‖ /
          (‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖) ≤
          ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 4) /
            (‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖) :=
        div_le_div_of_nonneg_right hnumle hdenpos.le
      _ ≤ ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 4) /
            (‖g.ratioUnit (fastExtension D) w‖ * (3 / 4)) := by
        have hunitpos : 0 < ‖g.ratioUnit (fastExtension D) w‖ := by
          apply lt_of_le_of_ne (norm_nonneg _)
          intro hz
          apply hzero
          rw [hz.symm, zero_mul]
        refine div_le_div_of_nonneg_left ?_ (mul_pos hunitpos (by norm_num)) hdenle
        · positivity
      _ = ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) /
            ‖g.ratioUnit (fastExtension D) w‖ := by
        field_simp

private def smallPrefix_coefficientCompactSet (G : MixedTreeCoefficients S) :
    Set (MixedCoefficientPoint S) :=
  Metric.closedBall (0 : ComplexSpace S.left.count)
      (3 / 4 * (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
    (Metric.closedBall (0 : ComplexSpace S.right.count)
        (3 / 4 * (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
      (Metric.closedBall (S.stateCenter : ℂ)
          (3 / 4 * (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
        Metric.closedBall (complexify S.parameterCenter)
          (3 / 4 * (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S))))))

private theorem smallPrefix_coefficient_shift_mem {G : MixedTreeCoefficients S}
    (pt v : MixedCoefficientPoint S) (ρ : ℝ)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)))
    (hv : ‖v‖ ≤ ρ)
    (hA : ρ ≤ (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S))) / 8)
    (hI : ρ ≤ (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S))) / 8)
    (hP : ρ ≤ (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S))) / 8) :
    pt + v ∈ smallPrefix_coefficientCompactSet G := by
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  have hpt' : pt ∈ mixedCoefficientBox S
      (2 * G.amplitude / (128 * β)) (2 * G.inputRadius / (128 * β))
      (2 * G.parameterRadius / (128 * β)) := by
    simpa [mixedSmallCoefficientRoom, β] using hpt
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hpt'
  rcases hpt' with ⟨hpa, hpb, hpi, hpp⟩
  have hAeq : 2 * G.amplitude / (128 * β) = rA / 2 := by
    dsimp [rA]
    field_simp [ne_of_gt hβ]
    ring
  have hIeq : 2 * G.inputRadius / (128 * β) = rI / 2 := by
    dsimp [rI]
    field_simp [ne_of_gt hβ]
    ring
  have hPeq : 2 * G.parameterRadius / (128 * β) = rP / 2 := by
    dsimp [rP]
    field_simp [ne_of_gt hβ]
    ring
  have hpa' : ‖pt.1‖ < rA / 2 := by rw [← hAeq]; exact hpa
  have hpb' : ‖pt.2.1‖ < rA / 2 := by rw [← hAeq]; exact hpb
  have hpi' : ‖pt.2.2.1 - S.stateCenter‖ < rI / 2 := by rw [← hIeq]; exact hpi
  have hpp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ < rP / 2 := by rw [← hPeq]; exact hpp
  have hA' : ρ ≤ rA / 8 := by simpa [rA, β] using hA
  have hI' : ρ ≤ rI / 8 := by simpa [rI, β] using hI
  have hP' : ρ ≤ rP / 8 := by simpa [rP, β] using hP
  have hvA : ‖v.1‖ ≤ ρ := (norm_fst_le v).trans hv
  have hvB : ‖v.2.1‖ ≤ ρ :=
    ((norm_fst_le v.2).trans (norm_snd_le v)).trans hv
  have hvI : ‖v.2.2.1‖ ≤ ρ :=
    ((norm_fst_le v.2.2).trans (norm_snd_le v.2)).trans ((norm_snd_le v).trans hv)
  have hvP : ‖v.2.2.2‖ ≤ ρ :=
    ((norm_snd_le v.2.2).trans (norm_snd_le v.2)).trans ((norm_snd_le v).trans hv)
  have hAout : ‖(pt + v).1‖ ≤ 3 / 4 * rA := by
    have hsum := norm_add_le pt.1 v.1
    have hsum' : ‖pt.1‖ + ‖v.1‖ ≤ rA / 2 + rA / 8 := by
      nlinarith [hpa'.le, hvA, hA']
    have hnorm : ‖(pt + v).1‖ ≤ ‖pt.1‖ + ‖v.1‖ := by simpa using hsum
    nlinarith
  have hBout : ‖(pt + v).2.1‖ ≤ 3 / 4 * rA := by
    have hsum := norm_add_le pt.2.1 v.2.1
    have hnorm : ‖(pt + v).2.1‖ ≤ ‖pt.2.1‖ + ‖v.2.1‖ := by simpa using hsum
    nlinarith [hpb'.le, hvB, hA']
  have hIout : ‖(pt + v).2.2.1 - S.stateCenter‖ ≤ 3 / 4 * rI := by
    have hsum := norm_add_le (pt.2.2.1 - S.stateCenter) v.2.2.1
    have heq : (pt + v).2.2.1 - S.stateCenter =
        (pt.2.2.1 - S.stateCenter) + v.2.2.1 := by
      change (pt.2.2.1 + v.2.2.1) - S.stateCenter = _
      ring
    rw [heq]
    nlinarith [hpi'.le, hvI, hI']
  have hPout : ‖(pt + v).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 4 * rP := by
    have hsum := norm_add_le (pt.2.2.2 - complexify S.parameterCenter) v.2.2.2
    have heq : (pt + v).2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2 := by
      change (pt.2.2.2 + v.2.2.2) - complexify S.parameterCenter = _
      ring
    rw [heq]
    nlinarith [hpp'.le, hvP, hP']
  change (pt + v).1 ∈ Metric.closedBall 0 (3 / 4 * rA) ∧
    (pt + v).2.1 ∈ Metric.closedBall 0 (3 / 4 * rA) ∧
      (pt + v).2.2.1 ∈ Metric.closedBall (S.stateCenter : ℂ) (3 / 4 * rI) ∧
        (pt + v).2.2.2 ∈ Metric.closedBall (complexify S.parameterCenter) (3 / 4 * rP)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hAout
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hBout
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hIout
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hPout

private theorem smallPrefix_coefficientCompactSet_sub_room (G : MixedTreeCoefficients S) :
    smallPrefix_coefficientCompactSet G ⊆
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  simp only [smallPrefix_coefficientCompactSet, Set.mem_prod] at hpt
  rcases hpt with ⟨ha, hb, hi, hp⟩
  have ha' : ‖pt.1‖ ≤ 3 / 4 * rA := by
    simpa [Metric.mem_closedBall, dist_zero_right, rA, β] using ha
  have hb' : ‖pt.2.1‖ ≤ 3 / 4 * rA := by
    simpa [Metric.mem_closedBall, dist_zero_right, rA, β] using hb
  have hi' : ‖pt.2.2.1 - S.stateCenter‖ ≤ 3 / 4 * rI := by
    simpa [Metric.mem_closedBall, dist_eq_norm, rI, β] using hi
  have hp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 4 * rP := by
    simpa [Metric.mem_closedBall, dist_eq_norm, rP, β] using hp
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [rA, rI, rP, β] at * <;> nlinarith

private theorem smallPrefix_jet_analytic
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ) (word : List (Fin a))
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word generalizing f with
  | nil => exact hf
  | cons j rest ih =>
      have hrest := ih f hf
      have hderiv := hrest.fderiv_of_isOpen hU
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))) ∘
            (fderiv ℂ (mixedOutputJet C f rest))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      simpa [mixedOutputJet, Function.comp_def] using happly

private theorem smallPrefix_norm_fderiv_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hb : ∀ x ∈ Metric.ball (0 : V) R, ‖f x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : V) (R / 3), ‖fderiv ℂ f x‖ ≤ 3 * M / R := by
  have hM : 0 ≤ M := by
    have h0 : (0 : V) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    exact (norm_nonneg (f 0)).trans (hb 0 h0)
  have hball : Metric.closedBall (0 : V) (2 * (R / 3)) ⊆ Metric.ball 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [hR]
  intro x hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let r : ℝ := (R / 3) / ‖v‖
  have hr : 0 < r := div_pos (by positivity) (norm_pos_iff.mpr hv)
  have hcurve (t : ℂ) (ht : t ∈ closure (Metric.ball (0 : ℂ) r)) :
      x + t • v ∈ Metric.ball (0 : V) R := by
    have ht' : ‖t‖ ≤ r := by
      rw [closure_ball _ hr.ne', Metric.mem_closedBall, dist_zero_right] at ht
      exact ht
    have htv : ‖t • v‖ ≤ R / 3 := by
      rw [norm_smul]
      calc
        ‖t‖ * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
        _ = R / 3 := by dsimp [r]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x‖ < R / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    calc
      ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ R / 3 + R / 3 := add_le_add hx'.le htv
      _ = 2 * (R / 3) := by ring
  let g : ℂ → ℂ := fun t => f (x + t • v)
  have hinner : Differentiable ℂ (fun t : ℂ => x + t • v) := by fun_prop
  have hgdiffcl : DifferentiableOn ℂ g (closure (Metric.ball (0 : ℂ) r)) := by
    intro t ht
    exact ((hf _ (hcurve t ht)).differentiableAt.comp t hinner.differentiableAt).differentiableWithinAt
  have hgC : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) := hgdiffcl.diffContOnCl
  have hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖g t‖ ≤ M := by
    intro t ht
    have ht' : t ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball _ hr.ne']
      exact Metric.sphere_subset_closedBall ht
    exact hb _ (hcurve t ht')
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hgC hsphere
  have houter : DifferentiableAt ℂ f x := by
    apply (hf x ?_).differentiableAt
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < R / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    linarith [hR]
  have houter' : DifferentiableAt ℂ f (x + (0 : ℂ) • v) := by simpa using houter
  have hchain := fderiv_comp_deriv (l := f) (f := fun t : ℂ => x + t • v) (x := (0 : ℂ))
    houter' hinner.differentiableAt
  have hinnerderiv : deriv (fun t : ℂ => x + t • v) 0 = v := by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id]
    simp
  have hchain' : deriv (fun t : ℂ => f (x + t • v)) 0 = fderiv ℂ f x v := by
    simpa [Function.comp_def, hinnerderiv] using hchain
  have hderiv' : ‖fderiv ℂ f x v‖ ≤ M / r := by
    calc
      ‖fderiv ℂ f x v‖ = ‖deriv (fun t : ℂ => f (x + t • v)) 0‖ := by rw [← hchain']
      _ = ‖deriv g 0‖ := by simp [g]
      _ ≤ M / r := hderiv
  have hrw : M / r = (3 * M / R) * ‖v‖ := by
    dsimp [r]
    field_simp [ne_of_gt hR, ne_of_gt (norm_pos_iff.mpr hv)]
  calc
    ‖fderiv ℂ f x v‖ ≤ M / r := hderiv'
    _ = (3 * M / R) * ‖v‖ := hrw

private def smallPrefix_jetBoundConstant (C : MixedCertificate K S) :
    List (Fin a) → ℝ → ℝ → ℝ
  | [], _ρ, M => max M 0
  | j :: rest, ρ, M =>
      3 * smallPrefix_jetBoundConstant C rest ρ M /
        (ρ / (3 : ℝ) ^ rest.length) *
          ‖mixedDirection (C.layout (Pi.single j 1))‖

private theorem smallPrefix_jet_bound
    (word : List (Fin a)) (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    (hb : ∀ x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ, ‖f x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))
        (ρ / (3 : ℝ) ^ word.length),
      ‖mixedOutputJet C f word x‖ ≤ smallPrefix_jetBoundConstant C word ρ M := by
  induction word generalizing f ρ M with
  | nil =>
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ := by simpa using hx
      exact (hb x hx').trans (le_max_left M 0)
  | cons j rest ih =>
      have hM₁ := ih (f := f) (ρ := ρ) (M := M) (hρ := hρ) (hf := hf) (hb := hb)
      let M₁ := smallPrefix_jetBoundConstant C rest ρ M
      let r : ℝ := ρ / (3 : ℝ) ^ rest.length
      have hr : 0 < r := div_pos hρ (by positivity)
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) (Metric.ball 0 r) := by
        exact (smallPrefix_jet_analytic f rest (U := Metric.ball 0 ρ) Metric.isOpen_ball hf).mono (by
          intro x hx
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢
          have hden : (1 : ℝ) ≤ (3 : ℝ) ^ rest.length := one_le_pow₀ (by norm_num)
          have hr' : r ≤ ρ := by dsimp [r]; exact div_le_self hρ.le hden
          exact lt_of_lt_of_le hx hr')
      have hGbound : ∀ x ∈ Metric.ball
          (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) r,
          ‖mixedOutputJet C f rest x‖ ≤ M₁ := by
        intro x hx
        have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))
            (ρ / (3 : ℝ) ^ rest.length) := by
          simpa [r] using hx
        exact hM₁ x hx'
      have hderiv := smallPrefix_norm_fderiv_le hr hG hGbound
      let e := mixedDirection (C.layout (Pi.single j 1))
      let M₂ := 3 * M₁ / r * ‖e‖
      have hradius : ρ / (3 : ℝ) ^ (rest.length + 1) = r / 3 := by
        dsimp [r]
        rw [pow_succ]
        ring
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) (r / 3) := by
        simpa [hradius] using hx
      rw [mixedOutputJet]
      change ‖fderiv ℂ (mixedOutputJet C f rest) x e‖ ≤ M₂
      calc
        ‖fderiv ℂ (mixedOutputJet C f rest) x e‖ ≤
            ‖fderiv ℂ (mixedOutputJet C f rest) x‖ * ‖e‖ :=
              (fderiv ℂ (mixedOutputJet C f rest) x).le_opNorm e
        _ ≤ (3 * M₁ / r) * ‖e‖ :=
              mul_le_mul_of_nonneg_right (hderiv x hx') (norm_nonneg _)
        _ = M₂ := rfl

private theorem smallPrefix_jetBoundConstant_nonneg (word : List (Fin a)) (ρ M : ℝ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 ≤ smallPrefix_jetBoundConstant C word ρ M := by
  induction word with
  | nil =>
      dsimp [smallPrefix_jetBoundConstant]
      exact le_max_right _ _
  | cons j rest ih =>
      dsimp [smallPrefix_jetBoundConstant]
      have hr : 0 < ρ / (3 : ℝ) ^ rest.length := div_pos hρ (by positivity)
      have hdir : 0 ≤ ‖mixedDirection (C.layout (Pi.single j 1))‖ := norm_nonneg _
      have hrec : 0 ≤ smallPrefix_jetBoundConstant C rest ρ M := ih
      positivity

/-- A correction of size at most `1/4` cannot cancel the constant term.
Source: `08-mixed.tex:105–111`. -/
private theorem smallPrefix_correction_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) (c : Fin 2) :
    (1 : ℂ) + smallTheta g c z ≠ 0 := by
  intro h0
  have hθ := smallPrefix_theta_le g κ z hz c
  have h1 : smallTheta g c z = -1 := by linear_combination h0
  rw [h1, norm_neg, norm_one] at hθ
  norm_num at hθ

/-- The ratio unit on the doubled chart ball is above `2048` cutoffs.
Source: `08-mixed.tex:120–126,1166–1183`. -/
private theorem smallPrefix_unit_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) :
    2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) w‖ := by
  have hstrong := smallPrefix_unit_floor g κ w hw
  have h4096 : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) w‖ :=
    le_trans κ.cutoff_small hstrong
  have hlt : 2048 * κ.cutoff < 4096 * κ.cutoff := by nlinarith [κ.cutoff_pos]
  exact lt_of_lt_of_le hlt h4096

private theorem smallPrefix_exp_shift_norm_le (s r : ℝ) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ Real.exp (|s| * r) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (-(s : ℂ) * z).re ≤ ‖-(s : ℂ) * z‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = |s| * ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |s| * r := mul_le_mul_of_nonneg_left hz (abs_nonneg s)

private theorem smallPrefix_exp_add_le (a b ρ : ℝ) (u v : ℂ)
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖Complex.exp ((a : ℂ) * u + (b : ℂ) * v)‖ ≤ Real.exp ((|a| + |b|) * ρ) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : ((a : ℂ) * u + (b : ℂ) * v).re ≤ ‖(a : ℂ) * u + (b : ℂ) * v‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hsplit : ‖(a : ℂ) * u + (b : ℂ) * v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
    calc ‖(a : ℂ) * u + (b : ℂ) * v‖ ≤ ‖(a : ℂ) * u‖ + ‖(b : ℂ) * v‖ := norm_add_le _ _
      _ = |a| * ‖u‖ + |b| * ‖v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
  have ha : |a| * ‖u‖ ≤ |a| * ρ := mul_le_mul_of_nonneg_left hu (abs_nonneg a)
  have hb : |b| * ‖v‖ ≤ |b| * ρ := mul_le_mul_of_nonneg_left hv (abs_nonneg b)
  calc ((a : ℂ) * u + (b : ℂ) * v).re ≤ |a| * ‖u‖ + |b| * ‖v‖ := hre.trans hsplit
    _ ≤ |a| * ρ + |b| * ρ := add_le_add ha hb
    _ = (|a| + |b|) * ρ := by ring

set_option maxHeartbeats 10000000 in
/-- Shifting the two clocks by at most `ρ` keeps a `7/4` slot tuple strictly inside the doubled polydisc.
Source: `08-mixed.tex:105–127,1130–1135`. -/
private theorem smallPrefix_slotShift_norm_lt_two {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (ν ρ B : ℝ)
    (hρ : 0 ≤ ρ)
    (hBpair : |fastChargeWeight ν| +
      |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)| ≤ B)
    (hBω : |(smallOmega S : ℝ)| ≤ B)
    (hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (v : ℂ × ℂ) (hv : ∀ c, ‖fastClockShift v c‖ ≤ ρ) :
    ∀ t, ‖smallSlotShift g ν v z t‖ < 2 * κ.slot := by
  intro t
  have hA : 0 < 7 / 4 * κ.slot := mul_pos (by norm_num) κ.slot_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBω
  have hcharge : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖ ≤
      Real.exp (B * ρ) := by
    have hpair : |-(fastChargeWeight ν)| +
        |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)| ≤ B := by
      simpa [abs_neg] using hBpair
    calc ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖
        ≤ Real.exp ((|-(fastChargeWeight ν)| +
            |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)|) * ρ) := by
          simpa using smallPrefix_exp_add_le (-(fastChargeWeight ν))
            ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) ρ
            (fastClockShift v 0) (fastClockShift v 1) (hv 0) (hv 1)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpair hρ)
  have hshift : ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ ≤
      Real.exp (B * ρ) := by
    calc ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
        ≤ Real.exp (|(smallOmega S : ℝ)| * ρ) :=
          smallPrefix_exp_shift_norm_le _ _ _ (hv 1)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBω hρ)
  have hshiftTerm : ‖fastSlotAt g z .shift trivial‖ ≤ 7 / 4 * κ.slot := by
    simpa [fastSlotAt] using hz _
  have hlead (c : Fin 2) : ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ ≤ 7 / 4 * κ.slot := by
    simpa [fastSlotAt] using hz _
  have hordinary : ‖(z t + fastClockShift v 1 * fastSlotAt g z .shift trivial) *
      Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ < 2 * κ.slot := by
    rw [norm_mul]
    have hsum : ‖z t + fastClockShift v 1 * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * (7 / 4 * κ.slot) := by
      calc ‖z t + fastClockShift v 1 * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v 1 * fastSlotAt g z .shift trivial‖ := norm_add_le _ _
        _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
          gcongr
          · exact hz t
          · rw [norm_mul]
            exact mul_le_mul (hv 1) hshiftTerm (norm_nonneg _) hρ
        _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
    calc ‖z t + fastClockShift v 1 * fastSlotAt g z .shift trivial‖ *
          ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
        ≤ ((1 + ρ) * (7 / 4 * κ.slot)) * Real.exp (B * ρ) :=
          mul_le_mul hsum hshift (norm_nonneg _) (by positivity)
      _ = ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) := by ring
      _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := mul_lt_mul_of_pos_right hfactor hA
      _ = 2 * κ.slot := by ring
  have htheta (c : Fin 2) :
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖ < 2 * κ.slot := by
    calc ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖
        ≤ (1 + ρ) * (7 / 4 * κ.slot) := by
          calc _ ≤ ‖z t‖ + ‖fastClockShift v c *
                fastSlotAt g z (.leadInverse c) (by trivial)‖ := norm_add_le _ _
            _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
              gcongr
              · exact hz t
              · rw [norm_mul]
                exact mul_le_mul (hv c) (hlead c) (norm_nonneg _) hρ
            _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
      _ ≤ (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by
          have hExp : 1 ≤ Real.exp (B * ρ) := Real.one_le_exp_iff.mpr (mul_nonneg hB0 hρ)
          have hfactor' : 1 + ρ ≤ (1 + ρ) * Real.exp (B * ρ) := by
            calc 1 + ρ = (1 + ρ) * 1 := by ring
              _ ≤ (1 + ρ) * Real.exp (B * ρ) :=
                  mul_le_mul_of_nonneg_left hExp (by positivity)
          calc (1 + ρ) * (7 / 4 * κ.slot) ≤
                ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) :=
                  mul_le_mul_of_nonneg_right hfactor' (by positivity)
            _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) :=
                mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  have hsimple : ‖z t‖ * Real.exp (B * ρ) < 2 * κ.slot := by
    calc ‖z t‖ * Real.exp (B * ρ)
        ≤ (7 / 4 * κ.slot) * Real.exp (B * ρ) :=
          mul_le_mul_of_nonneg_right (hz t) (by positivity)
      _ ≤ (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by
          have h1 : (1 : ℝ) ≤ 1 + ρ := by linarith
          calc (7 / 4 * κ.slot) * Real.exp (B * ρ)
              = 1 * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) := by ring
            _ ≤ (1 + ρ) * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) :=
                mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [smallSlotShift, hs, otherMixedClock]
      calc ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
              ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖ :=
            norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hcharge (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shift =>
      simp only [smallSlotShift, fastSlotShift, hs, otherMixedClock]
      calc ‖z t * Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftNode l =>
      simp only [smallSlotShift, fastSlotShift, hs, otherMixedClock]
      calc ‖z t * Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftOrdinary =>
      simp only [smallSlotShift, fastSlotShift, hs, otherMixedClock]
      exact hordinary
  | inverse =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos])
  | thetaNode c l =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos])
  | thetaOrdinary c =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact htheta c
  | leadInverse c =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos])

private theorem smallPrefix_inverseSlot_fixed {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g (fastExtension D)).inverseSlot =
      z (fastPoleRatio g (fastExtension D)).inverseSlot := by
  let inv : FastSlotIndex g := ⟨.inverse, by trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := rfl
  rw [hinv]
  simp [smallSlotShift, fastSlotShift, Equiv.symm_apply_apply]


open Classical

private def smallInverseRatioUnit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) /
    (g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))

private theorem smallInverseRatio_eq_slot_mul_unit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E z =
      z.1 (fastPoleRatio g E).inverseSlot * smallInverseRatioUnit g E z := by
  dsimp [smallInverseRatio, smallInverseRatioUnit, fastPoleRatio]
  rw [mul_div_assoc]

private def smallBaseTailAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ) (N J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ smallChargeSet S then
    smallChargeFactor g ν z.1 *
      ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1 *
          (smallInverseRatioUnit g E z ^ (N + 1) *
            ∑ q ∈ Finset.range (J - N),
              mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                (fastSlotAt g z.1 .shift trivial, pt) * (smallInverseRatio g E z) ^ q)
  else 0

private theorem smallFinal_smallCoefficientRoom_sub {G : MixedTreeCoefficients S} :
    smallCoefficientRoom G ⊆ mixedSmallCoefficientRoom G
      (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  have hβ : 1 ≤ β := one_le_mixedContourBase (mixedRoomData S)
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (128 * β))
    (2 * G.inputRadius / (128 * β)) (2 * G.parameterRadius / (128 * β)) at hpt
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (64 * β))
    (2 * G.inputRadius / (64 * β)) (2 * G.parameterRadius / (64 * β))
  rcases hpt with ⟨ha, hi, hs, hp⟩
  have hden₁ : 0 < 128 * β := by positivity
  have hden₂ : 0 < 64 * β := by positivity
  have hrA : 2 * G.amplitude / (128 * β) ≤ 2 * G.amplitude / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.amplitude_positive, hβ]
  have hrI : 2 * G.inputRadius / (128 * β) ≤ 2 * G.inputRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.input_positive, hβ]
  have hrP : 2 * G.parameterRadius / (128 * β) ≤
      2 * G.parameterRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.parameter_positive, hβ]
  exact ⟨ha.trans_le hrA, hi.trans_le hrA, hs.trans_le hrI, hp.trans_le hrP⟩

private theorem smallFinal_fastSlotAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) (s : FastSlot m) (hs : s.Valid g)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    AnalyticAt ℂ (fun w => fastSlotAt g w s hs) z := by
  unfold fastSlotAt
  exact (analyticAt_pi_iff.mp analyticAt_id) ((fastSlotEquiv g) ⟨s, hs⟩)

private theorem smallFinal_smallTheta_zero_eq_numerator {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (w : ComplexSpace n)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallTheta g 0 z = ∑ t, (fastPoleRatio g E).numerator t w * z t := by
  simp [smallTheta, fastPoleRatio]

private theorem smallFinal_smallTheta_one_eq_denominator {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (w : ComplexSpace n)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallTheta g 1 z = ∑ t, (fastPoleRatio g E).denominator t w * z t := by
  simp [smallTheta, fastPoleRatio, otherMixedClock]

private theorem smallFinal_smallTheta_nonzero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ε : ℝ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hprod : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t ≠ 0)
    (hfloor : 2048 * ε < ‖g.ratioUnit E z.2‖) (hε : 0 < ε) :
    g.ratioUnit E z.2 ≠ 0 ∧
      (1 + smallTheta g 0 z.1 ≠ 0) ∧ (1 + smallTheta g 1 z.1 ≠ 0) := by
  have hunit : g.ratioUnit E z.2 ≠ 0 := by
    intro hzero
    simp [hzero] at hfloor
    have hpos : 0 < 2048 * ε := by positivity
    linarith
  have hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0 :=
    (mul_ne_zero_iff.mp hprod).2
  have hθ0 : 1 + smallTheta g 0 z.1 ≠ 0 := by
    rw [smallFinal_smallTheta_zero_eq_numerator g E z.2 z.1]
    exact hnum
  have hθ1 : 1 + smallTheta g 1 z.1 ≠ 0 := by
    rw [smallFinal_smallTheta_one_eq_denominator g E z.2 z.1]
    exact hden
  exact ⟨hunit, hθ0, hθ1⟩

private theorem smallFinal_smallInverseRatioUnit_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hE : z.2 ∈ E.domain) (hunit : g.ratioUnit E z.2 ≠ 0)
    (hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0) :
    AnalyticAt ℂ (fun w => smallInverseRatioUnit g E w) z := by
  have hslotVec : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
    analyticAt_fst
  have hord : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2) z :=
    analyticAt_snd
  have hslot (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1 t) z :=
    (analyticAt_pi_iff.mp hslotVec) t
  have hnumCoeff (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          (fastPoleRatio g E).numerator t w.2) z := by
    have hc : AnalyticAt ℂ (fun _ : ComplexSpace n =>
        fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) z.2 := analyticAt_const
    have hc' : AnalyticAt ℂ
        (fun w : ComplexSpace n => (fastPoleRatio g E).numerator t w) z.2 := by
      simpa [fastPoleRatio] using hc
    exact hc'.comp hord
  have hdenCoeff (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          (fastPoleRatio g E).denominator t w.2) z := by
    have hc : AnalyticAt ℂ (fun _ : ComplexSpace n =>
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) z.2 := analyticAt_const
    have hc' : AnalyticAt ℂ
        (fun w : ComplexSpace n => (fastPoleRatio g E).denominator t w) z.2 := by
      simpa [fastPoleRatio, otherMixedClock] using hc
    exact hc'.comp hord
  have hnumAt : AnalyticAt ℂ (fun w =>
      1 + ∑ t, (fastPoleRatio g E).numerator t w.2 * w.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro t ht
    exact (hnumCoeff t).mul (hslot t)
  have hdenAt : AnalyticAt ℂ (fun w =>
      1 + ∑ t, (fastPoleRatio g E).denominator t w.2 * w.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro t ht
    exact (hdenCoeff t).mul (hslot t)
  have hbg0 : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w (g.leadingNode 0)) z.2 :=
    E.background_analytic (g.leadingNode 0) z.2 hE
  have hbg1 : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w (g.leadingNode 1)) z.2 :=
    E.background_analytic (g.leadingNode 1) z.2 hE
  have hbgk : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w g.ratioNode) z.2 :=
    E.background_analytic g.ratioNode z.2 hE
  have hunitAt : AnalyticAt ℂ (fun w : ComplexSpace n => g.ratioUnit E w) z.2 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    exact analyticAt_const.mul (analyticAt_cexp.comp (hbg0.sub hbg1 |>.sub hbgk))
  have hratioAt : AnalyticAt ℂ (fun w => g.ratioUnit E w.2) z := hunitAt.comp hord
  have hdenomAt : AnalyticAt ℂ (fun w =>
      g.ratioUnit E w.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t w.2 * w.1 t)) z :=
    hratioAt.mul hnumAt
  have hdenomNe : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0 :=
    mul_ne_zero hunit hnum
  unfold smallInverseRatioUnit
  fun_prop (disch := assumption)

private theorem smallFinal_smallInverseRatio_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hE : z.2 ∈ E.domain) (hunit : g.ratioUnit E z.2 ≠ 0)
    (hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0) :
    AnalyticAt ℂ (fun w => smallInverseRatio g E w) z := by
  have hslotVec : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
    analyticAt_fst
  have hslot : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        w.1 (fastPoleRatio g E).inverseSlot) z :=
    (analyticAt_pi_iff.mp hslotVec) (fastPoleRatio g E).inverseSlot
  have heq : (fun w => smallInverseRatio g E w) = fun w =>
      w.1 (fastPoleRatio g E).inverseSlot * smallInverseRatioUnit g E w := by
    funext w
    exact smallInverseRatio_eq_slot_mul_unit g E w
  rw [heq]
  exact hslot.mul (smallFinal_smallInverseRatioUnit_analyticAt g E z hE hunit hnum)

set_option maxHeartbeats 1000000 in
private theorem smallFinal_smallBaseTailAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (N J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hz : z.2 ∈ E.domain)
    (hD : ‖fastSlotAt g z.1 .shift trivial‖ < 1 / 2)
    (hprod : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t ≠ 0)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit E z.2‖)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
        smallBaseTailAt g E ν N J w.1 w.2) (z, pt) := by
  classical
  by_cases hcharge : ν ∈ smallChargeSet S
  · have ⟨hunit, hθ0, hθ1⟩ :=
      smallFinal_smallTheta_nonzero g E κ.cutoff (z.1, z.2) hprod hden hfloor κ.cutoff_pos
    have hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0 :=
      (mul_ne_zero_iff.mp hprod).2
    have hWfst : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
      analyticAt_fst
    have hpairfst : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S => w.1)
        (z, pt) := analyticAt_fst
    have hslotMap : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1.1) (z, pt) := AnalyticAt.comp hWfst hpairfst
    have hchargeSlots : AnalyticAt ℂ
        (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallChargeFactor g ν w) z.1 := by
      by_cases hν0 : ν = 0
      · simpa [smallChargeFactor, hν0] using
          (analyticAt_const : AnalyticAt ℂ
            (fun _ : Fin (Fintype.card (FastSlotIndex g)) → ℂ => (1 : ℂ)) z.1)
      · simp only [smallChargeFactor, if_neg hν0]
        unfold fastSlotAt
        exact (analyticAt_pi_iff.mp analyticAt_id)
          ((fastSlotEquiv g) ⟨.charge, by simp [FastSlot.Valid]⟩)
    have htheta0 : AnalyticAt ℂ (fun w => smallTheta g 0 w) z.1 := by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
    have htheta1 : AnalyticAt ℂ (fun w => smallTheta g 1 w) z.1 := by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
    have hlead1 : (g.leadingCoeff 1 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (g.leading_pos 1))
    have hclockDen : (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z.1) ≠ 0 :=
      mul_ne_zero hlead1 hθ1
    have hleadInv0 : AnalyticAt ℂ
        (fun w => fastSlotAt g w (.leadInverse 0) (by simp [FastSlot.Valid])) z.1 := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 0, by simp [FastSlot.Valid]⟩)
    have hleadInv1 : AnalyticAt ℂ
        (fun w => fastSlotAt g w (.leadInverse 1) (by simp [FastSlot.Valid])) z.1 := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 1, by simp [FastSlot.Valid]⟩)
    have hprefSlots (l : ℕ) : AnalyticAt ℂ
        (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          smallClockPrefactor g ν l w) z.1 := by
      unfold smallClockPrefactor
      simp only [otherMixedClock]
      fun_prop (disch := assumption)
    have hsmallChargeW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallChargeFactor g ν w.1) z := by
      simpa only [Function.comp_def] using hchargeSlots.comp hWfst
    have hsmallCharge : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallChargeFactor g ν w.1.1) (z, pt) := by
      simpa only [Function.comp_def] using hsmallChargeW.comp hpairfst
    have hprefW (l : ℕ) : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallClockPrefactor g ν l w.1) z := by
      simpa only [Function.comp_def] using (hprefSlots l).comp hWfst
    have hpref (l : ℕ) : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallClockPrefactor g ν l w.1.1) (z, pt) := by
      simpa only [Function.comp_def] using (hprefW l).comp hpairfst
    have hratioUnitW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatioUnit g E w) z :=
      smallFinal_smallInverseRatioUnit_analyticAt g E z hz hunit hnum
    have hratioUnit : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallInverseRatioUnit g E w.1) (z, pt) := by
      simpa only [Function.comp_def] using hratioUnitW.comp hpairfst
    have hinverseW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatio g E w) z :=
      smallFinal_smallInverseRatio_analyticAt g E z hz hunit hnum
    have hinverse : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallInverseRatio g E w.1) (z, pt) := by
      simpa only [Function.comp_def] using hinverseW.comp hpairfst
    have hshiftW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastSlotAt g w.1 .shift trivial) z :=
      (smallFinal_fastSlotAt_analyticAt g .shift trivial z.1).comp hWfst
    have hshiftSlot : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          fastSlotAt g w.1.1 .shift trivial) (z, pt) := by
      simpa only [Function.comp_def] using hshiftW.comp hpairfst
    have hseries (l : ℕ) (q : ℕ) : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
            (fastSlotAt g w.1.1 .shift trivial, w.2)) (z, pt) := by
      have hshiftSmall : ‖fastSlotAt g z.1 .shift trivial‖ < (1 / 2 : ℝ) := hD
      have hpt' : pt ∈ mixedSmallCoefficientRoom G
          (64 * mixedContourBase (mixedRoomData S)) := hpt
      have hroom : (fastSlotAt g z.1 .shift trivial, pt) ∈
          mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) :=
        ⟨hshiftSmall, hpt'⟩
      have hanalytic : AnalyticAt ℂ (mixedSmallDampingSeries S ν l
          (mixedSmallInverseIndex S ν (N + 1 + q)))
          (fastSlotAt g z.1 .shift trivial, pt) := I.charges.analytic ν hν l
        (mixedSmallInverseIndex S ν (N + 1 + q))
        (fastSlotAt g z.1 .shift trivial, pt) hroom
      exact AnalyticAt.comp₂ hanalytic hshiftSlot analyticAt_snd
    have htailL : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l w.1.1 *
              (smallInverseRatioUnit g E w.1 ^ (N + 1) *
                ∑ q ∈ Finset.range (J - N),
                  mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                    (fastSlotAt g w.1.1 .shift trivial, w.2) * (smallInverseRatio g E w.1) ^ q))
        (z, pt) := by
      apply Finset.analyticAt_fun_sum
      intro l hl
      have htailQ : AnalyticAt ℂ
          (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
            ∑ q ∈ Finset.range (J - N),
              mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                (fastSlotAt g w.1.1 .shift trivial, w.2) * (smallInverseRatio g E w.1) ^ q)
          (z, pt) := by
        apply Finset.analyticAt_fun_sum
        intro q hq
        exact (hseries l q).mul (hinverse.pow q)
      exact (hpref l).mul ((hratioUnit.pow (N + 1)).mul htailQ)
    have hfull := hsmallCharge.mul htailL
    have hfull' : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallChargeFactor g ν w.1.1 *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
              smallClockPrefactor g ν l w.1.1 *
                (smallInverseRatioUnit g E w.1 ^ (N + 1) *
                  ∑ q ∈ Finset.range (J - N),
                    mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                      (fastSlotAt g w.1.1 .shift trivial, w.2) *
                      (smallInverseRatio g E w.1) ^ q)) (z, pt) := by
      apply hfull.congr
      filter_upwards [] with w
      rfl
    simpa [smallBaseTailAt, hcharge] using hfull'
  · simpa [smallBaseTailAt, hcharge] using
      (analyticAt_const : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          (0 : ℂ)) (z, pt))


/-- The tail at the retirement transition is the tail at the base value written with the inverse unit. -/
private theorem smallTrueTailAt_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (E : FlagChartExtension D) (ν : ℝ) (N J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S) :
    smallTrueTailAt g E ν N J z pt = smallBaseTailAt g E ν N J z pt := rfl

set_option maxHeartbeats 10000000 in
/-- The retirement tail jet is bounded independently of the bin on the `7/4` slot polydisc when the inverse slot is
at most a bin value. Source: `08-mixed.tex:1130–1135,1166–1183`. -/
private theorem smallRetirementTail_jet_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ) :
    ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      (fastGevreyDegree κ.gevrey p : ℝ) *
          ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ * geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio →
      ‖smallRetirementTail g (fastChartData A) word κ.gevrey ν p N y‖ ≤ Mt := by
  classical
  let Y := fastChartData A
  obtain ⟨Kp, hKp, hpref⟩ := smallBin_clockPrefactor_sum_le g ν
  obtain ⟨Ct, hCt, htailP⟩ := smallBin_tailPolynomial_norm_le I ν hν N
  let Umax : ℝ := (5 / 3) / (2048 * κ.cutoff)
  have hUmax : 0 ≤ Umax := by have := κ.cutoff_pos; positivity
  let Mbase : ℝ := Kp * (Umax ^ (N + 1) * Ct)
  have hMbase : 0 ≤ Mbase := by positivity
  let Bcoef : ℝ := |fastChargeWeight ν| +
    |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)| + |(smallOmega S : ℝ)|
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (Bcoef + 1))
  let ρ : ℝ := min ρs (min (rA / 8) (min (rI / 8) (rP / 8)))
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hBcoef : 0 ≤ Bcoef := by positivity
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := lt_min hρs (lt_min (div_pos hrA (by norm_num))
      (lt_min (div_pos hrI (by norm_num)) (div_pos hrP (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρlog : ρ ≤ Real.log (9 / 8) / (Bcoef + 1) := hρs'.trans (min_le_right _ _)
  have hρA : ρ ≤ rA / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρI : ρ ≤ rI / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρP : ρ ≤ rP / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hBρ : Bcoef * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (Bcoef + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    nlinarith
  have hExp : Real.exp (Bcoef * ρ) ≤ 9 / 8 := by
    calc Real.exp (Bcoef * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (Bcoef * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (Bcoef * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by gcongr
      _ < 8 / 7 := by norm_num
  refine ⟨smallPrefix_jetBoundConstant C word ρ Mbase, smallPrefix_jetBoundConstant_nonneg word ρ Mbase hρ hMbase, ?_⟩
  intro p y hOrd hpt hSlots hFloor hGeom
  let Q := fastPoleRatio g (fastExtension D)
  let pt := fastCoefficientPoint Y y.2
  let J := fastGevreyDegree κ.gevrey p
  let f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ := fun v =>
    smallTrueTailAt g (fastExtension D) ν N J (smallSlotShift g ν v.1 y.1, y.2) (pt + v.2)
  have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hFloor
    nlinarith [κ.cutoff_pos]
  have hu : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ := lt_trans (mul_pos (by norm_num) κ.cutoff_pos) hFloor
  have hShift : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      ‖fastSlotAt g (smallSlotShift g ν v.1 y.1) .shift trivial‖ < 1 / 2 ∧
      pt + v.2 ∈ mixedSmallCoefficientRoom G (64 * β) ∧
      g.ratioUnit (fastExtension D) y.2 *
        (1 + ∑ t, Q.numerator t y.2 * smallSlotShift g ν v.1 y.1 t) ≠ 0 ∧
      1 + ∑ t, Q.denominator t y.2 * smallSlotShift g ν v.1 y.1 t ≠ 0 ∧
      ‖f v‖ ≤ Mbase := by
    intro v hv
    have hvn : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hvle : ‖v‖ ≤ ρ := hvn.le
    have hvclock : ∀ c, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      fin_cases c
      · have h1 : ‖(v.1).1‖ ≤ ‖v.1‖ := norm_fst_le v.1
        have h2 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
        simpa [fastClockShift] using h1.trans (h2.trans hvle)
      · have h1 : ‖(v.1).2‖ ≤ ‖v.1‖ := norm_snd_le v.1
        have h2 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
        simpa [fastClockShift] using h1.trans (h2.trans hvle)
    set z' := smallSlotShift g ν v.1 y.1 with hz'
    have hslots' : ∀ t, ‖z' t‖ < 2 * κ.slot :=
      smallPrefix_slotShift_norm_lt_two g κ ν ρ Bcoef hρ.le
        (by dsimp [Bcoef]; nlinarith [abs_nonneg (fastChargeWeight ν),
          abs_nonneg ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)),
          abs_nonneg (smallOmega S : ℝ)])
        (by dsimp [Bcoef]; nlinarith [abs_nonneg (fastChargeWeight ν),
          abs_nonneg ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ))])
        hfactor y.1 hSlots v.1 hvclock
    have hslotsle : ∀ t, ‖z' t‖ ≤ 2 * κ.slot := fun t => (hslots' t).le
    have hD : ‖fastSlotAt g z' .shift trivial‖ < 1 / 2 := by
      have hz : ‖fastSlotAt g z' .shift trivial‖ < 2 * κ.slot := hslots' _
      linarith [κ.slot_le]
    have hvcoeff : ‖v.2‖ ≤ ρ := (norm_snd_le v).trans hvle
    have hpt' : pt + v.2 ∈ mixedSmallCoefficientRoom G (64 * β) :=
      smallPrefix_coefficientCompactSet_sub_room G
        (smallPrefix_coefficient_shift_mem pt v.2 ρ (by simpa [smallCoefficientRoom, pt] using hpt)
          hvcoeff (by simpa [rA, β] using hρA) (by simpa [rI, β] using hρI)
          (by simpa [rP, β] using hρP))
    have hθ0 := smallPrefix_correction_ne_zero g κ z' hslotsle 0
    have hθ1 := smallPrefix_correction_ne_zero g κ z' hslotsle 1
    have hnum : (∑ t, Q.numerator t y.2 * z' t) = smallTheta g 0 z' := by
      simp [Q, fastPoleRatio, smallTheta]
    have hden : (∑ t, Q.denominator t y.2 * z' t) = smallTheta g 1 z' := by
      simp [Q, fastPoleRatio, smallTheta, otherMixedClock]
    have hnumne : g.ratioUnit (fastExtension D) y.2 * (1 + ∑ t, Q.numerator t y.2 * z' t) ≠ 0 := by
      rw [hnum]; exact mul_ne_zero hunit_ne hθ0
    have hdenne : 1 + ∑ t, Q.denominator t y.2 * z' t ≠ 0 := by rw [hden]; exact hθ1
    refine ⟨hD, hpt', hnumne, hdenne, ?_⟩
    have hinvFixed : z' Q.inverseSlot = y.1 Q.inverseSlot := smallPrefix_inverseSlot_fixed g ν v.1 y.1
    have hratio : ‖smallInverseRatio g (fastExtension D) (z', y.2)‖ ≤
        ‖y.1 Q.inverseSlot‖ * (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖ := by
      have hle := smallPrefix_inverseRatio_le g κ z' y.2 hslotsle
      rw [← hinvFixed]
      exact hle
    have hJ : (J : ℝ) * ‖smallInverseRatio g (fastExtension D) (z', y.2)‖ ≤
        geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
      have hdeg0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
      calc (J : ℝ) * ‖smallInverseRatio g (fastExtension D) (z', y.2)‖
          ≤ (J : ℝ) * (‖y.1 Q.inverseSlot‖ * (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖) :=
            mul_le_mul_of_nonneg_left hratio hdeg0
        _ = ((J : ℝ) * ‖y.1 Q.inverseSlot‖ * (5 / 3)) / ‖g.ratioUnit (fastExtension D) y.2‖ := by ring
        _ ≤ (‖g.ratioUnit (fastExtension D) y.2‖ *
              geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) /
              ‖g.ratioUnit (fastExtension D) y.2‖ := by gcongr
        _ = geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by field_simp
    have hyD : (fastSlotAt g z' .shift trivial, pt + v.2) ∈ mixedSmallDampingRoom G (64 * β) := ⟨hD, hpt'⟩
    have hT : ∀ l, ‖∑ q ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
          (fastSlotAt g z' .shift trivial, pt + v.2) *
          smallInverseRatio g (fastExtension D) (z', y.2) ^ q‖ ≤ Ct :=
      fun l => htailP l J _ hyD _ hJ
    have hθ0le := smallPrefix_theta_le g κ z' hslotsle 0
    have hθ1le := smallPrefix_theta_le g κ z' hslotsle 1
    have hU : ‖smallInverseUnitAt g (fastExtension D) (z', y.2)‖ ≤ Umax := by
      unfold smallInverseUnitAt
      simp only []
      rw [hnum, hden, norm_div, norm_mul]
      have hlow : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + smallTheta g 0 z'‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-smallTheta g 0 z')
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith
      have hhigh : ‖(1 : ℂ) + smallTheta g 1 z'‖ ≤ 5 / 4 := by
        have h := norm_add_le (1 : ℂ) (smallTheta g 1 z')
        rw [norm_one] at h
        linarith
      rw [div_le_iff₀ (by positivity)]
      have hcut := κ.cutoff_pos
      calc ‖(1 : ℂ) + smallTheta g 1 z'‖ ≤ 5 / 4 := hhigh
        _ ≤ (5 / 3) / (2048 * κ.cutoff) * (‖g.ratioUnit (fastExtension D) y.2‖ * (3 / 4)) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            nlinarith
        _ ≤ Umax * (‖g.ratioUnit (fastExtension D) y.2‖ * ‖(1 : ℂ) + smallTheta g 0 z'‖) := by
            apply mul_le_mul_of_nonneg_left _ hUmax
            exact mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    have hslot1 : ∀ t, ‖z' t‖ ≤ 1 := fun t => (hslotsle t).trans (by linarith [κ.slot_le])
    have hKpz := hpref z' hslot1 (hθ0le.trans (by norm_num)) (hθ1le.trans (by norm_num))
    show ‖smallTrueTailAt g (fastExtension D) ν N J (z', y.2) (pt + v.2)‖ ≤ Mbase
    by_cases hcharge : ν ∈ smallChargeSet S
    · have hval : smallTrueTailAt g (fastExtension D) ν N J (z', y.2) (pt + v.2) =
          smallChargeFactor g ν z' * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l z' *
              (smallInverseUnitAt g (fastExtension D) (z', y.2) ^ (N + 1) *
                ∑ q ∈ Finset.range (J - N),
                  mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                    (fastSlotAt g z' .shift trivial, pt + v.2) *
                    smallInverseRatio g (fastExtension D) (z', y.2) ^ q) := by
        simp [smallTrueTailAt, hcharge]
      rw [hval, norm_mul]
      have hinner : ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν), smallClockPrefactor g ν l z' *
            (smallInverseUnitAt g (fastExtension D) (z', y.2) ^ (N + 1) *
              ∑ q ∈ Finset.range (J - N),
                mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                  (fastSlotAt g z' .shift trivial, pt + v.2) *
                  smallInverseRatio g (fastExtension D) (z', y.2) ^ q)‖ ≤
          (∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z'‖) *
            (Umax ^ (N + 1) * Ct) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hU _) (hT l) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      calc ‖smallChargeFactor g ν z'‖ * _ ≤ ‖smallChargeFactor g ν z'‖ *
            ((∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z'‖) *
              (Umax ^ (N + 1) * Ct)) := mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
        _ = (‖smallChargeFactor g ν z'‖ *
              ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z'‖) *
            (Umax ^ (N + 1) * Ct) := by ring
        _ ≤ Kp * (Umax ^ (N + 1) * Ct) := mul_le_mul_of_nonneg_right hKpz (by positivity)
    · have hval : smallTrueTailAt g (fastExtension D) ν N J (z', y.2) (pt + v.2) = 0 := by
        simp [smallTrueTailAt, hcharge]
      rw [hval, norm_zero]
      exact hMbase
  have hE : y.2 ∈ (fastExtension D).domain := by
    have h := hOrd
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
    exact h.1.1.1
  have hAnalytic : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    intro v hv
    obtain ⟨hD, hpt', hnumne, hdenne, -⟩ := hShift v hv
    let shift : ((ℂ × ℂ) × MixedCoefficientPoint S) →
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S :=
      fun v' => ((smallSlotShift g ν v'.1 y.1, y.2), pt + v'.2)
    have hbaseAt := smallFinal_smallBaseTailAt_analyticAt G I g (fastExtension D) κ ν hν N J
      (smallSlotShift g ν v.1 y.1, y.2) (pt + v.2) hE hD hnumne hdenne hFloor hpt'
    have hmap : AnalyticAt ℂ (fun v' : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v')) v :=
      analyticAt_const.prod analyticAt_id
    have hshiftAt : AnalyticAt ℂ shift v :=
      (smallValue_shiftPoint_analyticAt g Y ν (q := (y, v)) hOrd).comp hmap
    have hcomp := AnalyticAt.comp (f := shift)
      (g := fun q => smallBaseTailAt g (fastExtension D) ν N J q.1 q.2) hbaseAt hshiftAt
    simpa [f, shift, Function.comp_def, pt, smallTrueTailAt_eq] using hcomp
  have hBound : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ, ‖f v‖ ≤ Mbase :=
    fun v hv => (hShift v hv).2.2.2.2
  have hzero : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈ Metric.ball 0 (ρ / (3 : ℝ) ^ word.length) := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]
    exact div_pos hρ (pow_pos (by norm_num : (0 : ℝ) < 3) _)
  have hjet : ‖mixedOutputJet C f word 0‖ ≤ smallPrefix_jetBoundConstant C word ρ Mbase :=
    smallPrefix_jet_bound (C := C) word f ρ Mbase hρ hAnalytic hBound 0 hzero
  have hvalue : smallRetirementTail g Y word κ.gevrey ν p N y = mixedOutputJet C f word 0 := rfl
  rw [hvalue]
  exact hjet

/-- At a stage-true room point whose ordinary part lies in the `3/2` chart ball and whose inverse slot is at most
`2^(2-p)`, the Taylor coefficients of the tail jet that do not differentiate the inverse slot obey a Cauchy bound
`M₀ ρ^{-|β|}` independent of the bin. Source: `08-mixed.tex:1073–1137,1166–1183`.

Proof. As `fastRetirementTail_coeff_le` with `fastRetirementTail_jet_bound` and `fastChargeTailSeries_le`
(FastBinTransitionEstimate.lean:8906,8618,8350). Freeze the inverse slot at its value `c0` (`|c0| ≤ 2^(2-p)`) and take the
polydisc of radius `ρ := min 1 (3/4 κ.slot)` in the other slots (`smallTaylorCoeff` with `β i0 = 0` does not see the frozen
coordinate; copy `smallTaylorCoeff_freeze_coord`, FastBinTransitionEstimate.lean:4101), Cauchy (`smallTaylorCoeff_norm_le`
pattern) from a bound `M₀` of the tail jet on that frozen polydisc. That bound: jets by `norm_mixedOutputJet_le` on a fixed
`v`-ball (as `smallValue_true_uniform_bound`, SmallPrefixBall.lean:2414, whose shifted points stay in the `2 κ.slot`
polydisc and the `64 β` coefficient room); at the shifted points `‖smallInverseRatio‖ = |c0| ‖U‖` with
`‖U‖ ≤ (5/3) / ‖ratioUnit‖ ≤ (5/3) e^{3B} A₁/A₀` on the ball (`κ.ball_background`), and `J := ⌊κ.gevrey 2^p⌋`, so
`J |h| ≤ (20/3) κ.gevrey e^{3B} A₁/A₀ ≤ geometricGevreyCutoff / 9` (`κ.gevrey_small`). The tail polynomial
`∑_{q < J - N} a_{N+1+q} h^q`, `a_e := mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν e)`, is bounded as the full
polynomial is in `smallFullPolynomial_norm_le` (SmallPrefixBall.lean:1194): write `a_e` as the sum over the actual indices
`i` of the Taylor coefficients of `mixedSmallActualTerm S ν l i (·, y)` (`I.actual.coefficient_eq`), bound each by Cauchy on
its mass disk, and absorb the extra factor `r_i^{-(N+1)}` (polynomial in the mass) and the shifted factorials in the
geometric mass fibers, using `J |h| ≤ geometricGevreyCutoff / 9` (as `gevrey_shifted_factorial_sum_le`,
FastBinTransitionEstimate.lean:8136, does for the fast charge tail). `‖U‖^(N+1)`, the charge factor and the clock
prefactors are fixed constants (`smallBin_tailPolynomial_norm_le`, `smallRetirementTail_jet_bound`). -/
theorem smallRetirementTail_coeff_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ) :
    ∃ (M₀ ρ : ℝ), 0 ≤ M₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
        (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ),
        y ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p →
        y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
        ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤ (2 : ℝ) ^ (2 - p) →
        β (fastPoleRatio g (fastExtension D)).inverseSlot = 0 →
        ‖smallTaylorCoeff (smallRetirementTail g (fastChartData A) word κ.gevrey ν p N) y β‖ ≤
          M₀ * ρ⁻¹ ^ (∑ t, β t) := by
  classical
  obtain ⟨Mt, hMt, hjet⟩ := smallRetirementTail_jet_bound g G I κ word ν hν N
  refine ⟨Mt, κ.slot / 4, hMt, by have := κ.slot_pos; positivity, by linarith [κ.slot_le], ?_⟩
  intro p y β hy hball hinvBin hβ
  set Q := fastPoleRatio g (fastExtension D) with hQ
  have hρ : 0 < κ.slot / 4 := div_pos κ.slot_pos (by norm_num)
  have hy0 := hy
  obtain ⟨hOrd, hCoef, hSl, -, -, -, -⟩ := hy0
  have hball2 : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos]) hball
  have hgev : (fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 Q.inverseSlot‖ * (5 / 3) ≤
      ‖g.ratioUnit (fastExtension D) y.2‖ * geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
    have hunit := (smallBinS_ratioUnit_ball g κ y.2 hball2).1
    have hsmall := κ.gevrey_small
    have hgp := κ.gevrey_pos
    have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
    have hdeg : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p := Nat.floor_le (by positivity)
    have h22 : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p) = 4 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hprod : (fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 Q.inverseSlot‖ ≤ 4 * κ.gevrey := by
      calc (fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 Q.inverseSlot‖ ≤ κ.gevrey * (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p) :=
            mul_le_mul hdeg hinvBin (norm_nonneg _) (by positivity)
        _ = 4 * κ.gevrey := by rw [mul_assoc, h22]; ring
    have hR : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 := div_pos (g.leading_pos 0) (g.leading_pos 1)
    have hee : Real.exp (-3 * κ.backgroundBound) * Real.exp (3 * κ.backgroundBound) = 1 := by
      rw [← Real.exp_add]; simp
    set Cut := geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio with hCut
    have hCut0 : 0 ≤ Cut := by
      have : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 * Cut := by
        have : 0 < 64 * κ.gevrey * Real.exp (3 * κ.backgroundBound) := by positivity
        linarith
      exact (pos_of_mul_pos_right this hR.le).le
    have hg : 64 * κ.gevrey ≤ g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) * Cut := by
      have h1 : 64 * κ.gevrey * Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) ≤
          g.leadingCoeff 0 / g.leadingCoeff 1 * Cut * Real.exp (-3 * κ.backgroundBound) :=
        mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
      have h2 : 64 * κ.gevrey * Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) =
          64 * κ.gevrey := by
        rw [mul_assoc, mul_comm (Real.exp _) (Real.exp _), hee, mul_one]
      nlinarith
    have hu : g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) * Cut ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ * Cut := mul_le_mul_of_nonneg_right hunit hCut0
    nlinarith
  refine smallTaylorCoeff_norm_le_frozen
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p)
    ((smallRetirement_analytic g G I κ word ν p N).2) hρ Q.inverseSlot ?_ β hβ
  intro y' hy2 hyinv hyd
  have hsl' : ∀ t, ‖y'.1 t‖ ≤ 5 / 4 * κ.slot := fun t => by
    have := norm_sub_norm_le (y'.1 t) (y.1 t)
    linarith [hyd t, (hSl t).le]
  have hsl74 : ∀ t, ‖y'.1 t‖ ≤ 7 / 4 * κ.slot := fun t => (hsl' t).trans (by nlinarith [κ.slot_pos])
  have hsl2 : ∀ t, ‖y'.1 t‖ ≤ 2 * κ.slot := fun t => (hsl' t).trans (by nlinarith [κ.slot_pos])
  have hord : y'.2 ∈ (fastChartData A).ordinaryDomain := by rw [hy2]; exact hOrd
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y'.2‖ := by
    rw [hy2]
    have := (smallBinS_ratioUnit_ball g κ y.2 hball2).2.2
    have := κ.cutoff_pos
    linarith
  have hgev' : (fastGevreyDegree κ.gevrey p : ℝ) * ‖y'.1 Q.inverseSlot‖ * (5 / 3) ≤
      ‖g.ratioUnit (fastExtension D) y'.2‖ * geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
    rw [hyinv, hy2]
    exact hgev
  have hθ0 := smallPrefix_theta_le g κ y'.1 hsl2 0
  have hθ1 := smallPrefix_theta_le g κ y'.1 hsl2 1
  have hnum : (∑ t, Q.numerator t y'.2 * y'.1 t) = smallTheta g 0 y'.1 := by
    simp [Q, fastPoleRatio, smallTheta]
  have hden : (∑ t, Q.denominator t y'.2 * y'.1 t) = smallTheta g 1 y'.1 := by
    simp [Q, fastPoleRatio, smallTheta, otherMixedClock]
  have hunit_ne : g.ratioUnit (fastExtension D) y'.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    nlinarith [κ.cutoff_pos]
  have hne0 := smallPrefix_correction_ne_zero g κ y'.1 hsl2 0
  have hne1 := smallPrefix_correction_ne_zero g κ y'.1 hsl2 1
  refine ⟨⟨hord, smallPrefix_coeff128_sub_64 G (by rw [hy2]; exact hCoef), fun t => ?_, ?_, ?_,
      (fun h => by cases h), hfloor⟩, ?_⟩
  · have heq : 2 * (7 / 8 * κ.slot) = 7 / 4 * κ.slot := by ring
    rw [heq]
    exact lt_of_le_of_lt (hsl' t) (by nlinarith [κ.slot_pos])
  · rw [hnum]
    exact mul_ne_zero hunit_ne hne0
  · rw [hden]
    exact hne1
  · exact hjet p y' hord (by rw [hy2]; exact hCoef) hsl74 hfloor hgev'

end Hilbert16.MixedLayers
