import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.FastSlotForm
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseRatioBound
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The stage-true fast value as a series over the endpoint recipe
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The natural floor of a rational quotient is the same after casting the quotient to the reals. -/
private theorem fastRecipe_natFloor_ratCast_div (τ ω : ℚ) :
    ⌊(τ : ℝ) / (ω : ℝ)⌋₊ = ⌊τ / ω⌋₊ := by
  rw [← Rat.cast_div, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

/-- The slot form of an endpoint recipe monomial: `(if r = 0 then 1 else q) · D^(⌊τ/ω⌋ - ℓ) · (L D)^ℓ · h^i`. -/
private theorem fastRecipe_slotForm_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (t : MixedFastRecipeIndex)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    fastMonomialSlotForm g E (mixedFastRecipeMonomial t) y =
      (if t.1 = 0 then 1 else fastSlotAt g y.1 .charge trivial) *
        fastSlotAt g y.1 .shift trivial ^ (⌊t.2.1 / fastOmega S⌋₊ - t.2.2.1) *
        fastLDValue g y.1 ^ t.2.2.1 * ((fastPoleRatio g E).value y)⁻¹ ^ t.2.2.2 := by
  have hfl := fastRecipe_natFloor_ratCast_div (t.2.1) (fastOmega S)
  have hrate : (mixedFastRecipeMonomial t).rate 0 = ((t.2.1 : ℚ) : ℝ) := rfl
  have hex : mixedMonomialClockExcess (mixedFastRecipeMonomial t) = (t.2.2.1 : ℤ) := by
    unfold mixedMonomialClockExcess mixedFastRecipeMonomial
    simp only
    push_cast
    ring
  have hneg : (-(t.2.2.1 : ℤ)).toNat = 0 := Int.toNat_eq_zero.2 (by omega)
  have hinv : (mixedFastRecipeMonomial t).inversePower 1 - (mixedFastRecipeMonomial t).clockPower 1
      = t.2.2.2 := by
    simp [mixedFastRecipeMonomial]
  have hrate1 : (mixedFastRecipeMonomial t).rate 1 = (t.1 : ℝ) := rfl
  unfold fastMonomialSlotForm
  rw [hex, hneg, hinv, hrate1, hrate, hfl]
  simp

/-- The total charge of an endpoint pair. -/
private def fastSeriesTau (μ : MixedFastIndex S × MixedFastIndex S) : ℚ :=
  mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2

/-- The regrouping map from a triple (endpoint pair, balanced degree, inverse-slope degree) to the recipe index of
charge `r`. -/
private def fastSeriesIndex (r : ℕ) (w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ) :
    MixedFastRecipeIndex :=
  (r, fastSeriesTau w.1.1, w.1.2, w.2)

/-- The summand of the full-charge series at the triple `w = ((μ, ℓ), i)`, zero for inverse-slope degree `i ≥ Q`. -/
private def fastSeriesWeight {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (r Q : ℕ) (x : FastActionPoint g)
    (w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ) : ℂ :=
  if w.2 < Q then
    (if r = 0 then 1 else fastSlotAt g x.1.1 .charge trivial) *
      fastEndpointInfinityCoefficient S r w.1.2 w.2 w.1.1 (x.2.2.2.1, x.2.2.2.2) *
      fastMonomial (fastAmplitudes x.2) (fun t => w.1.1.1 t + w.1.1.2 t) *
      fastSlotAt g x.1.1 .shift trivial ^ (fastPairSteps S w.1.1 - w.1.2) *
      fastLDValue g x.1.1 ^ w.1.2 * ((fastPoleRatio g E).value x.1)⁻¹ ^ w.2
  else 0

/-- The fiber of a recipe index over the triples is the sum of its endpoint pairs of total charge `t.2.1`. -/
private theorem fastRecipe_fiber_term {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (r Q : ℕ) (t : MixedFastRecipeIndex) (hr : t.1 = r) (x : FastActionPoint g) :
    ∑' μ : MixedFastIndex S × MixedFastIndex S,
        (if fastSeriesTau μ = t.2.1 then fastSeriesWeight g E r Q x ((μ, t.2.2.1), t.2.2.2) else 0) =
      fastRecipeSeriesTerm g E r Q t x := by
  classical
  subst hr
  unfold fastRecipeSeriesTerm
  by_cases hi : t.2.2.2 < Q
  · rw [if_pos (show t.1 = t.1 ∧ t.2.2.2 < Q from ⟨rfl, hi⟩), fastRecipe_slotForm_eq, fastTerminalCoefficient,
      ← tsum_mul_right]
    congr 1
    funext μ
    by_cases hτ : fastSeriesTau μ = t.2.1
    · have hτ' : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = t.2.1 := hτ
      have hp : fastPairSteps S μ = ⌊t.2.1 / fastOmega S⌋₊ := by
        rw [fastPairSteps, hτ']
      simp only [hτ, hτ', if_true, fastSeriesWeight, if_pos hi, fastEndpointInfinityCoefficient, fastAmplitudes, hp]
      ring
    · have hτ' : ¬ (mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = t.2.1) := hτ
      simp [hτ, hτ']
  · simp [fastSeriesWeight, hi]

/-- On the box the ratio unit clears the floor `2048 κ.cutoff`, from the bound of the backgrounds on the box. -/
private theorem fastRecipe_ratioUnit_box {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) {w : ComplexSpace n} (hw : w ∈ κ.box) :
    2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) w‖ := by
  have ho : otherMixedClock 1 = 0 := by decide
  have hb1 := κ.box_background w hw (g.leadingNode 1)
  have hb2 := κ.box_background w hw (g.leadingNode (otherMixedClock 1))
  have hbk := κ.box_background w hw g.ratioNode
  set z : ℂ := (fastExtension D).background w (g.leadingNode 1) -
    (fastExtension D).background w (g.leadingNode (otherMixedClock 1)) -
    (fastExtension D).background w g.ratioNode with hz
  have hre : -3 * κ.backgroundBound ≤ z.re := by
    have h1 := Complex.abs_re_le_norm ((fastExtension D).background w (g.leadingNode 1))
    have h2 := Complex.abs_re_le_norm ((fastExtension D).background w (g.leadingNode (otherMixedClock 1)))
    have h3 := Complex.abs_re_le_norm ((fastExtension D).background w g.ratioNode)
    have e1 := abs_le.1 (h1.trans hb1)
    have e2 := abs_le.1 (h2.trans hb2)
    have e3 := abs_le.1 (h3.trans hbk)
    rw [hz, Complex.sub_re, Complex.sub_re]
    linarith [e1.1, e2.2, e3.2]
  have hcut := κ.cutoff_small
  have hexp : 0 < Real.exp (-3 * κ.backgroundBound) := Real.exp_pos _
  have hc : 0 ≤ g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) := by
    rw [ho]
    by_contra hneg
    push_neg at hneg
    have : g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) < 0 :=
      mul_neg_of_neg_of_pos hneg hexp
    linarith [κ.cutoff_pos]
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) * Real.exp z.re := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hmono : Real.exp (-3 * κ.backgroundBound) ≤ Real.exp z.re := Real.exp_le_exp.2 hre
  have hfin : g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) * Real.exp (-3 * κ.backgroundBound) ≤
      g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) * Real.exp z.re :=
    mul_le_mul_of_nonneg_left hmono hc
  have hcs : 4096 * κ.cutoff ≤ g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) *
      Real.exp (-3 * κ.backgroundBound) := by
    rw [ho]
    exact κ.cutoff_small
  rw [hnorm]
  linarith [hcs, hfin, κ.cutoff_pos]

/-- The inverse retained ratio is holomorphic on the series region, where the ratio unit and the numerator
correction do not vanish. -/
private theorem fastRecipe_inv_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (x : FastActionPoint g)
    (hx : x ∈ fastSeriesRegion g κ) :
    AnalyticAt ℂ (fun w : FastActionPoint g => ((fastPoleRatio g (fastExtension D)).value w.1)⁻¹) x := by
  classical
  obtain ⟨hslots, hbox, -⟩ := hx
  let E := fastExtension D
  have hball : x.1.2 ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hbox).2
  have hE : x.1.2 ∈ E.domain := (κ.ball_inside hball).1.1.1
  have hsl (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : FastActionPoint g => w.1.1 t) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_fst)
  have hNum : AnalyticAt ℂ (fun w : FastActionPoint g =>
      1 + ∑ t, (fastPoleRatio g E).numerator t w.1.2 * w.1.1 t) x := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t _
    have hscalar : AnalyticAt ℂ (fun w : FastActionPoint g =>
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 • w.1.1 t) x :=
      (hsl t).const_smul (c := fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
    simpa [smul_eq_mul, fastPoleRatio] using hscalar
  have hDen : AnalyticAt ℂ (fun w : FastActionPoint g =>
      1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) x := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t _
    have hscalar : AnalyticAt ℂ (fun w : FastActionPoint g =>
        fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 • w.1.1 t) x :=
      (hsl t).const_smul (c := fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1)
    simpa [smul_eq_mul, fastPoleRatio] using hscalar
  have hUnit : AnalyticAt ℂ (fun w : FastActionPoint g => g.ratioUnit E w.1.2) x := by
    have hbgPair (l : Fin m) : AnalyticAt ℂ
        (fun p : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => E.background p.2 l) x.1 :=
      ((E.background_analytic l) x.1.2 hE).comp analyticAt_snd
    have hbg (l : Fin m) : AnalyticAt ℂ (fun w : FastActionPoint g => E.background w.1.2 l) x :=
      (hbgPair l).comp analyticAt_fst
    unfold MixedUnbalancedGeometry.ratioUnit
    exact analyticAt_const.mul (analyticAt_cexp.comp (((hbg _).sub (hbg _)).sub (hbg _)))
  have heq : (fun w : FastActionPoint g => ((fastPoleRatio g E).value w.1)⁻¹) =
      fun w : FastActionPoint g => w.1.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) /
        (g.ratioUnit E w.1.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t w.1.2 * w.1.1 t)) := by
    funext w
    simp [RationalPoleRatio.value, fastPoleRatio, inv_div]
  have hne : g.ratioUnit E x.1.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t) ≠ 0 := by
    have hu : 2048 * κ.cutoff < ‖g.ratioUnit E x.1.2‖ := fastRecipe_ratioUnit_box κ hbox
    have hs := (fastPoleRatio_corrections_small g Φ κ E x.1.1 (fun t => (hslots t).le) x.1.2).1
    apply mul_ne_zero
    · intro h0
      rw [h0, norm_zero] at hu
      linarith [κ.cutoff_pos]
    · intro h0
      have hval : ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t = -1 := by
        linear_combination h0
      rw [hval, norm_neg, norm_one] at hs
      norm_num at hs
  rw [heq]
  exact ((hsl _).mul hDen).div (hUnit.mul hNum) hne

/-- The argument `L·D` is bounded by the number of slots when all slot values are bounded by one. -/
private theorem fastRecipe_LD_norm_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 1) :
    ‖fastLDValue g z‖ ≤ (Fintype.card (FastSlotIndex g) : ℝ) := by
  unfold fastLDValue
  calc _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [norm_mul]
        split <;> simp [hz (fastSlotEquiv g s)]
    _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp

/-- The monomial of bounded amplitudes is bounded by the power of the bound with the total degree. -/
private theorem fastRecipe_monomial_norm_le {N : ℕ} (z : ComplexSpace N) (μ : Fin N → ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hz : ∀ i, ‖z i‖ ≤ ρ) : ‖fastMonomial z μ‖ ≤ ρ ^ (∑ i, μ i) := by
  unfold fastMonomial
  rw [norm_prod]
  calc ∏ i, ‖z i ^ μ i‖ = ∏ i, ‖z i‖ ^ μ i := by simp [norm_pow]
    _ ≤ ∏ i, ρ ^ μ i := by
        gcongr with i
        exact hz i
    _ = ρ ^ (∑ i, μ i) := Finset.prod_pow_eq_pow_sum _ _ _

/-- Each triple summand of the full-charge series is bounded by the product of the endpoint majorant and the
inverse-slope factor `rate^i · i! · H^i` (zero for `i ≥ Q`) on the region. -/
private theorem fastSeriesWeight_norm_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (r Q : ℕ) (x : FastActionPoint g) (ρ rate R H : ℝ)
    (maj : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ)
    (hR : (Fintype.card (FastSlotIndex g) : ℝ) ≤ R)
    (hslot : ∀ t, ‖x.1.1 t‖ ≤ 1)
    (hamp : ‖fastAmplitudes x.2‖ ≤ ρ)
    (hH : ‖((fastPoleRatio g E).value x.1)⁻¹‖ ≤ H)
    (hcoef : ∀ (ℓ q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
      ‖fastEndpointInfinityCoefficient S r ℓ q μ (x.2.2.2.1, x.2.2.2.2)‖ ≤ rate ^ q * (q.factorial : ℝ) * maj μ ℓ)
    (hmaj : ∀ μ ℓ, 0 ≤ maj μ ℓ) (hrate : 0 ≤ rate)
    (w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ) :
    ‖fastSeriesWeight g E r Q x w‖ ≤
      (maj w.1.1 w.1.2 * ρ ^ (additiveFastDegree w.1.1.1 + additiveFastDegree w.1.1.2) * R ^ w.1.2) *
        (if w.2 < Q then rate ^ w.2 * (w.2.factorial : ℝ) * H ^ w.2 else 0) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hamp
  have hR0 : 0 ≤ R := le_trans (Nat.cast_nonneg _) hR
  have hcq : ‖(if r = 0 then (1 : ℂ) else fastSlotAt g x.1.1 .charge trivial)‖ ≤ 1 := by
    split_ifs
    · simp
    · exact hslot _
  have hsh : ‖fastSlotAt g x.1.1 .shift trivial‖ ≤ 1 := hslot _
  have hLD : ‖fastLDValue g x.1.1‖ ≤ R :=
    (fastRecipe_LD_norm_le g x.1.1 hslot).trans hR
  have hmono : ‖fastMonomial (fastAmplitudes x.2) (fun t => w.1.1.1 t + w.1.1.2 t)‖ ≤
      ρ ^ (additiveFastDegree w.1.1.1 + additiveFastDegree w.1.1.2) := by
    have h := fastRecipe_monomial_norm_le (fastAmplitudes x.2) (fun t => w.1.1.1 t + w.1.1.2 t) ρ hρ
      (fun i => (norm_le_pi_norm _ i).trans hamp)
    have hsum : ∑ i, (w.1.1.1 i + w.1.1.2 i) =
        additiveFastDegree w.1.1.1 + additiveFastDegree w.1.1.2 := by
      simp [additiveFastDegree, Finset.sum_add_distrib]
    rwa [hsum] at h
  unfold fastSeriesWeight
  by_cases hi : w.2 < Q
  · simp only [if_pos hi]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hcoefw := hcoef w.1.2 w.2 w.1.1
    have hhw := pow_le_pow_left₀ (norm_nonneg _) hH w.2
    have hLDw := pow_le_pow_left₀ (norm_nonneg _) hLD w.1.2
    have hshw := pow_le_one₀ (norm_nonneg _) hsh (n := fastPairSteps S w.1.1 - w.1.2)
    have hcoefnn : 0 ≤ rate ^ w.2 * (w.2.factorial : ℝ) * maj w.1.1 w.1.2 :=
      mul_nonneg (mul_nonneg (pow_nonneg hrate _) (Nat.cast_nonneg _)) (hmaj _ _)
    have s1 := mul_le_mul hcq hcoefw (norm_nonneg _) zero_le_one
    have s2 := mul_le_mul s1 hmono (norm_nonneg _) (mul_nonneg zero_le_one hcoefnn)
    have s3 := mul_le_mul s2 hshw (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg zero_le_one hcoefnn) (pow_nonneg hρ _))
    have s4 := mul_le_mul s3 hLDw (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one hcoefnn) (pow_nonneg hρ _)) zero_le_one)
    have s5 := mul_le_mul s4 hhw (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one hcoefnn) (pow_nonneg hρ _)) zero_le_one)
        (pow_nonneg hR0 _))
    calc _ ≤ _ := s5
      _ = (maj w.1.1 w.1.2 * ρ ^ (additiveFastDegree w.1.1.1 + additiveFastDegree w.1.1.2) * R ^ w.1.2) *
          (rate ^ w.2 * (w.2.factorial : ℝ) * H ^ w.2) := by ring
  · simp [hi]

/-- The sum over the fiber of a recipe index is the sum over endpoint pairs of total charge `t.2.1`. -/
private theorem fastSeries_fiber_sum (r : ℕ) (t : MixedFastRecipeIndex) (ht : t.1 = r)
    (f : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ → ℂ) :
    ∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, f w.1 =
      ∑' μ : MixedFastIndex S × MixedFastIndex S,
        (if fastSeriesTau μ = t.2.1 then f ((μ, t.2.2.1), t.2.2.2) else 0) := by
  classical
  let g : (MixedFastIndex S × MixedFastIndex S) → ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ :=
    fun μ => ((μ, t.2.2.1), t.2.2.2)
  have hg : Function.Injective g := by
    intro μ μ' h
    simpa [g] using congrArg (fun w => w.1.1) h
  have hsupp : Function.support (Set.indicator (fastSeriesIndex (S := S) r ⁻¹' {t}) f) ⊆ Set.range g := by
    intro w hw
    have hmem : fastSeriesIndex (S := S) r w = t := by
      by_contra hn
      exact hw (Set.indicator_of_notMem (show w ∉ fastSeriesIndex (S := S) r ⁻¹' {t} from fun h => hn h) f)
    have h1 : w.1.2 = t.2.2.1 := congrArg (fun q => q.2.2.1) hmem
    have h2 : w.2 = t.2.2.2 := congrArg (fun q => q.2.2.2) hmem
    refine ⟨w.1.1, ?_⟩
    obtain ⟨⟨μ, ℓ⟩, i⟩ := w
    simp only at h1 h2
    subst h1 h2
    rfl
  rw [tsum_subtype, ← hg.tsum_eq hsupp]
  congr 1
  funext μ
  by_cases hτ : fastSeriesTau μ = t.2.1
  · have hmem : g μ ∈ fastSeriesIndex (S := S) r ⁻¹' {t} := by
      show fastSeriesIndex (S := S) r (g μ) = t
      exact Prod.ext ht.symm (Prod.ext hτ (Prod.ext rfl rfl))
    simp [g, hτ, Set.indicator_of_mem hmem]
  · have hmem : g μ ∉ fastSeriesIndex (S := S) r ⁻¹' {t} := by
      intro h
      have h' : fastSeriesIndex (S := S) r (g μ) = t := h
      exact hτ (congrArg (fun q => q.2.1) h')
    simp [g, hτ, Set.indicator_of_notMem hmem]

/-- At the natural charge `r`, the stage-true value is the full-charge term with the charge `r`. -/
private theorem fastRecipe_baseValue_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (r : ℕ) (p : ℤ)
    (x : FastActionPoint g) :
    fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey r true p x.1 x.2 =
      fastFullChargeTerm S (fastGevreyDegree κ.gevrey p) r (fastSlotAt g x.1.1 .shift trivial)
        (fastLDValue g x.1.1) (fastSlotAt g x.1.1 .charge trivial)
        ((fastPoleRatio g (fastExtension D)).value x.1)⁻¹ x.2 := by
  classical
  have hν : ∃ j : ℕ, (j : ℝ) = (r : ℝ) := ⟨r, rfl⟩
  have hc : hν.choose = r := Nat.cast_injective hν.choose_spec
  unfold fastBaseValueAt
  rw [dif_pos hν]
  simp only [if_true, hc]

/-- The amplitude coordinates of a coefficient point are continuous. -/
private theorem fastRecipe_continuous_amplitudes :
    Continuous (fun pt : MixedCoefficientPoint S => fastAmplitudes pt) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [fastAmplitudes, Fin.append_left]
    exact (continuous_apply j).comp continuous_fst
  · simp only [fastAmplitudes, Fin.append_right]
    exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)

/-- The series region is open. -/
private theorem fastSeriesRegion_isOpen {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) : IsOpen (fastSeriesRegion g κ) := by
  unfold fastSeriesRegion
  simp only [Set.setOf_and, Set.setOf_forall]
  refine (isOpen_iInter_of_finite fun t => isOpen_lt ?_ continuous_const).inter
    ((κ.box_open.preimage (by fun_prop)).inter
    ((isOpen_lt ?_ continuous_const).inter
    ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const))))
  · fun_prop
  · exact (continuous_norm.comp (fastRecipe_continuous_amplitudes.comp (by fun_prop)))
  · fun_prop
  · fun_prop

/-- The sum over the triples of the full-charge summands is the full-charge term. -/
private theorem fastRecipe_total_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (r Q : ℕ) (x : FastActionPoint g)
    (hsum : Summable (fun w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ => fastSeriesWeight g E r Q x w)) :
    ∑' w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ, fastSeriesWeight g E r Q x w =
      fastFullChargeTerm S Q r (fastSlotAt g x.1.1 .shift trivial) (fastLDValue g x.1.1)
        (fastSlotAt g x.1.1 .charge trivial) ((fastPoleRatio g E).value x.1)⁻¹ x.2 := by
  classical
  have hsl : ∀ i : ℕ, Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
      fastSeriesWeight g E r Q x (z, i)) := fun i =>
    hsum.comp_injective (i := fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ => (z, i))
      (fun z z' h => (Prod.ext_iff.1 h).1)
  have hzero : ∀ z : (MixedFastIndex S × MixedFastIndex S) × ℕ, ∀ i ∉ Finset.range Q,
      fastSeriesWeight g E r Q x (z, i) = 0 := by
    intro z i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [fastSeriesWeight, Nat.not_lt.2 hi]
  have hsplit : ∀ i : ℕ, ∑' z : (MixedFastIndex S × MixedFastIndex S) × ℕ, fastSeriesWeight g E r Q x (z, i) =
      ∑' μ : MixedFastIndex S × MixedFastIndex S, ∑' ℓ : ℕ, fastSeriesWeight g E r Q x ((μ, ℓ), i) :=
    fun i => (hsl i).tsum_prod' (fun μ => (hsl i).prod_factor μ)
  rw [hsum.tsum_prod' (fun z => hsum.prod_factor z)]
  rw [tsum_congr fun z => tsum_eq_sum (s := Finset.range Q) (fun i hi => hzero z i hi)]
  rw [Summable.tsum_finsetSum (s := Finset.range Q) fun i _ => hsl i]
  simp only [hsplit]
  unfold fastFullChargeTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < Q := Finset.mem_range.1 hi
  have hW : ∀ μ : MixedFastIndex S × MixedFastIndex S, ∀ ℓ : ℕ,
      fastSeriesWeight g E r Q x ((μ, ℓ), i) =
        (if r = 0 then 1 else fastSlotAt g x.1.1 .charge trivial) *
          (((fastPoleRatio g E).value x.1)⁻¹ ^ i *
            (iteratedDeriv i (fastInfinityExtension
              (fastEndpointFactor S r ℓ μ.1 μ.2 x.2.2.2.2 x.2.2.2.1)) 0 / (i.factorial : ℂ) *
              fastMonomial (fastAmplitudes x.2) (fun t => μ.1 t + μ.2 t) *
              (fastSlotAt g x.1.1 .shift trivial) ^ (fastPairSteps S μ - ℓ) *
              fastLDValue g x.1.1 ^ ℓ)) := by
    intro μ ℓ
    simp only [fastSeriesWeight, if_pos hi', fastEndpointInfinityCoefficient]
    ring
  simp only [hW, tsum_mul_left]
  try ring

/-- The state and parameter of a coefficient point are holomorphic functions of the point. -/
private theorem fastRecipe_ordinary_projection_analyticAt (y : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun z : MixedCoefficientPoint S => (z.2.2.1, z.2.2.2)) y := by
  let L₁ : MixedCoefficientPoint S →L[ℂ] (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    ContinuousLinearMap.snd ℂ _ _
  let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
      (ℂ × ComplexSpace S.ordinaryDimension) :=
    ContinuousLinearMap.snd ℂ _ _
  have h := (L₂.comp L₁).analyticAt y
  convert h using 1 <;> rfl

/-- Each amplitude coordinate of a coefficient point is holomorphic. -/
private theorem fastRecipe_amplitude_analyticAt (i : Fin (S.left.count + S.right.count))
    (y : MixedCoefficientPoint S) : AnalyticAt ℂ (fun z : MixedCoefficientPoint S => fastAmplitudes z i) y := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : AnalyticAt ℂ (fun z : MixedCoefficientPoint S => z.1 j) y :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
        (ContinuousLinearMap.fst ℂ _ _)).analyticAt y
    simpa [fastAmplitudes, Fin.append_left] using h
  · have h : AnalyticAt ℂ (fun z : MixedCoefficientPoint S => z.2.1 j) y :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt y
    simpa [fastAmplitudes, Fin.append_right] using h

/-- Each slot coordinate of the small arguments is holomorphic. -/
private theorem fastRecipe_slot_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (t : Fin (Fintype.card (FastSlotIndex g))) (x : FastActionPoint g) :
    AnalyticAt ℂ (fun w : FastActionPoint g => w.1.1 t) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp
    (analyticAt_fst.comp analyticAt_fst)

/-- Each triple summand of the full-charge series is holomorphic on the series region. -/
private theorem fastSeriesWeight_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) (r Q : ℕ)
    (w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ) (x : FastActionPoint g)
    (hx : x ∈ fastSeriesRegion g κ) :
    AnalyticAt ℂ (fun y : FastActionPoint g => fastSeriesWeight g (fastExtension D) r Q y w) x := by
  by_cases hi : w.2 < Q
  · simp only [fastSeriesWeight, if_pos hi]
    have hcq : AnalyticAt ℂ (fun y : FastActionPoint g =>
        if r = 0 then (1 : ℂ) else fastSlotAt g y.1.1 .charge trivial) x := by
      by_cases h0 : r = 0
      · simp only [if_pos h0]
        exact analyticAt_const
      · simp only [if_neg h0]
        exact fastRecipe_slot_analyticAt g _ x
    have hcoef : AnalyticAt ℂ (fun y : FastActionPoint g =>
        fastEndpointInfinityCoefficient S r w.1.2 w.2 w.1.1 (y.2.2.2.1, y.2.2.2.2)) x := by
      have hpt : (x.2.2.2.1, x.2.2.2.2) ∈
          {v : FastEndpointOrdinaryPoint S | ‖v.1‖ < 2 * κ.state ∧
            ‖v.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} :=
        ⟨hx.2.2.2.1, hx.2.2.2.2⟩
      have hA := κ.endpoint_analytic r w.1.2 w.2 w.1.1 (x.2.2.2.1, x.2.2.2.2) hpt
      have hsnd : AnalyticAt ℂ (fun y : FastActionPoint g => y.2) x := analyticAt_snd
      have hP : AnalyticAt ℂ (fun y : FastActionPoint g => (y.2.2.2.1, y.2.2.2.2)) x :=
        (fastRecipe_ordinary_projection_analyticAt x.2).comp hsnd
      exact hA.comp_of_eq hP rfl
    have hmono : AnalyticAt ℂ (fun y : FastActionPoint g =>
        fastMonomial (fastAmplitudes y.2) (fun t => w.1.1.1 t + w.1.1.2 t)) x := by
      unfold fastMonomial
      apply Finset.analyticAt_fun_prod Finset.univ
      intro t _
      exact ((fastRecipe_amplitude_analyticAt t x.2).comp analyticAt_snd).pow _
    have hshift : AnalyticAt ℂ (fun y : FastActionPoint g =>
        fastSlotAt g y.1.1 .shift trivial ^ (fastPairSteps S w.1.1 - w.1.2)) x :=
      (fastRecipe_slot_analyticAt g _ x).pow _
    have hLD : AnalyticAt ℂ (fun y : FastActionPoint g => fastLDValue g y.1.1 ^ w.1.2) x := by
      apply AnalyticAt.pow
      unfold fastLDValue
      apply Finset.analyticAt_fun_sum Finset.univ
      intro s _
      exact analyticAt_const.mul (fastRecipe_slot_analyticAt g (fastSlotEquiv g s) x)
    have hh : AnalyticAt ℂ (fun y : FastActionPoint g =>
        ((fastPoleRatio g (fastExtension D)).value y.1)⁻¹ ^ w.2) x :=
      (fastRecipe_inv_analyticAt g Φ κ x hx).pow _
    exact ((((hcq.mul hcoef).mul hmono).mul hshift).mul hLD).mul hh
  · simp only [fastSeriesWeight, if_neg hi]
    exact analyticAt_const

/-- **The stage-true fast value is the series of the endpoint recipe terms.** On the region, the presentation value of
the natural charge `r` at bin `p` after the ratio transition is the sum of the terms of the recipe indices of charge `r`
and inverse-slope degree below the bin's truncation degree, each holomorphic on the region and bounded there by a
summable family. Source: `08-mixed.tex:918–927,1009–1137,1166–1183`. -/
theorem fastRecipeSeries_hasSum {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (r : ℕ) (p : ℤ) :
    ∃ u : MixedFastRecipeIndex → ℝ, Summable u ∧
      (∀ t, AnalyticOnNhd ℂ (fastRecipeSeriesTerm g (fastExtension D) r (fastGevreyDegree κ.gevrey p) t)
        (fastSeriesRegion g κ)) ∧
      ∀ x ∈ fastSeriesRegion g κ,
        (∀ t, ‖fastRecipeSeriesTerm g (fastExtension D) r (fastGevreyDegree κ.gevrey p) t x‖ ≤ u t) ∧
        HasSum (fun t => fastRecipeSeriesTerm g (fastExtension D) r (fastGevreyDegree κ.gevrey p) t x)
          (fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey r true p x.1 x.2) := by
  classical
  obtain ⟨H, hH0, hH⟩ := fastPoleRatio_inv_le g Φ κ
  set R : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1 with hRdef
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hRdef]
    linarith [(Nat.cast_nonneg (Fintype.card (FastSlotIndex g)) : (0 : ℝ) ≤ _)]
  have hRcard : (Fintype.card (FastSlotIndex g) : ℝ) ≤ R := by
    rw [hRdef]
    linarith
  obtain ⟨maj, hmaj0, hmajSum, hcoefBound⟩ := κ.endpoint_gevrey r R hR1
  set Q := fastGevreyDegree κ.gevrey p with hQ
  let G : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
    maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * R ^ z.2
  let c : ℕ → ℝ := fun i => if i < Q then κ.gevreyRate ^ i * (i.factorial : ℝ) * H ^ i else 0
  have hGnn : ∀ z, 0 ≤ G z := fun z =>
    mul_nonneg (mul_nonneg (hmaj0 _ _) (pow_nonneg (by linarith [κ.amplitude_pos]) _))
      (pow_nonneg (by linarith) _)
  have hcnn : ∀ i, 0 ≤ c i := fun i => by
    simp only [c]
    split_ifs
    · exact mul_nonneg (mul_nonneg (pow_nonneg κ.gevreyRate_pos.le _) (Nat.cast_nonneg _)) (pow_nonneg hH0 _)
    · exact le_refl 0
  have hc : Summable c := by
    refine summable_of_ne_finset_zero (s := Finset.range Q) (fun i hi => ?_)
    simp only [c, if_neg (show ¬ i < Q from fun h => hi (Finset.mem_range.2 h))]
  have hb : Summable (fun w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ => G w.1 * c w.2) :=
    hmajSum.mul_of_nonneg hc (fun z => hGnn z) hcnn
  have hbound : ∀ x ∈ fastSeriesRegion g κ, ∀ w : ((MixedFastIndex S × MixedFastIndex S) × ℕ) × ℕ,
      ‖fastSeriesWeight g (fastExtension D) r Q x w‖ ≤ G w.1 * c w.2 := by
    intro x hx w
    obtain ⟨hslots, hbox, hamp, hst, hpar⟩ := hx
    exact fastSeriesWeight_norm_le g (fastExtension D) r Q x (2 * κ.amplitude) κ.gevreyRate R H maj hRcard
      (fun t => (hslots t).le.trans (by linarith [κ.slot_le]))
      hamp.le (hH x.1 hslots (fastRecipe_ratioUnit_box κ hbox))
      (fun ℓ q μ => hcoefBound ℓ q μ _ _ hst hpar) hmaj0 κ.gevreyRate_pos.le w
  have hsumW : ∀ x ∈ fastSeriesRegion g κ,
      Summable (fun w => fastSeriesWeight g (fastExtension D) r Q x w) := fun x hx =>
    Summable.of_norm_bounded hb (fun w => hbound x hx w)
  have hterm : ∀ (x : FastActionPoint g) (t : MixedFastRecipeIndex),
      ∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, fastSeriesWeight g (fastExtension D) r Q x w.1 =
        fastRecipeSeriesTerm g (fastExtension D) r Q t x := by
    intro x t
    by_cases ht : t.1 = r
    · rw [fastSeries_fiber_sum r t ht]
      exact fastRecipe_fiber_term g (fastExtension D) r Q t ht x
    · have hE : fastSeriesIndex (S := S) r ⁻¹' {t} = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact ht (by have := congrArg Prod.fst h; simpa [fastSeriesIndex] using this.symm)
      rw [hE, tsum_empty]
      unfold fastRecipeSeriesTerm
      rw [if_neg (fun h => ht h.1)]
  have hfib : ∀ x ∈ fastSeriesRegion g κ, HasSum (fun t => fastRecipeSeriesTerm g (fastExtension D) r Q t x)
      (fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey r true p x.1 x.2) := by
    intro x hx
    have htot : ∑' w, fastSeriesWeight g (fastExtension D) r Q x w =
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey r true p x.1 x.2 := by
      rw [fastRecipe_total_eq g (fastExtension D) r Q x (hsumW x hx), fastRecipe_baseValue_eq g Φ κ r p x]
    have h := (hsumW x hx).hasSum.tsum_fiberwise (fastSeriesIndex (S := S) r)
    rw [htot] at h
    simpa only [hterm x] using h
  have hana : ∀ t, AnalyticOnNhd ℂ (fastRecipeSeriesTerm g (fastExtension D) r Q t) (fastSeriesRegion g κ) := by
    intro t
    have hfun : fastRecipeSeriesTerm g (fastExtension D) r Q t = fun x =>
        ∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, fastSeriesWeight g (fastExtension D) r Q x w.1 := by
      funext x
      rw [hterm x t]
    rw [hfun]
    exact analyticOnNhd_tsum_of_summable_bound (fastSeriesRegion_isOpen g κ)
      (fun w x hx => fastSeriesWeight_analyticAt g κ r Q w.1 x hx) (hb.subtype _)
      (fun w x hx => hbound x hx w.1)
  let u : MixedFastRecipeIndex → ℝ := fun t => ∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, G w.1.1 * c w.1.2
  have hu : Summable u := (hb.hasSum.tsum_fiberwise (fastSeriesIndex (S := S) r)).summable
  refine ⟨u, hu, hana, fun x hx => ⟨fun t => ?_, hfib x hx⟩⟩
  rw [← hterm x t]
  have hnorm : Summable (fun w : fastSeriesIndex (S := S) r ⁻¹' {t} => ‖fastSeriesWeight g (fastExtension D) r Q x w.1‖) :=
    Summable.of_nonneg_of_le (fun w => norm_nonneg _) (fun w => hbound x hx w.1) (hb.subtype _)
  calc ‖∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, fastSeriesWeight g (fastExtension D) r Q x w.1‖
      ≤ ∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, ‖fastSeriesWeight g (fastExtension D) r Q x w.1‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' w : fastSeriesIndex (S := S) r ⁻¹' {t}, G w.1.1 * c w.1.2 :=
        Summable.tsum_le_tsum (fun w => hbound x hx w.1) hnorm (hb.subtype _)

end Hilbert16.MixedLayers
