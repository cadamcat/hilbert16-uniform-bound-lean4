import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.SlopeWeights
/-!
Exponential weights in the preceding logarithmic gap give central
suppression on a smaller exponential scale. The numerical thresholds
are common to the controlled family and precede every target.
Source: §3, lines 944–957 and 1401–1407.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

/-- A positive exponential weight in the gap, multiplied by the current
scale, dominates an exponential in the preceding logarithm. -/
theorem exists_exponential_gap_gain {a b c d C : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (hC : 0 < C) :
    ∃ δ T : ℝ, 0 < δ ∧ 1 ≤ T ∧ ∀ f g x s : ℝ,
      T ≤ f → T ≤ g → Real.exp f / C ≤ x → s ≤ b * Real.exp f →
      a + s - (3 / 4 : ℝ) * d * Real.exp (c * g) * x ≤
        -Real.exp (δ * (g + f)) := by
  let δ := min c 1 / 2
  let k := d / (2 * C)
  let T := max 1 (max ((4 * b * C / d) / c) (((a + 1) / k) / δ))
  have hδ : 0 < δ := div_pos (lt_min hc zero_lt_one) zero_lt_two
  have hk : 0 < k := div_pos hd (mul_pos zero_lt_two hC)
  refine ⟨δ, T, hδ, le_max_left _ _, ?_⟩
  intro f g x s hf hg hx hs
  have hf0 : 0 ≤ f := (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hf)
  have hg0 : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hg)
  have hgFloor : (4 * b * C / d) / c ≤ g :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hcg : 4 * b * C / d ≤ c * g := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hgFloor
  have hfloor : 4 * b * C ≤ d * Real.exp (c * g) := by
    have h := (div_le_iff₀ hd).mp (hcg.trans
      (by linarith [Real.add_one_le_exp (c * g)] : c * g ≤ Real.exp (c * g)))
    simpa only [mul_comm] using h
  have hscaled := mul_le_mul_of_nonneg_right hfloor (div_pos (Real.exp_pos f) hC).le
  have hcancel : (4 * b * C) * (Real.exp f / C) = 4 * (b * Real.exp f) := by
    field_simp
  have hxscaled := mul_le_mul_of_nonneg_left hx (mul_pos hd (Real.exp_pos (c * g))).le
  have hquarter : s ≤ (d * Real.exp (c * g) * x) / 4 := by
    rw [hcancel] at hscaled
    nlinarith only [hs, hscaled, hxscaled]
  have hδc : 2 * δ ≤ c := by
    dsimp only [δ]
    linarith [min_le_left c 1]
  have hδ1 : 2 * δ ≤ 1 := by
    dsimp only [δ]
    linarith [min_le_right c 1]
  have hcombination : 2 * (δ * (g + f)) ≤ c * g + f := by
    nlinarith only [mul_le_mul_of_nonneg_right hδc hg0,
      mul_le_mul_of_nonneg_right hδ1 hf0]
  let t := δ * (g + f)
  have ht0 : 0 ≤ t := mul_nonneg hδ.le (add_nonneg hg0 hf0)
  have hfFloor : ((a + 1) / k) / δ ≤ f :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hf
  have htFloor : (a + 1) / k ≤ t := by
    have h := (div_le_iff₀ hδ).mp hfFloor
    dsimp only [t]
    nlinarith only [h, mul_nonneg hδ.le hg0]
  have hexpFloor : a + 1 ≤ k * Real.exp t := by
    have h := (div_le_iff₀ hk).mp (htFloor.trans
      (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t))
    simpa only [mul_comm] using h
  have hlarge := mul_le_mul_of_nonneg_right hexpFloor (Real.exp_pos t).le
  have haexp : a ≤ a * Real.exp t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp ht0) ha
  have hgain : a + Real.exp t ≤ k * Real.exp (2 * t) := by
    rw [two_mul, Real.exp_add]
    nlinarith only [hlarge, haexp]
  have hhalf : k * Real.exp (c * g + f) ≤ (d * Real.exp (c * g) * x) / 2 := by
    calc
      _ = d * Real.exp (c * g) * (Real.exp f / C) / 2 := by
        rw [Real.exp_add]
        dsimp only [k]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hxscaled (by norm_num)
  have hdominate := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hcombination) hk.le
  have hpaid : a + Real.exp t ≤ (d * Real.exp (c * g) * x) / 2 :=
    hgain.trans (hdominate.trans hhalf)
  nlinarith only [hquarter, hpaid]

end Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The actual large-slope ratio and weighted estimate give central
suppression at a common positive preceding-logarithm exponent. -/
theorem separation_large_slope_central_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) :
    Nonempty (LargeSlopeCentralSuppression G B) := by
  obtain ⟨M, c, hM, hc, ratioFar, hratioReady, hratio⟩ :=
    exists_large_central_weighted_bound B ratios weighted (ρ := 1 / 4) (by norm_num)
  obtain ⟨leftFar, _, hleft⟩ := exists_central_left_height_fraction B ratios L
    (ρ := 1 / 4) (by norm_num)
  let d := weighted.precision / 2
  have hd : 0 < d := div_pos weighted.precision_positive zero_lt_two
  obtain ⟨δ, T, hδ, _, hnumeric⟩ := exists_exponential_gap_gain
    weighted.additiveConstant_nonnegative
    (b := weighted.growthCoefficient * B.comparison)
    hc hd ratios.comparison_positive
  let base := combineCoupledFarThreshold ratioFar leftFar
  let far := enlargeCoupledFarThreshold base T
  refine ⟨{
    slopeThreshold := M
    slopeThreshold_positive := hM
    precision := δ
    precision_positive := hδ
    far := far
    bound := ?_
  }⟩
  intro i hp z hz hanchor hready hslope
  have hboth := combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base hready)
  obtain ⟨hcolumn, hheight⟩ := hleft i z hz hanchor hboth.2
  obtain ⟨_, hbound⟩ := hratio i hp z hz hboth.1 hslope hcolumn hheight
  have hratioPoint := hratioReady i z.re hboth.1
  let f := (A.test i).path.referenceLog p z.re
  let g := precedingGap (A.test i).path p hp z.re
  obtain ⟨ef, hef, hexprf⟩ := A.logarithm_comparisons p
  have hf := raiseComparisonThreshold_level hready hef
  rw [hexprf] at hf
  change T ≤ f at hf
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  obtain ⟨eg, heg, hexprg⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hg := raiseComparisonThreshold_level hready heg
  rw [hexprg] at hg
  dsimp only [RateExpression.eval] at hg
  have hgT : T ≤ g := by dsimp only [g, precedingGap]; linarith
  have hscale : weighted.growthCoefficient * (B.scale i p z).re ≤
      (weighted.growthCoefficient * B.comparison) * Real.exp f := by
    calc
      _ ≤ weighted.growthCoefficient * (B.comparison * (A.test i).path.scale p z.re) :=
        mul_le_mul_of_nonneg_left (B.scale_real_bound i z (subset_closure hz.1))
          weighted.growthCoefficient_positive.le
      _ = _ := by dsimp only [f, FreePath.scale]; ring
  have hnum := hnumeric f g (B.x i z) (weighted.growthCoefficient * (B.scale i p z).re)
    hf hgT (ratios.central_comparison i z hz hratioPoint).1 hscale
  have hreference : g + f = (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    dsimp only [g, f, precedingGap]
    ring
  rw [hreference] at hnum
  apply hbound.trans (Real.exp_le_exp.mpr ?_)
  convert hnum using 1 <;> dsimp only [d, g] <;> ring

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Separation.exists_exponential_gap_gain
#print axioms Hilbert16.Blueprint.Packages.separation_large_slope_central_proof
