import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.NumberCutoffEqLarge
import Hilbert16.CleanRoom.Calculus.NumberCutoffGtLarge
import Hilbert16.CleanRoom.Calculus.NumberJoinSlopeRatios
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.HeightOptimization
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LargeSlopePackage
import Hilbert16.Separation.LeftHeights
/-! # Large-slope central suppression with the precision displayed

The numerical gap gain with its exponent displayed (`exists_exponential_gap_gain_explicit`, exponent `min c 1 / 2`),
the central weighted bound for any large-slope source ratio with a given exponent
(`exists_large_central_weighted_bound_of_ratio`), and the large-slope central suppression whose precision is
`min c 1 / 2` for the displayed large-slope factor `c = largeSlopeSourceFactor N comparison (1/4) acoef (Σ |a|)`
(`separation_large_slope_central_explicit`). The relative gap speed is at most the number `N` times the next rate past
a level `L₀`; the precision reads the number, the barrier comparison and the coefficients of the signature, and no
constant of the members' geometries. Source: `03-separation.tex:544–548, 617–760, 944–957`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-- The displayed large-slope factor is positive. -/
theorem largeSlopeSourceFactor_pos {N comparison ρ acoef Sall : ℝ} (hcomp : 0 < comparison) (hρ : 0 < ρ)
    (hacoef : 0 < acoef) (hS : 0 ≤ Sall) : 0 < largeSlopeSourceFactor N comparison ρ acoef Sall := by
  unfold largeSlopeSourceFactor largeSlopeFactor largeCutoffEqFactor largeCutoffGtFactor
  have := proxyCentralComparison_pos hcomp
  positivity

/-- A positive exponential weight in the gap, multiplied by the current scale, dominates an exponential in the
preceding logarithm, at the exponent `min c 1 / 2`. -/
theorem exists_exponential_gap_gain_explicit {a b c d C : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (hC : 0 < C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f g x s : ℝ,
      T ≤ f → T ≤ g → Real.exp f / C ≤ x → s ≤ b * Real.exp f →
      a + s - (3 / 4 : ℝ) * d * Real.exp (c * g) * x ≤
        -Real.exp (min c 1 / 2 * (g + f)) := by
  let δ := min c 1 / 2
  let k := d / (2 * C)
  let T := max 1 (max ((4 * b * C / d) / c) (((a + 1) / k) / δ))
  have hδ : 0 < δ := div_pos (lt_min hc zero_lt_one) zero_lt_two
  have hk : 0 < k := div_pos hd (mul_pos zero_lt_two hC)
  refine ⟨T, le_max_left _ _, ?_⟩
  intro f g x s hf hg hx hs
  show a + s - (3 / 4 : ℝ) * d * Real.exp (c * g) * x ≤ -Real.exp (δ * (g + f))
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

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Large central slopes permit an exponential weight `e^{c g}` in the actual preceding logarithmic gap, for every
large-slope source ratio with the exponent `c`. -/
theorem exists_large_central_weighted_bound_of_ratio {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} {L : CoupledLeftColumns G B growth}
    (weighted : WeightedCoupledEstimate G B L) {ρ : ℝ} (hρ : 0 < ρ) (far₀ : CoupledFarThreshold G)
    (c : ℝ) (hc : 0 < c)
    (hlarge : ∃ M : ℝ, M = 1 ∧ 0 < M ∧ ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re →
        ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
          (A.test i).geometry.commonStart + 1 ≤ z.re →
          ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
          Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
            ((G.packet i sourceSign).source q).cost z) :
    ∃ M : ℝ, M = 1 ∧ 0 < M ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        far₀.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        M ≤ precedingSlope (A.test i).path p hp a.re → L.column i < a.re →
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
        let H := weighted.precision / 2 *
          Real.exp (c * precedingGap (A.test i).path p hp a.re)
        0 < H ∧ ‖B.value i a‖ ≤ Real.exp (weighted.additiveConstant +
          weighted.growthCoefficient * (B.scale i p a).re - (1 - ρ) * H * B.x i a) := by
  obtain ⟨M, hMEq, hM, far, hfar, hcost⟩ := hlarge
  refine ⟨M, hMEq, hM, far, hfar, ?_⟩
  intro i hp a ha hready hslope hleft hleftheight
  let H := weighted.precision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)
  have hH : 0 < H := mul_pos (div_pos weighted.precision_positive zero_lt_two) (Real.exp_pos _)
  refine ⟨hH, ?_⟩
  exact norm_value_le_of_source_ratio B weighted hH hρ.le ha.1 hleft hleftheight
    le_rfl fun sourceSign q z hz hleft_z =>
      hcost i hp a ha hready hslope sourceSign q z hz
        (by linarith [L.commonStart_backstep i, growth.backstep_pos hp, (A.test i).geometry_backstep])

/-- The large-slope source ratio with its exponent displayed and the weighted estimate give central suppression at
the precision `min c 1 / 2`, `c = largeSlopeSourceFactor N comparison (1/4) acoef (Σ |a|)`, where the relative gap
speed is at most the number `N` times the next rate past a level `L₀`: the precision reads no constant of the
members' geometries. Source: `03-separation.tex:544–548, 617–760, 944–957`. -/
theorem separation_large_slope_central_explicit (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (weighted : WeightedCoupledEstimate G B L) (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∃ central : LargeSlopeCentralSuppression G B, central.precision =
      min (largeSlopeSourceFactor N B.comparison (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 ∧
      central.slopeThreshold = 1 := by
  set c := largeSlopeSourceFactor N B.comparison (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|) with hcdef
  have hc : 0 < c := largeSlopeSourceFactor_pos B.comparison_positive (by norm_num) hacoefpos
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
  obtain ⟨M, hMEq, hM, ratioFar, hratioReady, hratio⟩ :=
    exists_large_central_weighted_bound_of_ratio B weighted (ρ := 1 / 4) (by norm_num) ratios.far c hc
      (exists_large_slope_source_ratio_explicit G Q B ratios.far N L₀ hN hspeed acoef hacoefpos hacoeff
        (1 / 4) (by norm_num))
  obtain ⟨leftFar, _, hleft⟩ := exists_central_left_height_fraction B ratios L
    (ρ := 1 / 4) (by norm_num)
  let d := weighted.precision / 2
  have hd : 0 < d := div_pos weighted.precision_positive zero_lt_two
  obtain ⟨T, _, hnumeric⟩ := exists_exponential_gap_gain_explicit
    weighted.additiveConstant_nonnegative
    (b := weighted.growthCoefficient * B.comparison)
    hc hd ratios.comparison_positive
  let base := combineCoupledFarThreshold ratioFar leftFar
  let far := enlargeCoupledFarThreshold base T
  set δ : ℝ := min c 1 / 2 with hδdef
  have hδ : 0 < δ := div_pos (lt_min hc one_pos) two_pos
  refine ⟨{
    slopeThreshold := M
    slopeThreshold_positive := hM
    precision := δ
    precision_positive := hδ
    far := far
    bound := ?_
  }, rfl, hMEq⟩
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

#print axioms largeSlopeSourceFactor_pos
#print axioms exists_exponential_gap_gain_explicit
#print axioms exists_large_central_weighted_bound_of_ratio
#print axioms separation_large_slope_central_explicit

end Hilbert16.CleanRoom
