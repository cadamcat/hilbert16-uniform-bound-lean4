import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.RoomFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.Centers
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.RatioMotion
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
open Lean in
local macro "poleHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))
namespace SmallPrefixPoleBall

set_option maxHeartbeats 1600000 in
theorem ball_facts {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ ε₀ K U c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 1 ≤ K ∧ 1 ≤ U ∧ 0 ≤ c ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (j : ℕ), j ≤ g.ratioNode.val →
      ∀ (p : ℤ) (W s δ : ℝ), 1 ≤ W → 0 ≤ s → 0 < δ → δ ≤ 1 →
      ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
      (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x₀).1 t‖ ≤ κ.slot) →
      binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
      (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
      poleRatioSector (smallPoleInverseRadius S ν)
        ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) →
      (smallPoleLattices S ν).Separated
        ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) δ →
      ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ),
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x).2 ∈
        Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
      (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t‖ ≤ 5 / 4 * κ.slot) ∧
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 ∧
      2 / (3 * smallPoleInverseRadius S ν) ≤
        ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ∧
      -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖) ≤
        ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)).re ∧
      3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) / 2 ≤
        ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ∧
      ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ≤ U * W ∧
      (smallPoleLattices S ν).Separated
        ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) (δ / 2) ∧
      (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).factor t (complexOrdinaryPart x)‖ ≤ K) ∧
      (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) := by
  classical
  let B := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  obtain ⟨Ca, Ka, κa, ca, hCa, hKa, hκa, hca, hmot⟩ := smallPoint_motion g κ ν hν
  obtain ⟨Cb, κb, εb, hCb, hκb, hεb, hrat⟩ := smallPrefixPole_ratio_relative_motion g κ ν hν
  obtain ⟨U, hU, hcenter⟩ := center_bounds g κ ν hν
  let Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1
  have hMf1 : 1 ≤ Mf := by dsimp [Mf]; have := Nat.cast_nonneg (α := ℝ) (mixedRetainedLatticeBound S ν); linarith
  let C₀ := max Ca Cb
  have hC₀ : 1 ≤ C₀ := hCa.trans (le_max_left _ _)
  let ε₀ := min 1 (min εb (min (κ.slot / (4 * κa)) (1 / (64 * (κb + 1) * U * Mf))))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity [κ.slot_pos]
  have he1 : ε₀ ≤ 1 := min_le_left _ _
  have heb : ε₀ ≤ εb := (min_le_right _ _).trans (min_le_left _ _)
  have hea : ε₀ * κa ≤ κ.slot / 4 := by
    have h : ε₀ ≤ κ.slot / (4 * κa) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have heq : ε₀ * κb * U ≤ 1 / (64 * Mf) := by
    have h : ε₀ ≤ 1 / (64 * (κb + 1) * U * Mf) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]
    have hprod : ε₀ * κb * U * (64 * Mf) ≤ ε₀ * (κb + 1) * U * (64 * Mf) := by gcongr; linarith
    nlinarith
  refine ⟨C₀, ε₀, Ka, 2 * U, ca, hC₀, hε₀, hKa, by linarith, hca, ?_⟩
  intro N hN j hj p W s δ hW hs hδ hδ1 x₀ hx₀ hslots hbin hscale hre hsector hsep x hx
  have hN0 : N ≠ 0 := by omega
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀ hW
  let ε := ε₀ * δ ^ N * Real.exp (-(ca * s)) / (C₀ * W) ^ N
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hexp : Real.exp (-(ca * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hδN : δ ^ N ≤ δ := pow_le_of_le_one hδ.le hδ1 hN0
  have hεW : ε * W ≤ ε₀ * δ * Real.exp (-(ca * s)) := by
    have hW' : W ≤ (C₀ * W) ^ N :=
      le_trans (le_mul_of_one_le_left (by linarith) hC₀) (le_self_pow₀ hCW hN0)
    have hq : W / (C₀ * W) ^ N ≤ 1 := by rw [div_le_one (by positivity)]; exact hW'
    calc ε * W = ε₀ * δ ^ N * Real.exp (-(ca * s)) * (W / (C₀ * W) ^ N) := by dsimp [ε]; ring
      _ ≤ ε₀ * δ ^ N * Real.exp (-(ca * s)) * 1 := by gcongr
      _ ≤ ε₀ * δ * Real.exp (-(ca * s)) := by rw [mul_one]; gcongr
  have hεle : ε ≤ ε₀ * Real.exp (-(ca * s)) := by
    have : ε ≤ ε * W := le_mul_of_one_le_right hεpos.le hW
    have h2 : ε₀ * δ * Real.exp (-(ca * s)) ≤ ε₀ * Real.exp (-(ca * s)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε₀.le hδ1) (Real.exp_pos _).le
    linarith
  have hεε₀ : ε ≤ ε₀ := hεle.trans (by nlinarith [Real.exp_pos (-(ca * s))])
  have hε1 : ε ≤ 1 := hεε₀.trans he1
  have hεκ : ε * κa * Real.exp (ca * s) ≤ κ.slot / 4 := by
    calc ε * κa * Real.exp (ca * s) ≤ ε₀ * Real.exp (-(ca * s)) * κa * Real.exp (ca * s) := by gcongr
      _ = ε₀ * κa := by rw [show ε₀ * Real.exp (-(ca * s)) * κa * Real.exp (ca * s) = ε₀ * κa * (Real.exp (-(ca * s)) * Real.exp (ca * s)) by ring, ← Real.exp_add]; simp
      _ ≤ κ.slot / 4 := hea
  have hrad : poleCauchyRadius m N C₀ ε₀ ca W s δ = ε / (C₀ * W) ^ (m + 1) := by
    unfold poleCauchyRadius ε
    rw [show m + 1 + N = N + (m + 1) by omega, pow_add, ← div_div]
  have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by rw [Metric.mem_ball, dist_eq_norm, hrad] at hx; exact hx
  have hclose : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ → ‖x - x₀‖ < ε / (C' * W) ^ (m + 1) := by
    intro C' hC' hle
    exact hd.trans_le (div_le_div_of_nonneg_left hεpos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hle (by linarith)) _))
  obtain ⟨hxo, hxb, -, -, -, hrex, hfac, harg⟩ :=
    hmot j W s ε hW hs hεpos hε1 x₀ x hx₀ hscale hre (hclose Ca hCa (le_max_left _ _))
  let y := B.pointAt j x
  have hslotx : ∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot := by
    intro t
    by_cases he : B.Early j t
    · simp only [y, FlagPresentation.pointAt, he, if_true, norm_zero]
      positivity [κ.slot_pos]
    · have h1 : y.1 t = B.argument t x := by simp [y, FlagPresentation.pointAt, he]
      have h2 : (B.pointAt j x₀).1 t = B.argument t x₀ := by simp [FlagPresentation.pointAt, he]
      have h3 := hslots t
      rw [h2] at h3
      rw [h1]
      have h4 := (harg t he).trans hεκ
      linarith [norm_sub_norm_le (B.argument t x) (B.argument t x₀)]
  have hinvx : y.1 Q.inverseSlot ≠ 0 := by
    have hlate := smallNeighbour_inverse_late g ν hν j (hj.trans (Fin.le_iff_val_le_val.mp g.ratio_lt_retirement.le))
    change ¬ B.Early j Q.inverseSlot at hlate
    have hi : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by simp [y, FlagPresentation.pointAt, hlate]
    rw [hi]
    intro h0
    have hmul := smallPreChart_inverse_mul_scale g ν hν x
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  obtain ⟨hCU, hCL⟩ := hcenter j p W x₀ hj hW hx₀ hslots hbin hscale
  have hmove := hrat j W ε (hj.trans (Fin.le_iff_val_le_val.mp g.ratio_lt_retirement.le)) hW hεpos
    (hεε₀.trans heb) x₀ x hx₀ hscale hslots (hclose Cb hCb (le_max_right _ _))
  let c₀ := Q.value (B.pointAt j x₀)
  let cx := Q.value y
  have hΔ : ‖cx - c₀‖ ≤ δ / (64 * Mf) := by
    calc ‖cx - c₀‖ ≤ ε * κb * ‖c₀‖ := hmove
      _ ≤ ε * κb * (U * W) := by gcongr
      _ = κb * U * (ε * W) := by ring
      _ ≤ κb * U * (ε₀ * δ * Real.exp (-(ca * s))) := by gcongr
      _ ≤ κb * U * (ε₀ * δ * 1) := by gcongr
      _ = (ε₀ * κb * U) * δ := by ring
      _ ≤ 1 / (64 * Mf) * δ := mul_le_mul_of_nonneg_right heq hδ.le
      _ = δ / (64 * Mf) := by ring
  have hΔ1 : ‖cx - c₀‖ ≤ 1 / 64 := hΔ.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  obtain ⟨hrpos, hr1, -⟩ := (poleHelper% small_poleInverseRadius_bounds) S ν
  obtain ⟨hc₀ne, hc₀inv, hc₀re⟩ := hsector
  have hc₀pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀ne
  have hcbig : 1 ≤ smallPoleInverseRadius S ν * ‖c₀‖ := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hc₀pos] at hc₀inv
    nlinarith
  have hc32 : 32 ≤ ‖c₀‖ := by nlinarith [mul_le_mul_of_nonneg_right hr1 (norm_nonneg c₀)]
  have hnorm : 63 / 64 * ‖c₀‖ ≤ ‖cx‖ := by
    have := norm_sub_norm_le c₀ cx
    rw [norm_sub_rev] at this
    nlinarith
  have hbigx : 2 / (3 * smallPoleInverseRadius S ν) ≤ ‖cx‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hnorm hrpos.le]
  have hq4 : -(1 / 4 * ‖c₀‖) ≤ c₀.re := by
    have h' : -(1 / 4 * ‖c₀⁻¹‖) ≤ (c₀⁻¹).re := by linarith
    have := (poleHelper% small_sector_inv) (inv_ne_zero hc₀ne) h'
    rwa [inv_inv] at this
  have hsecx : -(9 / 32 * ‖cx‖) ≤ cx.re := by
    have h := Complex.abs_re_le_norm (cx - c₀)
    rw [Complex.sub_re] at h
    have hneg := neg_abs_le (cx.re - c₀.re)
    nlinarith
  have hsepx : (smallPoleLattices S ν).Separated cx (δ / 2) := by
    apply smallNeighbour_separated_of_close S ν hsep
    have hMpos : 0 < (mixedRetainedLatticeBound S ν : ℝ) := by
      exact_mod_cast (show 0 < mixedRetainedLatticeBound S ν by unfold mixedRetainedLatticeBound; omega)
    exact hΔ.trans (by
      apply div_le_div_of_nonneg_left hδ.le (by positivity)
      dsimp [Mf]
      have := Nat.cast_nonneg (α := ℝ) (mixedRetainedLatticeBound S ν)
      linarith)
  refine ⟨Metric.ball_subset_closedBall hxb, hslotx, hinvx, hbigx, hsecx, ?_, ?_, hsepx, hfac, hrex⟩
  · nlinarith
  · have := norm_sub_norm_le cx c₀
    have hUW : 1 ≤ U * W := one_le_mul_of_one_le_of_one_le hU hW
    nlinarith

end SmallPrefixPoleBall
end Hilbert16.MixedLayers
