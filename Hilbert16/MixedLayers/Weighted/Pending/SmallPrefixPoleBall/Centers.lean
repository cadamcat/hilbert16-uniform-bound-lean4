import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallStageBasic
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.Near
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
theorem center_bounds {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ (j : ℕ) (p : ℤ) (W : ℝ) (x : ComplexSpace (n + k)),
      j ≤ g.ratioNode.val → 1 ≤ W →
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
      (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t‖ ≤ κ.slot) →
      binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
      ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ≤ U * W ∧
      3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤
        ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ := by
  let R := g.leadingCoeff 0 / g.leadingCoeff 1
  have hR : 0 < R := div_pos (g.leading_pos 0) (g.leading_pos 1)
  let cL : ℝ := 7 / (36 * (R * Real.exp (3 * κ.backgroundBound)))
  have hcL : 0 < cL := by dsimp [cL]; positivity
  let U := max 1 (4 / cL)
  refine ⟨U, le_max_left _ _, ?_⟩
  intro j p W x hj hW hball hslot hbin hscale
  let B := smallBasePres g (fastChartData A) ν hν
  let y := B.pointAt j x
  let c := (fastPoleRatio g (fastExtension D)).value y
  have hjret : j ≤ g.retirementNode.val := hj.trans (Fin.le_iff_val_le_val.mp g.ratio_lt_retirement.le)
  have hlate := smallNeighbour_inverse_late g ν hν j hjret
  change ¬ B.Early j (fastPoleRatio g (fastExtension D)).inverseSlot at hlate
  have hinv : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      B.argument (fastPoleRatio g (fastExtension D)).inverseSlot x := by simp [y, FlagPresentation.pointAt, hlate]
  obtain ⟨hil, hiu⟩ := smallNeighbour_inverse_bin g ν hν p x hbin
  rw [← hinv] at hil hiu
  have hball2 : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hball)
  have hH := (smallNeighbour_inverseRatio_bounds g κ y hball2 hslot p hil hiu).1
  have heq : smallInverseRatio g (fastExtension D) y = c⁻¹ := (poleHelper% small_inverseRatio_eq_inv) g y
  have hCn : c ≠ 0 := by
    have hprod := smallPreChart_inverse_mul_scale g ν hν x
    have hI0 : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 := by
      rw [hinv]
      intro h0
      rw [h0, zero_mul] at hprod
      exact zero_ne_one hprod
    have hU := smallBinS_ratioUnit_ball g κ y.2 hball2
    have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by linarith [hU.2.2, κ.cutoff_pos]
    have hf := (poleHelper% small_factors_ne) g κ y (fun t => (hslot t).trans (by linarith [κ.slot_pos])) hfloor
    exact div_ne_zero hf.1 (mul_ne_zero hI0 hf.2)
  have hCp : 0 < ‖c‖ := norm_pos_iff.mpr hCn
  have hlow : cL * (2 : ℝ) ^ (-p) ≤ ‖c‖⁻¹ := by rw [heq, norm_inv] at hH; exact hH
  have hCp2 : ‖c‖ ≤ (2 : ℝ) ^ p / cL := by
    have h := mul_le_mul_of_nonneg_right hlow hCp.le
    rw [inv_mul_cancel₀ hCp.ne'] at h
    have h2p : (2 : ℝ) ^ (-p) * 2 ^ p = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    rw [le_div_iff₀ hcL]
    have h' := mul_le_mul_of_nonneg_right h (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) p))
    calc ‖c‖ * cL = cL * (2 : ℝ) ^ (-p) * ‖c‖ * 2 ^ p := by rw [show cL * (2 : ℝ) ^ (-p) * ‖c‖ * 2 ^ p = (‖c‖ * cL) * ((2 : ℝ) ^ (-p) * 2 ^ p) by ring, h2p, mul_one]
      _ ≤ 2 ^ p := by simpa using h'
  have hscaleK := hscale g.ratioNode hj
  have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h2W : (2 : ℝ) ^ p ≤ 4 * W := by have := hbin.1; change (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ at this; rw [hp2] at this; linarith
  refine ⟨?_, ?_⟩
  · calc ‖c‖ ≤ 2 ^ p / cL := hCp2
      _ ≤ 4 * W / cL := div_le_div_of_nonneg_right h2W hcL.le
      _ = (4 / cL) * W := by ring
      _ ≤ U * W := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have hlow := (poleHelper% small_ratio_norm_lower) g κ ν hν j hjret x
      (fun t => (hslot t).trans (by linarith [κ.slot_pos]))
    have hunit := (poleHelper% small_ratioUnit_lower_ball) g κ (complexOrdinaryPart x) hball2
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := κ.cutoff_small.trans hunit
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ := by gcongr; exact hbin.1
      _ ≤ ‖c‖ := hlow

end SmallPrefixPoleBall
end Hilbert16.MixedLayers
