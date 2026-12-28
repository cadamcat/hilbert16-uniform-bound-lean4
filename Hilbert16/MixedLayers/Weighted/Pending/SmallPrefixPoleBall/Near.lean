import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallStageBasic
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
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
theorem near_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (I : MixedSmallInputs G) (ν : ℝ)
    (p : ℤ) (W δ : ℝ) (hW : 1 ≤ W) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (y z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hball : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (hSlots : ∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot)
    (hinv0 : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0)
    (hcbig : 2 / (3 * smallPoleInverseRadius S ν) ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖)
    (hCsec : -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value y‖) ≤
      ((fastPoleRatio g (fastExtension D)).value y).re)
    (hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) / 2 ≤
      ‖(fastPoleRatio g (fastExtension D)).value y‖)
    (hCW : ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W)
    (hsep : (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value y) δ)
    (hz2 : z.2 = y.2)
    (hinvEq : z.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
    (hΔ : ∀ t, ‖z.1 t - y.1 t‖ ≤ κ.slot * δ / (64 * ((mixedRetainedLatticeBound S ν : ℝ) + 1) * W)) :
    z ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
    z.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 ∧
    ‖smallInverseRatio g (fastExtension D) z‖ ≤ 2 * smallPoleInverseRadius S ν ∧
    -‖smallInverseRatio g (fastExtension D) z‖ / 3 ≤ (smallInverseRatio g (fastExtension D) z).re ∧
    8 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) *
      ‖smallInverseRatio g (fastExtension D) z‖ ≤ (mixedRateDenominator S : ℝ) ∧
    ‖(fastPoleRatio g (fastExtension D)).value z‖ ≤ 2 * W ∧
    (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value z) (δ / 2) := by
  classical
  let Q := fastPoleRatio g (fastExtension D)
  let c := Q.value y
  let cz := Q.value z
  let Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1
  have hMf1 : 1 ≤ Mf := by dsimp [Mf]; have := Nat.cast_nonneg (α := ℝ) (mixedRetainedLatticeBound S ν); linarith
  have hMfpos : 0 < Mf := by linarith
  have hW0 : 0 < W := by linarith
  have hslot := κ.slot_pos
  obtain ⟨hsPIR0, hsPIR1, hsPIReq⟩ := (poleHelper% small_poleInverseRadius_bounds) S ν
  obtain ⟨hR0, hR1⟩ := (poleHelper% small_retainedRadius_bounds) S
  have hσ0 : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  have hc64 : 64 / 3 ≤ ‖c‖ := by
    refine le_trans ?_ hcbig
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hstep : κ.slot * δ / (64 * Mf * W) ≤ κ.slot / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ Mf * W := one_le_mul_of_one_le_of_one_le hMf1 hW
    nlinarith
  have hslotz : ∀ t, ‖z.1 t‖ ≤ 3 / 2 * κ.slot := by
    intro t
    have h1 := norm_le_norm_add_norm_sub' (z.1 t) (y.1 t)
    have h2 := (hΔ t).trans hstep
    linarith [hSlots t]
  have hslotj2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).trans (by linarith)
  have hslotz2 : ∀ t, ‖z.1 t‖ ≤ 2 * κ.slot := fun t => (hslotz t).trans (by linarith)
  have hball2 : y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hball
  have hOrd : y.2 ∈ (fastChartData A).ordinaryDomain :=
    κ.ball_inside (Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball2)
  have hCoef : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := κ.coefficient_cover _ hball2
  have hU := smallBinS_ratioUnit_ball g κ y.2 (Metric.ball_subset_closedBall hball2)
  have hFloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by linarith [hU.2.2, κ.cutoff_pos]
  have hfacY := (poleHelper% small_factors_ne) g κ y hslotj2 hFloor
  have hRegx : Q.Regular (y.1, y.2) := ⟨hinv0, hfacY.2⟩
  have hmove := ((poleHelper% small_ratio_motion) g κ y.1 z.1 y.2 hslotj2 hslotz2 hinvEq hRegx).2
  have hΔn : ‖z.1 - y.1‖ ≤ κ.slot * δ / (64 * Mf * W) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hΔ
  have hdC : ‖cz - c‖ ≤ δ / (16 * Mf) := by
    have hz : (z.1, y.2) = z := Prod.ext rfl hz2.symm
    rw [hz] at hmove
    calc ‖cz - c‖ ≤ ‖c‖ * ‖z.1 - y.1‖ / κ.slot := hmove
      _ ≤ W * (κ.slot * δ / (64 * Mf * W)) / κ.slot := by gcongr
      _ ≤ δ / (16 * Mf) := by
        field_simp
        nlinarith
  have hδM : δ / (16 * Mf) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hdC1 : ‖cz - c‖ ≤ 1 / 16 := hdC.trans hδM
  have hcz_lo : ‖c‖ - 1 / 16 ≤ ‖cz‖ := by
    have := norm_sub_norm_le c cz
    rw [norm_sub_rev] at this
    linarith
  have hcz_hi : ‖cz‖ ≤ 2 * W := by
    have := norm_sub_norm_le cz c
    linarith
  have hcz0 : cz ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcz_lo
    linarith
  have hczpos : 0 < ‖cz‖ := norm_pos_iff.mpr hcz0
  have hre : c.re - ‖cz - c‖ ≤ cz.re := by
    have h1 := Complex.abs_re_le_norm (cz - c)
    rw [Complex.sub_re] at h1
    have := neg_abs_le (cz.re - c.re)
    linarith
  have hcz_sec3 : -(1 / 3 * ‖cz‖) ≤ cz.re := by nlinarith
  let hz : ℂ := smallInverseRatio g (fastExtension D) z
  have hhz : hz = cz⁻¹ := (poleHelper% small_inverseRatio_eq_inv) g z
  have hhzn : ‖hz‖ = ‖cz‖⁻¹ := by rw [hhz, norm_inv]
  have hhzpos : 0 < ‖hz‖ := by rw [hhzn]; positivity
  have hhz_le : ‖hz‖ ≤ 2 * smallPoleInverseRadius S ν := by
    rw [hhzn]
    have hge : 1 / (2 * smallPoleInverseRadius S ν) ≤ ‖cz‖ := by
      have h2 : 1 / (2 * smallPoleInverseRadius S ν) ≤ 2 / (3 * smallPoleInverseRadius S ν) - 1 / 16 := by
        rw [div_sub' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    calc ‖cz‖⁻¹ ≤ (1 / (2 * smallPoleInverseRadius S ν))⁻¹ := inv_anti₀ (by positivity) hge
      _ = 2 * smallPoleInverseRadius S ν := by rw [one_div, inv_inv]
  have hhz_sec : -‖hz‖ / 3 ≤ hz.re := by
    have := (poleHelper% small_sector_inv) hcz0 hcz_sec3
    rw [hhz]
    linarith
  have hhz_bin : 8 * (fastCutoff κ.cutoff p : ℝ) * ‖hz‖ ≤ 1 / 4 + 8 * ‖hz‖ := by
    have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
    have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hcut : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
      simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (show 0 ≤ κ.cutoff * (2 : ℝ) ^ p by positivity [κ.cutoff_pos])
      linarith
    have hczl : 3 / 5 * (4096 * κ.cutoff) * ((2 : ℝ) ^ p / 4) / 4 ≤ ‖cz‖ := by
      rw [← hp2]
      linarith
    have hmain : 8 * (κ.cutoff * (2 : ℝ) ^ p) * ‖hz‖ ≤ 1 / 4 := by
      rw [hhzn, ← div_eq_mul_inv, div_le_iff₀ hczpos]
      have hcp := κ.cutoff_pos
      nlinarith
    have h8 : 0 ≤ 8 * ‖hz‖ := by positivity
    nlinarith
  have hbudget8 : 8 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖hz‖ ≤
      (mixedRateDenominator S : ℝ) := by
    have h1 : 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖ ≤ 1 / 2 := by
      calc 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖
          ≤ 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * (2 * smallPoleInverseRadius S ν) := by gcongr
        _ = 2 * mixedRetainedRadius S := by rw [← hsPIReq]; ring
        _ ≤ 1 / 2 := by linarith
    -- The denominator is a positive integer.
    have hD1 : (1 : ℝ) ≤ mixedRateDenominator S := by
      exact_mod_cast I.costs.denominator_positive
    nlinarith
  have hsepZ : (smallPoleLattices S ν).Separated cz (δ / 2) := by
    intro i q
    have h0 := hsep i q
    have hmul : ((smallPoleLattices S ν).multiple i) ≤ Mf := by
      change (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) + 1
      have : i.val < mixedRetainedLatticeBound S ν := i.isLt
      have : (i.val : ℝ) ≤ mixedRetainedLatticeBound S ν := by exact_mod_cast this.le
      linarith
    have hmul0 : 0 ≤ (smallPoleLattices S ν).multiple i := ((smallPoleLattices S ν).multiple_positive i).le
    let Lq : ℂ := (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)
    let mu : ℂ := ((smallPoleLattices S ν).multiple i : ℂ)
    have hdecomp : mu * c - Lq = (mu * cz - Lq) - mu * (cz - c) := by ring
    have htri := norm_sub_le (mu * cz - Lq) (mu * (cz - c))
    rw [← hdecomp] at htri
    have hmn : ‖mu * (cz - c)‖ ≤ δ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
      calc (smallPoleLattices S ν).multiple i * ‖cz - c‖ ≤ Mf * (δ / (16 * Mf)) :=
            mul_le_mul hmul hdC (norm_nonneg _) hMfpos.le
        _ = δ / 16 := by field_simp
        _ ≤ δ / 2 := by linarith
    linarith
  have hinvZ : z.1 Q.inverseSlot ≠ 0 := by rw [hinvEq]; exact hinv0
  have hOrdZ : z.2 ∈ (fastChartData A).ordinaryDomain := by rw [hz2]; exact hOrd
  have hCoefZ : fastCoefficientPoint (fastChartData A) z.2 ∈ smallCoefficientRoom G := by rw [hz2]; exact hCoef
  have hFloorZ : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖ := by rw [hz2]; exact hFloor
  have hfac := (poleHelper% small_factors_ne) g κ z hslotz2 hFloorZ
  refine ⟨?_, hinvZ, hhz_le, hhz_sec, hbudget8, hcz_hi, hsepZ⟩
  refine ⟨hOrdZ, (poleHelper% small_coefficientRoom_sub) hCoefZ, ?_, hfac.1, hfac.2, ?_, hFloorZ⟩
  · intro t; exact lt_of_le_of_lt (hslotz t) (by linarith)
  · intro _
    refine ⟨hinvZ, ?_, ?_, ?_, ⟨δ / 2, by positivity, hsepZ⟩⟩
    · have : 2 * smallPoleInverseRadius S ν < mixedRetainedRadius S := by rw [← hsPIReq]; nlinarith
      linarith
    · linarith
    · have hX : 0 ≤ ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖hz‖ := by positivity
      have hDpos : (0 : ℝ) < mixedRateDenominator S := by
        exact_mod_cast I.costs.denominator_positive
      nlinarith

end SmallPrefixPoleBall
end Hilbert16.MixedLayers
