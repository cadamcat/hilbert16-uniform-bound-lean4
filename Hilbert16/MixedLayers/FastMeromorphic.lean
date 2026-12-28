import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastMeroConstant
import Hilbert16.MixedLayers.FastMeroFibers
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomAssembly
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormSummable
/-!
# Polynomial pole bounds of the fast-damping charts

On the pole-free domain the input constant and the output fibers are
summable with the room amplitude, with bounds polynomial in the scalar and in
the reciprocal pole margin, uniformly in the cutoff. With the explicit room
this gives the common room of all fast-damping charts.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/-- A room whose amplitude ratio is below the room ratio has polynomial pole
bounds. Source: `08-mixed.tex:878–917,1000–1070`. -/
theorem fastChartRoom_meromorphic (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    (hq : 2 * R.amplitude / S.profileRadius ≤ roomQ (mixedRoomData S)) : R.Meromorphic := by
  intro M hM
  have hA := R.amplitude_positive
  have hRp := S.profileRadius_positive
  set w : ℝ≥0 := R.amplitude.toNNReal with hw
  set q : ℝ≥0 := (2 * R.amplitude / S.profileRadius).toNNReal with hqdef
  have hwr : (w : ℝ) = R.amplitude := Real.coe_toNNReal _ hA.le
  have hwq : (q : ℝ) = 2 * w / S.profileRadius := by
    rw [hqdef, Real.coe_toNNReal _ (by positivity), hwr]
  have hqQ : q ≤ roomQ (mixedRoomData S) := Real.toNNReal_le_iff_le_coe.mpr hq
  refine ⟨(fiberBase S M : ℝ) ^ fiberExponent M, fiberExponent M,
    pow_pos (lt_of_lt_of_le (by norm_num) (two_le_fiberBase S M)) _,
    fun N hN x δ hx hδ hδ1 hmargin => ?_⟩
  have hxb := mixedFastChartDomain_subset_base S N M _ hx
  set U : ℝ≥0 := fiberBase S M * δ⁻¹.toNNReal with hU
  have hδinv : 1 ≤ δ⁻¹.toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    exact one_le_inv₀ hδ |>.mpr hδ1
  have hU1 : 1 ≤ U := by
    calc (1 : ℝ≥0) = 1 * 1 := (mul_one 1).symm
      _ ≤ U := mul_le_mul' (le_trans (by norm_num) (two_le_fiberBase S M)) hδinv
  have hpoly : ((U ^ fiberExponent M : ℝ≥0) : ℝ) ≤
      (fiberBase S M : ℝ) ^ fiberExponent M * (1 + ‖x.1‖ + δ⁻¹) ^ fiberExponent M := by
    rw [hU, mul_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow,
      Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    gcongr
    have := norm_nonneg x.1
    linarith
  have hUe : U ≤ U ^ fiberExponent M :=
    le_self_pow₀ hU1 (by have := one_le_fiberExponent M; omega)
  -- the input constant
  have hC := snorm_fastConstant_le h R hM hx hδ hmargin hwq hqQ
  have hC' : 32 * roomGraphTarget (mixedRoomData S) * δ⁻¹.toNNReal ≤ U ^ fiberExponent M := by
    refine le_trans (mul_le_mul' ?_ le_rfl) hUe
    calc 32 * roomGraphTarget (mixedRoomData S) ≤ 128 * roomGraphTarget (mixedRoomData S) := by
          gcongr; norm_num
      _ ≤ fiberBase S M := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hs1, hs2⟩ := summable_of_snorm_le (T := rightSet S N) (w := w)
    (a := fun μ => rightTrunc S N (fastConstant S) μ x) (C := U ^ fiberExponent M)
    (fun μ hμ => by rw [rightTrunc_of_not_lt hμ]) (hC.trans (by exact_mod_cast hC'))
  rw [hwr] at hs1 hs2
  refine ⟨hs1, hs2.trans hpoly, fun m hm1 hmM => ?_⟩
  -- the fibers
  have hF := snorm_chartFiber_poly h R hN hx hδ hδ1 hmargin hwq hqQ m hm1 hmM
  have hF' : U ^ fiberExponent m ≤ U ^ fiberExponent M :=
    pow_le_pow_right₀ hU1 (fiberExponent_mono hmM)
  obtain ⟨hf1, hf2⟩ := summable_of_snorm_le (T := leftSet S N) (w := w)
    (a := fun μ => leftTrunc S N (fastFiber S m) μ x) (C := U ^ fiberExponent M)
    (fun μ hμ => by rw [leftTrunc_of_not_lt hμ]) (hF.trans (by exact_mod_cast hF'))
  rw [hwr] at hf1 hf2
  exact ⟨hf1, hf2.trans hpoly⟩


/-- One common room: the absolute coefficient norms of the graph and input
contractions and of the detuning are uniformly small, with polynomial pole
losses for the input constant and the fibers. The room is explicit: bounded
below by a positive function of the room data.
Source: `08-mixed.tex:54–64,800–917,1000–1070,1391–1423`. -/
theorem exists_fastChartRoom : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, S.damped = true → ∃ R : FastChartRoom S, R.Meromorphic ∧
      κ (mixedRoomData S) ≤ R.amplitude ∧ κ (mixedRoomData S) ≤ R.stateRadius ∧
        κ (mixedRoomData S) ≤ R.parameterRadius := by
  refine ⟨roomKappa, roomKappa_pos, fun S h => ⟨fastRoom S h, ?_, ?_, ?_, ?_⟩⟩
  · apply fastChartRoom_meromorphic S h
    change 2 * roomAmplitude (mixedRoomData S) / S.profileRadius ≤ _
    rw [roomAmplitude_eq]
    have := S.profileRadius_positive
    have hq := NNReal.coe_nonneg (roomQ (mixedRoomData S))
    rw [div_le_iff₀ this]
    nlinarith [mul_nonneg hq this.le]
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

end Hilbert16.MixedLayers
