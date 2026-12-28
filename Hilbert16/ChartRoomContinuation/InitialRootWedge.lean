import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Side
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The short wedge across the real ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- In the short wedge of absolute height at most the reciprocal of the
own rate, retained real parts have their polynomial buffers and the side
barrier is positive. For the root band the estimate also applies across
the real ray. Source: `02-flags.tex:581–630`, `03-separation.tex:115–120`. -/
theorem initialBand_unit_height_buffer
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u t : ℝ} (late : T.S0 < u) (height : |t| ≤ 1 / P.rate j u) :
    (∀ i, j ≤ i →
      P.scale i u / (1 + P.referenceLog i u) ^ 8 ≤ ((D sign j).scale i (atHeight sign u t)).re) ∧
    0 < ((D sign j).barrier j T.w T.K (atHeight sign u t)).re ∧
    T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i (atHeight sign u t)).re) +
      P.scale j u / (T.Cg * Real.rpow (P.referenceLog j u) (T.K + 1)) ≤
        ((D sign j).scale j (atHeight sign u t)).re := by
  have regime := T.reg late
  have rate := regime.rate_pos' j
  have broad : |t| ≤ 2 / P.rate j u :=
    height.trans (div_le_div_of_nonneg_right (by norm_num) rate.le)
  have ownHeight : |t| * P.rate j u ≤ 1 := (le_div_iff₀ rate).mp height
  have phase (i : Fin m) (ji : j ≤ i) : |th (D sign j) sign i u t| ≤ 101 / 100 := by
    have laterHeight : |t| * P.rate i u ≤ 1 :=
      (mul_le_mul_of_nonneg_left (regime.rate_le ji) (abs_nonneg t)).trans ownHeight
    have small := th_close H sign ji (T.start_lt late) (in_range regime T.hw broad)
    have errorBound : H.error.value u * |t| * P.rate i u ≤ 1 / 100 := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_right (H.error.nonnegative u) laterHeight).trans (T.err_le late)
    calc
      _ = |(th (D sign j) sign i u t - t * P.rate i u) + t * P.rate i u| := by rw [sub_add_cancel]
      _ ≤ |th (D sign j) sign i u t - t * P.rate i u| + |t * P.rate i u| := abs_add_le _ _
      _ ≤ 1 / 100 + 1 := by
        rw [abs_mul, abs_of_pos (regime.rate_pos' i)]
        exact add_le_add (small.trans errorBound) laterHeight
      _ = _ := by norm_num
  have cosine (i : Fin m) (ji : j ≤ i) : 1 / 3 ≤ Real.cos (th (D sign j) sign i u t) := by
    have bound := Setup.cos_ge_of_abs_le (phase i ji) (by norm_num)
    linarith
  have retained (i : Fin m) (ji : j ≤ i) :
      P.scale i u / (1 + P.referenceLog i u) ^ 8 ≤ ((D sign j).scale i (atHeight sign u t)).re := by
    have reference := regime.f_ge i
    have power : (4 : ℝ) ≤ (1 + P.referenceLog i u) ^ 8 := by
      have lower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith : 2 ≤ 1 + P.referenceLog i u) 8
      norm_num at lower
      linarith
    have realPart := (rl_bounds regime T.hw sign ji broad).1
    have exponential : Real.exp (P.referenceLog i u) * (49 / 50) ≤ Real.exp (rl (D sign j) sign i u t) := by
      calc
        _ ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge regime) (Real.exp_pos _).le
        _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr realPart
    rw [FreePath.scale, scale_re_eq]
    calc
      _ ≤ Real.exp (P.referenceLog i u) / 4 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) power
      _ ≤ (Real.exp (P.referenceLog i u) * (49 / 50)) * (1 / 3) := by
        linarith [Real.exp_pos (P.referenceLog i u)]
      _ ≤ _ := mul_le_mul exponential (cosine i ji) (by norm_num) (Real.exp_pos _).le
  have beforeGood : T.ε j / (2 * P.rate j u) ≤ Real.cos (th (D sign j) sign j u t) := by
    apply le_trans _ (cosine j le_rfl)
    apply (div_le_iff₀ (mul_pos (by norm_num) rate)).mpr
    linarith [T.join_le_rate late j j, rate]
  have inward := barrier_re_pos regime T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2
    T.hεmin sign j T.hK2 broad beforeGood
  have phaseInside : |th (D sign j) sign j u t| ≤ Real.pi / 2 :=
    (phase j le_rfl).trans (by linarith [Real.pi_gt_three])
  have buffer := buffer_of_barrier_nonneg regime T.hw sign j T.hK2 T.hK4 broad phaseInside inward.le
  have powerPositive : 0 < Real.rpow (P.referenceLog j u) (T.K + 1) :=
    Real.rpow_pos_of_pos (by linarith [regime.f_ge j]) _
  have decrease :
      P.scale j u / (T.Cg * Real.rpow (P.referenceLog j u) (T.K + 1)) ≤
        Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (T.K + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos (by norm_num) powerPositive)
      (mul_le_mul_of_nonneg_right (by linarith [T.Cg_ge.1]) powerPositive.le)
  exact ⟨retained, inward, (add_le_add_right decrease _).trans buffer⟩

#print axioms initialBand_unit_height_buffer

end Hilbert16.FramePolynomial.ChartRoomAssembly
