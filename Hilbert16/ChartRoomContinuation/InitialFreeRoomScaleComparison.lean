import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialFreeSideDisplacement
import Hilbert16.ChartRoomContinuation.InitialRoomBufferPower
import Hilbert16.ChartRoomContinuation.InitialSideComparisonBounds
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The real scale between a free side and the outer room edge -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- At the original side and at a point before the replacement upper
edge, the own real scale stays comparable. The upward height budget
includes the side displacement and the room beyond the corrected side.
Source: `02-flags.tex:581–634,659–697`. -/
theorem initialSetup_scale_comparison_of_side_displacement
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (sign : Bool) (j : Fin m) {u old side t c : ℝ} {n : ℕ} (late : S.S0 < u)
    (constant : 4 ≤ c) (exponent : S.K + 2 ≤ (n : ℝ))
    (oldNonnegative : 0 ≤ old) (oldHeight : |old| ≤ 2 / P.rate j u)
    (oldPhase : th (D sign j) sign j u old ≤ Real.pi / 2)
    (pointNonnegative : 0 ≤ t) (pointHeight : |t| ≤ 2 / P.rate j u)
    (pointPhase : th (D sign j) sign j u t ≤ Real.pi / 2)
    (displacement : |old - side| ≤ 2 / (c * P.rate j u * (1 + P.referenceLog j u) ^ n))
    (upper : t ≤ side + 2 * (2 / (c * P.rate j u * (1 + P.referenceLog j u) ^ n)))
    (buffer : Real.exp (P.referenceLog j u) / (c * (P.referenceLog j u) ^ (S.K + 1)) ≤
      ((D sign j).scale j (atHeight sign u old)).re) :
    ((D sign j).scale j (atHeight sign u old)).re ≤
      (2 * Real.exp 2) * ((D sign j).scale j (atHeight sign u t)).re := by
  let f := P.referenceLog j u
  let Λ := P.rate j u
  let θ := th (D sign j) sign j u
  let ρ := rl (D sign j) sign j u
  let R := 2 / (c * Λ * (1 + f) ^ n)
  let loss := 12 / (c * (1 + f) ^ n)
  have fLarge : 100 ≤ f := (S.reg late).f_ge j
  have fPositive : 0 < f := by linarith only [fLarge]
  have ΛPositive : 0 < Λ := (S.reg late).rate_pos' j
  have cPositive : 0 < c := by linarith only [constant]
  have denPositive : 0 < (1 + f) ^ n := pow_pos (by linarith only [fLarge]) _
  have lossNonnegative : 0 ≤ loss := by dsimp only [loss]; positivity
  have θOld : 0 ≤ θ old := (later_phase (S.reg late) S.hw sign le_rfl oldHeight oldNonnegative).1
  have θPoint : 0 ≤ θ t := (later_phase (S.reg late) S.hw sign le_rfl pointHeight pointNonnegative).1
  have cosineNonnegative : 0 ≤ Real.cos (θ t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [θPoint, Real.pi_pos]) pointPhase
  have cosine : Real.cos (θ old) ≤ Real.cos (θ t) + loss := by
    rcases le_total t old with before | after
    · have phase := (S.th_le_iff late sign le_rfl pointHeight oldHeight).2 before
      exact (Real.cos_le_cos_of_nonneg_of_le_pi θPoint
        (oldPhase.trans (by linarith only [Real.pi_pos])) phase).trans (le_add_of_nonneg_right lossNonnegative)
    · have first : t - old ≤ 3 * R := by
        change |old - side| ≤ R at displacement
        change t ≤ side + 2 * R at upper
        linarith only [(abs_le.mp displacement).1, upper]
      have speed := (th_diff_bounds (S.reg late) S.hw sign le_rfl after oldHeight pointHeight).2
      have phase := (S.th_le_iff late sign le_rfl oldHeight pointHeight).2 after
      have errorPay : 1 + H.error.value u ≤ (2 : ℝ) := by linarith only [S.err_le late]
      have gap : |θ t - θ old| ≤ loss := by
        rw [abs_of_nonneg (sub_nonneg.mpr phase)]
        calc
          _ ≤ (1 + H.error.value u) * Λ * (t - old) := speed
          _ ≤ 2 * Λ * (t - old) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right errorPay ΛPositive.le) (sub_nonneg.mpr after)
          _ ≤ 2 * Λ * (3 * R) := mul_le_mul_of_nonneg_left first (by positivity)
          _ = loss := by
            dsimp only [R, loss]
            field_simp
            norm_num
      linarith only [(abs_le.mp ((Real.abs_cos_sub_cos_le (θ t) (θ old)).trans gap)).1]
  have oldBounds := rl_bounds (S.reg late) S.hw sign le_rfl oldHeight
  have pointBounds := rl_bounds (S.reg late) S.hw sign le_rfl pointHeight
  have relative : Real.exp (ρ old - ρ t) ≤ Real.exp 2 := Real.exp_le_exp.mpr
    (by linarith only [oldBounds.2, pointBounds.1, S.err_le late])
  have expUpper : Real.exp (ρ old) ≤ 2 * Real.exp f := by
    calc
      _ ≤ Real.exp (f + H.error.value u) := Real.exp_le_exp.mpr oldBounds.2
      _ = Real.exp f * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ Real.exp f * (51 / 50) := mul_le_mul_of_nonneg_left (exp_err_le (S.reg late)) (Real.exp_pos _).le
      _ ≤ _ := by linarith only [Real.exp_pos f]
  have absorbed : Real.exp (ρ old) * loss ≤ ((D sign j).scale j (atHeight sign u old)).re / 2 := by
    have budget : 48 * f ^ (S.K + 1) ≤ (1 + f) ^ n := by
      exact (mul_le_mul_of_nonneg_right (by linarith only [fLarge]) (Real.rpow_nonneg fPositive.le _)).trans
        ((by rw [mul_comm] : (1 + f) * f ^ (S.K + 1) = f ^ (S.K + 1) * (1 + f)).le.trans
          (initialRoom_rpow_mul_le_buffer (by linarith only [fLarge]) S.hK2 exponent))
    have rpowPositive := Real.rpow_pos_of_pos fPositive (S.K + 1)
    have lossBound : loss ≤ 1 / (4 * (c * f ^ (S.K + 1))) := by
      dsimp only [loss]
      rw [div_le_div_iff₀ (mul_pos cPositive denPositive) (by positivity), one_mul]
      have := mul_le_mul_of_nonneg_left budget cPositive.le
      linarith
    have pay := mul_le_mul expUpper lossBound lossNonnegative (by positivity)
    have eq : 2 * Real.exp f * (1 / (4 * (c * f ^ (S.K + 1)))) =
        (Real.exp f / (c * f ^ (S.K + 1))) / 2 := by ring
    exact (pay.trans_eq eq).trans (div_le_div_of_nonneg_right buffer (by norm_num))
  simp only [scale_re_eq] at absorbed ⊢
  exact initialSide_scale_comparison_of_cosine_loss cosineNonnegative relative cosine absorbed

#print axioms initialSetup_scale_comparison_of_side_displacement

end Hilbert16.FramePolynomial.ChartRoomAssembly
