import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChartRoomContinuation.InitialLaterGoodContour
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The retained sixth-power buffer in the chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- When all bands on a side use the same chart determination, an owning
outer phase level and the later good contours give the sixth-power
retained buffer throughout the room, including the root wedge.
Source `02-flags.tex:581–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_retained_sixth_power
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) (sign : Bool)
    (same : ∀ j i, D sign j = D sign i)
    {j i : Fin m} (order : j ≤ i) {u t : ℝ} (late : T.S0 < u)
    (lower : -(1 / P.rate j u) ≤ t) (upper : t < T.upr sign j u) :
    P.scale i u / (1 + P.referenceLog i u) ^ 6 ≤ ((D sign j).scale i (atHeight sign u t)).re := by
  let f := P.referenceLog i u
  let L := P.rate i u
  let θ := th (D sign j) sign i u t
  let q := (50 / 49 : ℝ) / (1 + f) ^ 6
  have regime := T.reg late
  have fLarge : 100 ≤ f := regime.f_ge i
  have fPos : 0 < f := by linarith
  have fOne : 1 ≤ 1 + f := by linarith
  have denPos : 0 < (1 + f) ^ 6 := pow_pos (by linarith) _
  have fSq : f ^ 2 ≤ (1 + f) ^ 6 := by
    exact (pow_le_pow_left₀ fPos.le (by linarith : f ≤ 1 + f) 2).trans
      (pow_le_pow_right₀ fOne (by norm_num : (2 : ℕ) ≤ 6))
  have Lpos : 0 < L := regime.rate_pos' i
  have jPos := regime.rate_pos' j
  have broad : |t| ≤ 2 / P.rate j u := by
    rw [abs_le]
    have h := div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) jPos.le
    exact ⟨(neg_le_neg h).trans lower, upper.le.trans (T.lroot_spec sign j 3 late).2.1.le⟩
  have cosine : q ≤ Real.cos θ := by
    by_cases nonnegative : 0 ≤ t
    · have alsoNonnegative := (later_phase regime T.hw sign order broad nonnegative).1
      rcases order.lt_or_eq with earlier | equal
      · have laterWide : |t| ≤ 2 / L :=
          broad.trans (div_le_div_of_nonneg_left (by norm_num) Lpos (regime.rate_le order))
        have belowGood := upper.le.trans (initialSetup_upper_le_later_good T compatible sign earlier late)
        have gBound := T.abs_lroot_le sign i 0 late
        have phaseLe := (T.th_le_iff late sign (le_refl i) laterWide gBound).2 belowGood
        have θLe : θ ≤ th (D sign i) sign i u (T.good sign i u) := by
          change th (D sign j) sign i u t ≤ th (D sign i) sign i u (T.lroot sign i 0 u)
          rw [same j i]
          exact phaseLe
        have gLe : th (D sign i) sign i u (T.good sign i u) ≤ Real.pi := by
          change th (D sign i) sign i u (T.lroot sign i 0 u) ≤ Real.pi
          rw [(T.lroot_spec sign i 0 late).2.2]
          exact Real.arccos_le_pi _
        have goodCos : Real.cos (th (D sign i) sign i u (T.good sign i u)) = T.ε i / L := by
          change Real.cos (th (D sign i) sign i u (T.lroot sign i 0 u)) = _
          rw [(T.lroot_spec sign i 0 late).2.2, Real.cos_arccos
            (by linarith [T.level_pos late i 0]) (by linarith [T.level_le late i 0])]
          rfl
        have comparison := Real.cos_le_cos_of_nonneg_of_le_pi alsoNonnegative gLe θLe
        rw [goodCos] at comparison
        apply le_trans _ comparison
        change (50 / 49 : ℝ) / (1 + f) ^ 6 ≤ T.ε i / L
        rw [div_le_div_iff₀ denPos Lpos]
        have rate : L ≤ T.ε i * f ^ 2 / 2000 := T.rate_le_sq late i
        have power := mul_le_mul_of_nonneg_left fSq (T.ε_pos i).le
        have nonneg : 0 ≤ T.ε i * f ^ 2 := mul_nonneg (T.ε_pos i).le (sq_nonneg f)
        linarith only [rate, power, nonneg]
      · subst i
        have phaseLt := (T.th_lt_iff late sign (le_refl j) broad (T.abs_lroot_le sign j 3 late)).2 upper
        have phaseUpper : θ ≤ Real.arccos (T.level j 3 u) := by
          have root := (T.lroot_spec sign j 3 late).2.2
          exact phaseLt.le.trans root.le
        have comparison :=
          Real.cos_le_cos_of_nonneg_of_le_pi alsoNonnegative (Real.arccos_le_pi _) phaseUpper
        rw [Real.cos_arccos (by linarith [T.level_pos late j 3])
          (by linarith [T.level_le late j 3])] at comparison
        apply le_trans _ comparison
        change (50 / 49 : ℝ) / (1 + f) ^ 6 ≤ 1 / (64 * f ^ (T.K + 1))
        rw [div_le_div_iff₀ denPos (mul_pos (by norm_num) (T.fpow_pos late j))]
        have rpowBound : f ^ (T.K + 1) ≤ f ^ (5 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          linarith [T.hK4]
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at rpowBound
        have rpowBound' := rpowBound.trans
          (pow_le_pow_left₀ fPos.le (by linarith : f ≤ 1 + f) 5)
        calc
          _ ≤ ((50 / 49 : ℝ) * 64) * (1 + f) ^ 5 := by
            nlinarith only [mul_le_mul_of_nonneg_left rpowBound' (by norm_num : 0 ≤ (50 / 49 : ℝ) * 64)]
          _ ≤ (1 + f) * (1 + f) ^ 5 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
          _ = _ := by ring
    · have negative := lt_of_not_ge nonnegative
      have height : |t| ≤ 1 / P.rate j u := by
        rw [abs_of_neg negative]
        linarith only [lower]
      have laterHeight : |t| * L ≤ 1 :=
        (mul_le_mul_of_nonneg_left (regime.rate_le order) (abs_nonneg t)).trans
          ((le_div_iff₀ jPos).mp height)
      have small := th_close H sign order (T.start_lt late) (in_range regime T.hw broad)
      have err : H.error.value u * |t| * L ≤ 1 / 100 := by
        rw [mul_assoc]
        exact (mul_le_of_le_one_right (H.error.nonnegative u) laterHeight).trans (T.err_le late)
      have phase : |θ| ≤ 101 / 100 := by
        calc
          _ = |(θ - t * L) + t * L| := by rw [sub_add_cancel]
          _ ≤ |θ - t * L| + |t * L| := abs_add_le _ _
          _ ≤ 1 / 100 + 1 := by
            rw [abs_mul, abs_of_pos Lpos]
            exact add_le_add (small.trans err) laterHeight
          _ = _ := by norm_num
      have cosLarge := Setup.cos_ge_of_abs_le phase (by norm_num : (101 / 100 : ℝ) ≤ 2)
      have qSmall : q ≤ 1 / 3 := by
        change (50 / 49 : ℝ) / (1 + f) ^ 6 ≤ 1 / 3
        rw [div_le_iff₀ denPos]
        have four : (4 : ℝ) ≤ f ^ 2 := by
          have bound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ f) 2
          norm_num at bound
          exact bound
        linarith only [fSq, four]
      exact qSmall.trans (by linarith only [cosLarge])
  have realPart := (rl_bounds regime T.hw sign order broad).1
  have exponential : Real.exp f * (49 / 50) ≤ Real.exp (rl (D sign j) sign i u t) := by
    calc
      _ ≤ Real.exp f * Real.exp (-H.error.value u) :=
        mul_le_mul_of_nonneg_left (exp_neg_err_ge regime) (Real.exp_pos _).le
      _ = Real.exp (f - H.error.value u) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr realPart
  rw [FreePath.scale, scale_re_eq]
  change Real.exp f / (1 + f) ^ 6 ≤ Real.exp (rl (D sign j) sign i u t) * Real.cos θ
  calc
    _ = (Real.exp f * (49 / 50)) * q := by dsimp only [q]; ring
    _ ≤ _ := mul_le_mul exponential cosine (by dsimp only [q]; positivity) (Real.exp_pos _).le

#print axioms initialSetup_retained_sixth_power

end Hilbert16.FramePolynomial.ChartRoomAssembly
