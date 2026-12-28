import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.SideBarrierSlope
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The initial chart's outer edge at a matched sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- A small negative barrier value can move a sample past the side only by
the size of that deficit divided by the uniform vertical speed of the
barrier. Source `02-flags.tex:602–619` and `04-calculus.tex:795–812`. -/
theorem initialSetup_height_lt_side_add_of_barrier
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u v e radius : ℝ} (late : T.S0 < u)
    (height : |v| ≤ 2 / P.rate j u)
    (phase : th (D sign j) sign j u v ≤ Real.pi / 2)
    (barrier : -e ≤ ((D sign j).barrier j T.w T.K (atHeight sign u v)).re)
    (radiusPositive : 0 < radius)
    (budget : e < (9 / 10) * (Real.exp (P.referenceLog j u) * P.rate j u) * radius) :
    v < T.side sign j u + radius := by
  let s := T.side sign j u
  let a := T.lroot sign j 1 u
  let θ := th (D sign j) sign j u
  let f := fun t => ((D sign j).barrier j T.w T.K (atHeight sign u t)).re
  let X := Real.exp (P.referenceLog j u) * P.rate j u
  change v < s + radius
  by_cases order : s < v
  · have hs : a < s := (T.side_spec sign j late).1
    have ha := T.lroot_spec sign j 1 late
    have sidePos : 0 < s := ha.1.trans hs
    have aPhase : 0 < θ a := by
      change 0 < th (D sign j) sign j u (T.lroot sign j 1 u)
      rw [ha.2.2]
      exact (Real.arccos_pos.2 (lt_of_le_of_lt (T.level_le late j 1) (by norm_num)))
    have aCos : Real.cos (θ a) = T.ε j / (2 * P.rate j u) := by
      change Real.cos (th (D sign j) sign j u (T.lroot sign j 1 u)) = _
      rw [ha.2.2, Real.cos_arccos (by linarith [T.level_pos late j 1])
        (by linarith [T.level_le late j 1])]
      rfl
    have speed (t : ℝ) (ht : t ∈ Icc s v) :
        ∃ d, HasDerivAt f d t ∧ d ≤ -(9 / 10) * X := by
      have tNonneg : 0 ≤ t := sidePos.le.trans ht.1
      have tHeight : |t| ≤ 2 / P.rate j u := by
        rw [abs_of_nonneg tNonneg]
        exact ht.2.trans ((le_abs_self v).trans height)
      have lo : θ a ≤ θ t :=
        (T.th_le_iff late sign le_rfl (T.abs_lroot_le sign j 1 late) tHeight).2
          (hs.le.trans ht.1)
      have hi : θ t ≤ Real.pi / 2 :=
        ((T.th_le_iff late sign le_rfl tHeight height).2 ht.2).trans phase
      have cosUpper : Real.cos (θ t) ≤ T.ε j / (2 * P.rate j u) := by
        rw [← aCos]
        exact Real.strictAntiOn_cos.antitoneOn ⟨aPhase.le, lo.trans (hi.trans (by linarith [Real.pi_pos]))⟩
          ⟨aPhase.le.trans lo, hi.trans (by linarith [Real.pi_pos])⟩ lo
      exact barrier_deriv_le_neg_scale_rate (T.reg late) T.hC T.hP T.hw T.hwt
        (T.hε j).2 T.hεh (T.ε_pos j).le sign j T.hK2 T.hK4 tHeight tNonneg hi cosUpper
    obtain ⟨x, hx, slope⟩ := exists_deriv_eq_slope f order
      (fun t ht => by
        obtain ⟨_, derivative, _⟩ := speed t ht
        exact derivative.continuousAt.continuousWithinAt)
      (fun t ht => by
        obtain ⟨_, derivative, _⟩ := speed t (Ioo_subset_Icc_self ht)
        exact derivative.differentiableAt.differentiableWithinAt)
    obtain ⟨d, derivative, bound⟩ := speed x (Ioo_subset_Icc_self hx)
    rw [derivative.deriv] at slope
    have valueDiff : f v - f s = d * (v - s) :=
      ((eq_div_iff (sub_ne_zero.mpr order.ne')).mp slope).symm
    have sideValue : f s = 0 := (T.side_spec sign j late).2.2
    have fLower : -e ≤ f v := barrier
    have product := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr order.le)
    have gapPay : (9 / 10) * X * (v - s) ≤ e := by
      rw [sideValue, sub_zero] at valueDiff
      nlinarith only [valueDiff, product, fLower]
    have Xpos : 0 < X := mul_pos (Real.exp_pos _) ((T.reg late).rate_pos' j)
    have coefficient : 0 < (9 / 10) * X := by positivity
    have gap : v - s < radius := lt_of_mul_lt_mul_left (gapPay.trans_lt budget) coefficient.le
    linarith only [gap]
  · linarith only [le_of_not_gt order, radiusPositive]

/-- The canonical side width supplies one choice of radius for the
barrier-deficit estimate. Source `02-flags.tex:602–619` and `04-calculus.tex:795–812`. -/
theorem initialSetup_height_lt_side_add_width_of_barrier
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u v e : ℝ} (late : T.S0 < u)
    (height : |v| ≤ 2 / P.rate j u)
    (phase : th (D sign j) sign j u v ≤ Real.pi / 2)
    (barrier : -e ≤ ((D sign j).barrier j T.w T.K (atHeight sign u v)).re)
    (budget : e < (9 / 10) * (Real.exp (P.referenceLog j u) * P.rate j u) * T.sw j u) :
    v < T.side sign j u + T.sw j u := by
  exact initialSetup_height_lt_side_add_of_barrier T sign j late height phase barrier (T.sw_pos j late) budget

#print axioms initialSetup_height_lt_side_add_of_barrier
#print axioms initialSetup_height_lt_side_add_width_of_barrier

end Hilbert16.FramePolynomial.ChartRoomAssembly
