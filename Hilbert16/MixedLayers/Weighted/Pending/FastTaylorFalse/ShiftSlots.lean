import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A clock component is at most the product norm of the clock pair. -/
private lemma fastClockShift_norm_le (v : ℂ × ℂ) (c : Fin 2) : ‖fastClockShift v c‖ ≤ ‖v‖ := by
  by_cases hc : c = 0
  · have hv1 : fastClockShift v c = v.1 := by
      rw [fastClockShift, hc]
      simp
    rw [hv1]
    exact norm_fst_le v
  · have hv2 : fastClockShift v c = v.2 := by
      rw [fastClockShift]
      simp [hc]
    rw [hv2]
    exact norm_snd_le v

/-- Clock shifts move the slot vector by at most `(5 + 2*(|fastChargeWeight ν| + |ω|)) * ‖v‖`
when `‖z‖ ≤ 1` and both exponential arguments have norm at most one. -/
private lemma fastSlotShift_motion_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ‖z‖ ≤ 1)
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ (1 + |fastChargeWeight ν| + |ω|)⁻¹) :
    ‖fastSlotShift g ω ν v z - z‖ ≤
      (5 + 2 * (|fastChargeWeight ν| + |ω|)) * ‖v‖ := by
  let L : ℝ := 5 + 2 * (|fastChargeWeight ν| + |ω|)
  let B : ℝ := 1 + |fastChargeWeight ν| + |ω|
  have hL0 : 0 ≤ L := by
    change 0 ≤ 5 + 2 * (|fastChargeWeight ν| + |ω|)
    positivity
  have hBpos : 0 < B := by
    change 0 < 1 + |fastChargeWeight ν| + |ω|
    positivity
  have hBv : B * ‖v‖ ≤ 1 := by
    calc B * ‖v‖ ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hv hBpos.le
      _ = 1 := mul_inv_cancel₀ hBpos.ne'
  have hAt {s : FastSlot m} (hs : s.Valid g) : ‖fastSlotAt g z s hs‖ ≤ 1 := by
    unfold fastSlotAt
    exact (norm_le_pi_norm z _).trans hz
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL0 (norm_nonneg v))]
  intro t
  have hmul_bound (c : ℝ) (u : ℂ) (hu : ‖u‖ ≤ ‖v‖)
      (hc : |c| ≤ |fastChargeWeight ν| + |ω|) :
      ‖z t * Complex.exp (-(c : ℂ) * u) - z t‖ ≤ L * ‖v‖ := by
    have harg_eq : ‖-(c : ℂ) * u‖ = |c| * ‖u‖ := by
      calc ‖-(c : ℂ) * u‖ = ‖-(c : ℂ)‖ * ‖u‖ := by rw [norm_mul]
        _ = ‖(c : ℂ)‖ * ‖u‖ := by rw [norm_neg]
        _ = ‖c‖ * ‖u‖ := by rw [Complex.norm_real]
        _ = |c| * ‖u‖ := by rw [Real.norm_eq_abs]
    have harg1 : ‖-(c : ℂ) * u‖ ≤ 1 := by
      rw [harg_eq]
      have h1 : |c| * ‖u‖ ≤ |c| * ‖v‖ := mul_le_mul_of_nonneg_left hu (abs_nonneg c)
      have h2 : |c| * ‖v‖ ≤ (|fastChargeWeight ν| + |ω|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg v)
      have h3 : (|fastChargeWeight ν| + |ω|) * ‖v‖ ≤ B * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        change |fastChargeWeight ν| + |ω| ≤ 1 + |fastChargeWeight ν| + |ω|
        nlinarith [abs_nonneg (fastChargeWeight ν), abs_nonneg ω]
      exact (h1.trans h2).trans (h3.trans hBv)
    have hexp : ‖Complex.exp (-(c : ℂ) * u) - 1‖ ≤ 2 * ‖-(c : ℂ) * u‖ :=
      Complex.norm_exp_sub_one_le harg1
    have hdiff : z t * Complex.exp (-(c : ℂ) * u) - z t =
        z t * (Complex.exp (-(c : ℂ) * u) - 1) := by ring
    rw [hdiff, norm_mul]
    have hstep : ‖z t‖ * ‖Complex.exp (-(c : ℂ) * u) - 1‖ ≤ (2 * |c|) * ‖v‖ := by
      calc ‖z t‖ * ‖Complex.exp (-(c : ℂ) * u) - 1‖
          ≤ 1 * (2 * ‖-(c : ℂ) * u‖) := by
            apply mul_le_mul ((norm_le_pi_norm z t).trans hz) hexp (norm_nonneg _) zero_le_one
        _ = 2 * (|c| * ‖u‖) := by rw [harg_eq]; ring
        _ ≤ 2 * (|c| * ‖v‖) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_left hu (abs_nonneg c)
        _ = (2 * |c|) * ‖v‖ := by ring
    calc ‖z t‖ * ‖Complex.exp (-(c : ℂ) * u) - 1‖ ≤ (2 * |c|) * ‖v‖ := hstep
      _ ≤ L * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        change 2 * |c| ≤ 5 + 2 * (|fastChargeWeight ν| + |ω|)
        nlinarith [hc, abs_nonneg (fastChargeWeight ν), abs_nonneg ω]
  have hord_bound (u D : ℂ) (hu : ‖u‖ ≤ ‖v‖) (hD : ‖D‖ ≤ 1) :
      ‖(z t + u * D) * Complex.exp (-(ω : ℂ) * u) - z t‖ ≤ L * ‖v‖ := by
    let arg : ℂ := -(ω : ℂ) * u
    change ‖(z t + u * D) * Complex.exp arg - z t‖ ≤ L * ‖v‖
    have harg_eq : ‖arg‖ = |ω| * ‖u‖ := by
      change ‖-(ω : ℂ) * u‖ = |ω| * ‖u‖
      calc ‖-(ω : ℂ) * u‖ = ‖-(ω : ℂ)‖ * ‖u‖ := by rw [norm_mul]
        _ = ‖(ω : ℂ)‖ * ‖u‖ := by rw [norm_neg]
        _ = ‖ω‖ * ‖u‖ := by rw [Complex.norm_real]
        _ = |ω| * ‖u‖ := by rw [Real.norm_eq_abs]
    have harg1 : ‖arg‖ ≤ 1 := by
      rw [harg_eq]
      have h1 : |ω| * ‖u‖ ≤ |ω| * ‖v‖ := mul_le_mul_of_nonneg_left hu (abs_nonneg ω)
      have h2 : |ω| * ‖v‖ ≤ B * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        change |ω| ≤ 1 + |fastChargeWeight ν| + |ω|
        nlinarith [abs_nonneg (fastChargeWeight ν)]
      exact (h1.trans h2).trans hBv
    have hexp_sub : ‖Complex.exp arg - 1‖ ≤ 2 * ‖arg‖ := Complex.norm_exp_sub_one_le harg1
    have hexp_norm : ‖Complex.exp arg‖ ≤ 3 := by
      have hsum : Complex.exp arg = (Complex.exp arg - 1) + 1 := by ring
      calc ‖Complex.exp arg‖ = ‖(Complex.exp arg - 1) + 1‖ := congrArg norm hsum
        _ ≤ ‖Complex.exp arg - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖Complex.exp arg - 1‖ + 1 := by rw [norm_one]
        _ ≤ 2 * ‖arg‖ + 1 := add_le_add_left hexp_sub 1
        _ ≤ 2 * 1 + 1 :=
          add_le_add_left (mul_le_mul_of_nonneg_left harg1 (by norm_num : (0 : ℝ) ≤ 2)) 1
        _ = 3 := by norm_num
    have hsplit : (z t + u * D) * Complex.exp arg - z t =
        z t * (Complex.exp arg - 1) + u * D * Complex.exp arg := by ring
    have ht1 : ‖z t * (Complex.exp arg - 1)‖ ≤ 2 * ‖arg‖ := by
      rw [norm_mul]
      calc ‖z t‖ * ‖Complex.exp arg - 1‖
          ≤ 1 * (2 * ‖arg‖) := by
            apply mul_le_mul ((norm_le_pi_norm z t).trans hz) hexp_sub (norm_nonneg _) zero_le_one
        _ = 2 * ‖arg‖ := by ring
    have ht2 : ‖u * D * Complex.exp arg‖ ≤ 3 * ‖v‖ := by
      rw [norm_mul, norm_mul]
      calc ‖u‖ * ‖D‖ * ‖Complex.exp arg‖
          ≤ (‖v‖ * 1) * 3 := by
            apply mul_le_mul
            · apply mul_le_mul hu hD (norm_nonneg _) (norm_nonneg v)
            · exact hexp_norm
            · exact norm_nonneg _
            · exact mul_nonneg (norm_nonneg v) zero_le_one
        _ = 3 * ‖v‖ := by ring
    have hrest : 2 * ‖arg‖ + 3 * ‖v‖ ≤ L * ‖v‖ := by
      have harg_v : ‖arg‖ ≤ |ω| * ‖v‖ := by
        rw [harg_eq]
        exact mul_le_mul_of_nonneg_left hu (abs_nonneg ω)
      have hleft : 2 * ‖arg‖ ≤ (2 * |ω|) * ‖v‖ := by
        calc 2 * ‖arg‖ ≤ 2 * (|ω| * ‖v‖) :=
            mul_le_mul_of_nonneg_left harg_v (by norm_num : (0 : ℝ) ≤ 2)
          _ = (2 * |ω|) * ‖v‖ := by ring
      calc 2 * ‖arg‖ + 3 * ‖v‖ ≤ (2 * |ω|) * ‖v‖ + 3 * ‖v‖ := add_le_add_left hleft (3 * ‖v‖)
        _ = (2 * |ω| + 3) * ‖v‖ := by ring
        _ ≤ L * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
          change 2 * |ω| + 3 ≤ 5 + 2 * (|fastChargeWeight ν| + |ω|)
          nlinarith [abs_nonneg (fastChargeWeight ν)]
    calc ‖(z t + u * D) * Complex.exp arg - z t‖
        = ‖z t * (Complex.exp arg - 1) + u * D * Complex.exp arg‖ := by rw [hsplit]
      _ ≤ ‖z t * (Complex.exp arg - 1)‖ + ‖u * D * Complex.exp arg‖ := norm_add_le _ _
      _ ≤ 2 * ‖arg‖ + 3 * ‖v‖ := add_le_add ht1 ht2
      _ ≤ L * ‖v‖ := hrest
  have htheta_bound (c : Fin 2) (lead : ℂ) (hlead : ‖lead‖ ≤ 1) :
      ‖z t + fastClockShift v c * lead - z t‖ ≤ L * ‖v‖ := by
    have hdiff : z t + fastClockShift v c * lead - z t = fastClockShift v c * lead := by ring
    rw [hdiff, norm_mul]
    calc ‖fastClockShift v c‖ * ‖lead‖ ≤ ‖v‖ * 1 := by
          apply mul_le_mul (fastClockShift_norm_le v c) hlead (norm_nonneg _) (norm_nonneg v)
      _ = ‖v‖ := by ring
      _ ≤ L * ‖v‖ := by
        apply le_mul_of_one_le_left (norm_nonneg v)
        change (1 : ℝ) ≤ 5 + 2 * (|fastChargeWeight ν| + |ω|)
        nlinarith [abs_nonneg (fastChargeWeight ν), abs_nonneg ω]
  have hfixed : ‖z t - z t‖ ≤ L * ‖v‖ := by
    rw [sub_self, norm_zero]
    exact mul_nonneg hL0 (norm_nonneg v)
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hmul_bound (fastChargeWeight ν) (fastClockShift v 1) (fastClockShift_norm_le v 1)
      (by nlinarith [abs_nonneg ω])
  | shift =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hmul_bound ω (fastClockShift v (otherMixedClock 1))
      (fastClockShift_norm_le v (otherMixedClock 1))
      (by nlinarith [abs_nonneg (fastChargeWeight ν)])
  | shiftNode _ =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hmul_bound ω (fastClockShift v (otherMixedClock 1))
      (fastClockShift_norm_le v (otherMixedClock 1))
      (by nlinarith [abs_nonneg (fastChargeWeight ν)])
  | shiftOrdinary =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hord_bound (fastClockShift v (otherMixedClock 1)) (fastSlotAt g z .shift trivial)
      (fastClockShift_norm_le v (otherMixedClock 1)) (hAt (s := .shift) trivial)
  | thetaOrdinary c =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact htheta_bound c (fastSlotAt g z (.leadInverse c) trivial)
      (hAt (s := .leadInverse c) trivial)
  | inverse =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hfixed
  | thetaNode _ _ =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hfixed
  | leadInverse _ =>
    rw [Pi.sub_apply]
    unfold fastSlotShift
    rw [hs]
    exact hfixed

/-- Simultaneous small-argument and clock perturbations stay in the doubled slot box.
Write `L = 5 + 2*(|fastChargeWeight ν|+|fastOmega S|)`. The radius bound gives
`(1+L)*r ≤ κ.slot/4`, hence `‖z‖ ≤ 7*κ.slot/4 < 1`. Apply `fastTaylorFalse_shift_motion`,
add `‖z-y‖ ≤ r`, and bound each coordinate of the resulting difference by its sup norm.
The inverse coordinate is fixed by the definition of `fastSlotShift`.
Source: `08-mixed.tex:105–127,1130–1135`. -/
theorem fastTaylorFalse_shifted_slots {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν r : ℝ) (hr : 0 ≤ r)
    (hrslot : r ≤ κ.slot / (4 * (1 + (5 + 2 * (|fastChargeWeight ν| + |(fastOmega S : ℝ)|)))) )
    (hrclock : r ≤ (1 + |fastChargeWeight ν| + |(fastOmega S : ℝ)|)⁻¹)
    (y z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hy : ∀ t, ‖y t‖ ≤ 3 / 2 * κ.slot) (hz : ‖z - y‖ ≤ r)
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ r) :
    ‖fastSlotShift g (fastOmega S : ℝ) ν v z - y‖ ≤
        (1 + (5 + 2 * (|fastChargeWeight ν| + |(fastOmega S : ℝ)|))) * r ∧
      (∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v z t‖ < 2 * κ.slot) ∧
      fastSlotShift g (fastOmega S : ℝ) ν v z (fastPoleRatio g (fastExtension D)).inverseSlot =
        z (fastPoleRatio g (fastExtension D)).inverseSlot := by
  let ω : ℝ := (fastOmega S : ℝ)
  let L : ℝ := 5 + 2 * (|fastChargeWeight ν| + |ω|)
  have hL0 : 0 ≤ L := by
    change 0 ≤ 5 + 2 * (|fastChargeWeight ν| + |ω|)
    positivity
  have h1L : 0 < 1 + L := by linarith
  have _ : 0 ≤ (1 + L) * r := mul_nonneg h1L.le hr
  have hr4 : r ≤ κ.slot / 4 := by
    have hge : 4 ≤ 4 * (1 + L) := by nlinarith
    have hdiv : κ.slot / (4 * (1 + L)) ≤ κ.slot / 4 :=
      div_le_div_of_nonneg_left κ.slot_pos.le (by norm_num : (0 : ℝ) < 4) hge
    exact hrslot.trans hdiv
  have hslot4 : (1 + L) * r ≤ κ.slot / 4 := by
    calc (1 + L) * r ≤ (1 + L) * (κ.slot / (4 * (1 + L))) :=
        mul_le_mul_of_nonneg_left hrslot h1L.le
      _ = (1 + L) * κ.slot / (4 * (1 + L)) := by rw [mul_div_assoc']
      _ = (1 + L) * κ.slot / ((1 + L) * 4) := by rw [mul_comm 4 (1 + L)]
      _ = κ.slot / 4 := by rw [mul_div_mul_left _ _ h1L.ne']
  have hz_le : ‖z‖ ≤ (7 / 4) * κ.slot := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 4) κ.slot_pos.le)]
    intro t
    have hsub : ‖z t - y t‖ ≤ r := by
      rw [← Pi.sub_apply]
      exact (norm_le_pi_norm (z - y) t).trans hz
    have hrestore : z t = (z t - y t) + y t := by ring
    calc ‖z t‖ = ‖(z t - y t) + y t‖ := congrArg norm hrestore
      _ ≤ ‖z t - y t‖ + ‖y t‖ := norm_add_le _ _
      _ ≤ r + (3 / 2) * κ.slot := add_le_add hsub (hy t)
      _ ≤ κ.slot / 4 + (3 / 2) * κ.slot := add_le_add_left hr4 ((3 / 2) * κ.slot)
      _ = (7 / 4) * κ.slot := by ring
  have hz1 : ‖z‖ ≤ 1 := by
    calc ‖z‖ ≤ (7 / 4) * κ.slot := hz_le
      _ ≤ (7 / 4) * (1 / 16) :=
        mul_le_mul_of_nonneg_left κ.slot_le (by norm_num : (0 : ℝ) ≤ 7 / 4)
      _ ≤ 1 := by norm_num
  have hmotion := fastSlotShift_motion_bound g ω ν z hz1 v (hv.trans hrclock)
  have hEq : fastSlotShift g ω ν v z - y =
      (fastSlotShift g ω ν v z - z) + (z - y) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsplit : ‖fastSlotShift g ω ν v z - y‖ ≤
      ‖fastSlotShift g ω ν v z - z‖ + ‖z - y‖ := by
    rw [hEq]
    exact norm_add_le _ _
  have hMain : ‖fastSlotShift g ω ν v z - y‖ ≤ (1 + L) * r := by
    calc ‖fastSlotShift g ω ν v z - y‖
        ≤ ‖fastSlotShift g ω ν v z - z‖ + ‖z - y‖ := hsplit
      _ ≤ L * ‖v‖ + r := add_le_add hmotion hz
      _ ≤ L * r + r := add_le_add_left (mul_le_mul_of_nonneg_left hv hL0) r
      _ = (1 + L) * r := by ring
  have hcoords : ∀ t, ‖fastSlotShift g ω ν v z t‖ < 2 * κ.slot := by
    intro t
    have hsub : ‖fastSlotShift g ω ν v z t - y t‖ ≤ (1 + L) * r := by
      rw [← Pi.sub_apply]
      exact (norm_le_pi_norm (fastSlotShift g ω ν v z - y) t).trans hMain
    have hrestore : fastSlotShift g ω ν v z t =
        (fastSlotShift g ω ν v z t - y t) + y t := by ring
    have hle : ‖fastSlotShift g ω ν v z t‖ ≤ (7 / 4) * κ.slot := by
      calc ‖fastSlotShift g ω ν v z t‖
          = ‖(fastSlotShift g ω ν v z t - y t) + y t‖ := congrArg norm hrestore
        _ ≤ ‖fastSlotShift g ω ν v z t - y t‖ + ‖y t‖ := norm_add_le _ _
        _ ≤ (1 + L) * r + (3 / 2) * κ.slot := add_le_add hsub (hy t)
        _ ≤ κ.slot / 4 + (3 / 2) * κ.slot := add_le_add_left hslot4 ((3 / 2) * κ.slot)
        _ = (7 / 4) * κ.slot := by ring
    exact lt_of_le_of_lt hle
      (mul_lt_mul_of_pos_right (by norm_num : (7 / 4 : ℝ) < 2) κ.slot_pos)
  have hinv : fastSlotShift g ω ν v z (fastPoleRatio g (fastExtension D)).inverseSlot =
      z (fastPoleRatio g (fastExtension D)).inverseSlot := by
    have hslot : (fastPoleRatio g (fastExtension D)).inverseSlot =
        fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩ := rfl
    have hsym := Equiv.symm_apply_apply (fastSlotEquiv g) ⟨FastSlot.inverse, trivial⟩
    have hsub : (fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot) =
        ⟨FastSlot.inverse, trivial⟩ := hslot.symm ▸ hsym
    have hkind : ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 =
        FastSlot.inverse := congrArg Subtype.val hsub
    unfold fastSlotShift
    rw [hkind]
  exact ⟨hMain, hcoords, hinv⟩

end Hilbert16.MixedLayers
