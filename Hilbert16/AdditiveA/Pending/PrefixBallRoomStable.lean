import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Stability of the presentation room under small perturbations
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Elementary estimates for `log (1 + z)` and unit powers on the closed ball of radius `1/8` -/

private lemma norm_one_div_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : ‖1 / (1 + z)‖ ≤ 2 := by
  have h2 : (1 : ℝ) - ‖z‖ ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, norm_one] at h
    exact h
  have hpos : 0 < ‖1 + z‖ := by linarith
  rw [norm_div, norm_one, div_le_iff₀ hpos]
  linarith

private lemma norm_log_one_add_sub_le {θ θ' : ℂ} (hθ : ‖θ‖ ≤ 1 / 8) (hθ' : ‖θ'‖ ≤ 1 / 8) :
    ‖Complex.log (1 + θ) - Complex.log (1 + θ')‖ ≤ 2 * ‖θ - θ'‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) (1 / 8)) := convex_closedBall _ _
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 8),
      HasDerivWithinAt (fun z : ℂ => Complex.log (1 + z)) (1 / (1 + z))
        (Metric.closedBall (0 : ℂ) (1 / 8)) z := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp hz
    have hslit : (1 + z) ∈ Complex.slitPlane := slitPlane_one_add_of_norm_lt_half (by linarith)
    have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 z := (hasDerivAt_id' z).const_add 1
    exact (h1.clog hslit).hasDerivWithinAt
  have hb : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 8), ‖1 / (1 + z)‖ ≤ 2 := fun z hz =>
    norm_one_div_one_add_le (mem_closedBall_zero_iff.mp hz)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs
    (mem_closedBall_zero_iff.mpr hθ') (mem_closedBall_zero_iff.mpr hθ)

private lemma norm_log_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 1 / 8) :
    ‖Complex.log (1 + θ)‖ ≤ 2 * ‖θ‖ := by
  have h := norm_log_one_add_sub_le hθ (θ' := 0) (by norm_num)
  simpa using h

private lemma norm_unitPower_le {α : ℝ} {θ : ℂ} (hθ : ‖θ‖ ≤ 1 / 8) :
    ‖unitPower α θ‖ ≤ Real.exp |α| := by
  unfold unitPower
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h' : ‖Complex.log (1 + θ)‖ ≤ 1 := by
    have := norm_log_one_add_le hθ
    linarith [norm_nonneg θ]
  exact mul_le_of_le_one_right (abs_nonneg α) h'

private lemma norm_unitPower_sub_le {α : ℝ} {θ θ' : ℂ} (hθ : ‖θ‖ ≤ 1 / 8)
    (hθ' : ‖θ'‖ ≤ 1 / 8) :
    ‖unitPower α θ - unitPower α θ'‖ ≤ Real.exp |α| * (|α| * 2) * ‖θ - θ'‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : ℂ) (1 / 8)) := convex_closedBall _ _
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 8),
      HasDerivWithinAt (fun z : ℂ => unitPower α z)
        (Complex.exp ((α : ℂ) * Complex.log (1 + z)) * ((α : ℂ) * (1 / (1 + z))))
        (Metric.closedBall (0 : ℂ) (1 / 8)) z := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp hz
    have hslit : (1 + z) ∈ Complex.slitPlane := slitPlane_one_add_of_norm_lt_half (by linarith)
    have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 z := (hasDerivAt_id' z).const_add 1
    have hlog : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) (1 / (1 + z)) z := h1.clog hslit
    exact ((hlog.const_mul (α : ℂ)).cexp).hasDerivWithinAt
  have hb : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 8),
      ‖Complex.exp ((α : ℂ) * Complex.log (1 + z)) * ((α : ℂ) * (1 / (1 + z)))‖
        ≤ Real.exp |α| * (|α| * 2) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp hz
    rw [norm_mul]
    have h1 : ‖Complex.exp ((α : ℂ) * Complex.log (1 + z))‖ ≤ Real.exp |α| :=
      norm_unitPower_le hz'
    have h2 : ‖(α : ℂ) * (1 / (1 + z))‖ ≤ |α| * 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_one_div_one_add_le hz') (abs_nonneg α)
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs
    (mem_closedBall_zero_iff.mpr hθ') (mem_closedBall_zero_iff.mpr hθ)

/-! ### Bounded Lipschitz and slot-linear classes -/

/-- The presentation variables: the slot vector and the ordinary point. -/
abbrev PresVar (m n : ℕ) := (Fin (5 + 6 * m) → ℂ) × ComplexSpace n

/-- Bounded and `d`-Lipschitz on `S`. -/
private def BLip (S : Set (PresVar m n)) (d : PresVar m n → PresVar m n → ℝ)
    (f : PresVar m n → ℂ) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
    ∀ y ∈ S, ‖f y‖ ≤ M ∧ ∀ y₀ ∈ S, ‖f y - f y₀‖ ≤ L * d y y₀

/-- Linear in the slot coordinates with `BLip`-type sizes: for slot norms at most `Y ≥ 1`,
`‖f y‖ ≤ K Y` and `‖f y - f y₀‖ ≤ K (Y d(y,y₀) + ‖slot difference‖)`. -/
private def SlotBd (S : Set (PresVar m n)) (d : PresVar m n → PresVar m n → ℝ)
    (f : PresVar m n → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ y ∈ S, ∀ y₀ ∈ S, ‖y.1‖ ≤ Y → ‖y₀.1‖ ≤ Y →
    ‖f y‖ ≤ K * Y ∧ ‖f y - f y₀‖ ≤ K * (Y * d y y₀ + ‖y.1 - y₀.1‖)

private lemma blip_const (S : Set (PresVar m n)) (d : PresVar m n → PresVar m n → ℝ) (c : ℂ) :
    BLip S d (fun _ => c) :=
  ⟨‖c‖, 0, norm_nonneg _, le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => by simp⟩⟩

private lemma blip_add {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hf : BLip S d f) (hg : BLip S d g) :
    BLip S d (fun y => f y + g y) := by
  obtain ⟨Mf, Lf, hMf, hLf, hf⟩ := hf
  obtain ⟨Mg, Lg, hMg, hLg, hg⟩ := hg
  refine ⟨Mf + Mg, Lf + Lg, add_nonneg hMf hMg, add_nonneg hLf hLg,
    fun y hy => ⟨?_, fun y₀ hy₀ => ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (hf y hy).1 (hg y hy).1)
  · have e : f y + g y - (f y₀ + g y₀) = (f y - f y₀) + (g y - g y₀) := by ring
    rw [e]
    calc ‖(f y - f y₀) + (g y - g y₀)‖ ≤ ‖f y - f y₀‖ + ‖g y - g y₀‖ := norm_add_le _ _
      _ ≤ Lf * d y y₀ + Lg * d y y₀ :=
          add_le_add ((hf y hy).2 y₀ hy₀) ((hg y hy).2 y₀ hy₀)
      _ = (Lf + Lg) * d y y₀ := by ring

private lemma blip_sub {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hf : BLip S d f) (hg : BLip S d g) :
    BLip S d (fun y => f y - g y) := by
  obtain ⟨Mf, Lf, hMf, hLf, hf⟩ := hf
  obtain ⟨Mg, Lg, hMg, hLg, hg⟩ := hg
  refine ⟨Mf + Mg, Lf + Lg, add_nonneg hMf hMg, add_nonneg hLf hLg,
    fun y hy => ⟨?_, fun y₀ hy₀ => ?_⟩⟩
  · exact (norm_sub_le _ _).trans (add_le_add (hf y hy).1 (hg y hy).1)
  · have e : f y - g y - (f y₀ - g y₀) = (f y - f y₀) - (g y - g y₀) := by ring
    rw [e]
    calc ‖(f y - f y₀) - (g y - g y₀)‖ ≤ ‖f y - f y₀‖ + ‖g y - g y₀‖ := norm_sub_le _ _
      _ ≤ Lf * d y y₀ + Lg * d y y₀ :=
          add_le_add ((hf y hy).2 y₀ hy₀) ((hg y hy).2 y₀ hy₀)
      _ = (Lf + Lg) * d y y₀ := by ring

private lemma blip_mul {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hf : BLip S d f) (hg : BLip S d g) :
    BLip S d (fun y => f y * g y) := by
  obtain ⟨Mf, Lf, hMf, hLf, hf⟩ := hf
  obtain ⟨Mg, Lg, hMg, hLg, hg⟩ := hg
  refine ⟨Mf * Mg, Mf * Lg + Lf * Mg, mul_nonneg hMf hMg,
    add_nonneg (mul_nonneg hMf hLg) (mul_nonneg hLf hMg), fun y hy => ⟨?_, fun y₀ hy₀ => ?_⟩⟩
  · rw [norm_mul]
    exact mul_le_mul (hf y hy).1 (hg y hy).1 (norm_nonneg _) hMf
  · have e : f y * g y - f y₀ * g y₀ = (f y - f y₀) * g y + f y₀ * (g y - g y₀) := by ring
    rw [e]
    have h1 : ‖(f y - f y₀) * g y‖ ≤ Lf * d y y₀ * Mg := by
      rw [norm_mul]
      exact mul_le_mul ((hf y hy).2 y₀ hy₀) (hg y hy).1 (norm_nonneg _)
        ((norm_nonneg _).trans ((hf y hy).2 y₀ hy₀))
    have h2 : ‖f y₀ * (g y - g y₀)‖ ≤ Mf * (Lg * d y y₀) := by
      rw [norm_mul]
      exact mul_le_mul (hf y₀ hy₀).1 ((hg y hy).2 y₀ hy₀) (norm_nonneg _) hMf
    calc ‖(f y - f y₀) * g y + f y₀ * (g y - g y₀)‖
        ≤ ‖(f y - f y₀) * g y‖ + ‖f y₀ * (g y - g y₀)‖ := norm_add_le _ _
      _ ≤ Lf * d y y₀ * Mg + Mf * (Lg * d y y₀) := add_le_add h1 h2
      _ = (Mf * Lg + Lf * Mg) * d y y₀ := by ring

/-- A bounded Lipschitz function of the ordinary point of an analytic ordinary function. -/
private lemma ord_bounded_lipschitz (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {g : ComplexSpace n → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (complexify b) (4 * additiveOrdRadius X G))) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ w ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G),
      ‖g w‖ ≤ M ∧ ∀ w₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G),
        ‖g w - g w₀‖ ≤ L * ‖w - w₀‖ := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_on_double_ball_local hρ hg
  have hc : complexify b ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.mem_ball_self (by linarith)
  refine ⟨‖g (complexify b)‖ + L * (2 * additiveOrdRadius X G), L, ?_, hL0,
    fun w hw => ⟨?_, fun w₀ hw₀ => hL w₀ w hw₀ hw⟩⟩
  · have := mul_nonneg hL0 (by linarith : (0 : ℝ) ≤ 2 * additiveOrdRadius X G)
    linarith [norm_nonneg (g (complexify b))]
  · have h1 := hL (complexify b) w hc hw
    have h2 : ‖w - complexify b‖ ≤ 2 * additiveOrdRadius X G := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hw).le
    have h3 := norm_sub_norm_le (g w) (g (complexify b))
    have h4 := mul_le_mul_of_nonneg_left h2 hL0
    linarith


private lemma blip_theta {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    (φ : ℂ → ℂ) (M L : ℝ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ θ : ℂ, ‖θ‖ ≤ 1 / 8 → ‖φ θ‖ ≤ M)
    (hL : ∀ θ θ' : ℂ, ‖θ‖ ≤ 1 / 8 → ‖θ'‖ ≤ 1 / 8 → ‖φ θ - φ θ'‖ ≤ L * ‖θ - θ'‖)
    {θf : PresVar m n → ℂ} (hmem : ∀ y ∈ S, ‖θf y‖ ≤ 1 / 8)
    (hdist : ∀ y y₀, ‖θf y - θf y₀‖ ≤ d y y₀) :
    BLip S d (fun y => φ (θf y)) := by
  refine ⟨M, L, hM0, hL0, fun y hy => ⟨hM _ (hmem y hy), fun y₀ hy₀ => ?_⟩⟩
  exact (hL _ _ (hmem y hy) (hmem y₀ hy₀)).trans (mul_le_mul_of_nonneg_left (hdist y y₀) hL0)

/-- Ordinary functions analytic on the quadruple ball are `BLip` for any distance dominating
the ordinary-part distance. -/
private lemma blip_ord {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (hS : ∀ y ∈ S, y.2 ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G))
    (hd : ∀ y y₀, ‖y.2 - y₀.2‖ ≤ d y y₀) {g : ComplexSpace n → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (complexify b) (4 * additiveOrdRadius X G))) :
    BLip S d (fun y => g y.2) := by
  obtain ⟨M, L, hM, hL, hb⟩ := ord_bounded_lipschitz X G hg
  refine ⟨M, L, hM, hL, fun y hy => ⟨(hb _ (hS y hy)).1, fun y₀ hy₀ => ?_⟩⟩
  exact ((hb _ (hS y hy)).2 _ (hS y₀ hy₀)).trans (mul_le_mul_of_nonneg_left (hd y y₀) hL)

/-- Slot-linear combinations: `f y = ∑` of bounded Lipschitz coefficients times slots. -/
private lemma slotBd_congr {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (h : ∀ y, f y = g y) (hg : SlotBd S d g) : SlotBd S d f := by
  have hfg : f = g := funext h
  rw [hfg]
  exact hg

private lemma slotBd_zero (S : Set (PresVar m n)) (d : PresVar m n → PresVar m n → ℝ) :
    SlotBd S d (fun _ => 0) :=
  ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ => by simp⟩

private lemma slotBd_add {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hf : SlotBd S d f) (hg : SlotBd S d g) :
    SlotBd S d (fun y => f y + g y) := by
  obtain ⟨Kf, hKf, hf⟩ := hf
  obtain ⟨Kg, hKg, hg⟩ := hg
  refine ⟨Kf + Kg, add_nonneg hKf hKg, fun Y hY y hy y₀ hy₀ hyY hy₀Y => ?_⟩
  obtain ⟨h1, h2⟩ := hf Y hY y hy y₀ hy₀ hyY hy₀Y
  obtain ⟨h3, h4⟩ := hg Y hY y hy y₀ hy₀ hyY hy₀Y
  refine ⟨?_, ?_⟩
  · calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ Kf * Y + Kg * Y := add_le_add h1 h3
      _ = (Kf + Kg) * Y := by ring
  · have e : f y + g y - (f y₀ + g y₀) = (f y - f y₀) + (g y - g y₀) := by ring
    rw [e]
    calc ‖(f y - f y₀) + (g y - g y₀)‖ ≤ ‖f y - f y₀‖ + ‖g y - g y₀‖ := norm_add_le _ _
      _ ≤ Kf * (Y * d y y₀ + ‖y.1 - y₀.1‖) + Kg * (Y * d y y₀ + ‖y.1 - y₀.1‖) :=
          add_le_add h2 h4
      _ = (Kf + Kg) * (Y * d y y₀ + ‖y.1 - y₀.1‖) := by ring

private lemma slotBd_sub {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hf : SlotBd S d f) (hg : SlotBd S d g) :
    SlotBd S d (fun y => f y - g y) := by
  obtain ⟨Kf, hKf, hf⟩ := hf
  obtain ⟨Kg, hKg, hg⟩ := hg
  refine ⟨Kf + Kg, add_nonneg hKf hKg, fun Y hY y hy y₀ hy₀ hyY hy₀Y => ?_⟩
  obtain ⟨h1, h2⟩ := hf Y hY y hy y₀ hy₀ hyY hy₀Y
  obtain ⟨h3, h4⟩ := hg Y hY y hy y₀ hy₀ hyY hy₀Y
  refine ⟨?_, ?_⟩
  · calc ‖f y - g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ Kf * Y + Kg * Y := add_le_add h1 h3
      _ = (Kf + Kg) * Y := by ring
  · have e : f y - g y - (f y₀ - g y₀) = (f y - f y₀) - (g y - g y₀) := by ring
    rw [e]
    calc ‖(f y - f y₀) - (g y - g y₀)‖ ≤ ‖f y - f y₀‖ + ‖g y - g y₀‖ := norm_sub_le _ _
      _ ≤ Kf * (Y * d y y₀ + ‖y.1 - y₀.1‖) + Kg * (Y * d y y₀ + ‖y.1 - y₀.1‖) :=
          add_le_add h2 h4
      _ = (Kf + Kg) * (Y * d y y₀ + ‖y.1 - y₀.1‖) := by ring

/-- A slot coordinate. -/
private lemma slotBd_slot {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    (hd : ∀ y y₀, 0 ≤ d y y₀) (j : Fin (5 + 6 * m)) :
    SlotBd S d (fun y => y.1 j) := by
  refine ⟨1, zero_le_one, fun Y hY y _ y₀ _ hyY hy₀Y => ⟨?_, ?_⟩⟩
  · calc ‖y.1 j‖ ≤ ‖y.1‖ := norm_le_pi_norm _ _
      _ ≤ Y := hyY
      _ = 1 * Y := (one_mul Y).symm
  · have h1 : ‖y.1 j - y₀.1 j‖ ≤ ‖y.1 - y₀.1‖ := by
      simpa using norm_le_pi_norm (y.1 - y₀.1) j
    have h2 : 0 ≤ Y * d y y₀ := mul_nonneg (by linarith) (hd y y₀)
    calc ‖y.1 j - y₀.1 j‖ ≤ ‖y.1 - y₀.1‖ := h1
      _ ≤ 1 * (Y * d y y₀ + ‖y.1 - y₀.1‖) := by linarith

/-- A bounded Lipschitz coefficient times a slot-linear function. -/
private lemma slotBd_blip_mul {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hg : BLip S d g) (hf : SlotBd S d f) :
    SlotBd S d (fun y => g y * f y) := by
  obtain ⟨Mg, Lg, hMg, hLg, hg⟩ := hg
  obtain ⟨Kf, hKf, hf⟩ := hf
  refine ⟨Kf * (Lg + Mg), mul_nonneg hKf (add_nonneg hLg hMg),
    fun Y hY y hy y₀ hy₀ hyY hy₀Y => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, _⟩ := hf Y hY y hy y₀ hy₀ hyY hy₀Y
    rw [norm_mul]
    have hY0 : 0 ≤ Y := by linarith
    have h0 : 0 ≤ Kf * Lg * Y := mul_nonneg (mul_nonneg hKf hLg) hY0
    calc ‖g y‖ * ‖f y‖ ≤ Mg * (Kf * Y) := mul_le_mul (hg y hy).1 h1 (norm_nonneg _) hMg
      _ ≤ Kf * (Lg + Mg) * Y := by linarith [show Kf * (Lg + Mg) * Y = Kf * Lg * Y + Mg * (Kf * Y) by ring]
  · obtain ⟨h1, h2⟩ := hf Y hY y hy y₀ hy₀ hyY hy₀Y
    have e : g y * f y - g y₀ * f y₀ = (g y - g y₀) * f y + g y₀ * (f y - f y₀) := by ring
    rw [e]
    have hA : ‖(g y - g y₀) * f y‖ ≤ Lg * d y y₀ * (Kf * Y) := by
      rw [norm_mul]
      exact mul_le_mul ((hg y hy).2 y₀ hy₀) h1 (norm_nonneg _)
        ((norm_nonneg _).trans ((hg y hy).2 y₀ hy₀))
    have hB : ‖g y₀ * (f y - f y₀)‖ ≤ Mg * (Kf * (Y * d y y₀ + ‖y.1 - y₀.1‖)) := by
      rw [norm_mul]
      exact mul_le_mul (hg y₀ hy₀).1 h2 (norm_nonneg _) hMg
    have hC : 0 ≤ Kf * Lg * ‖y.1 - y₀.1‖ := mul_nonneg (mul_nonneg hKf hLg) (norm_nonneg _)
    have e2 : Kf * (Lg + Mg) * (Y * d y y₀ + ‖y.1 - y₀.1‖)
        = Lg * d y y₀ * (Kf * Y) + Mg * (Kf * (Y * d y y₀ + ‖y.1 - y₀.1‖))
          + Kf * Lg * ‖y.1 - y₀.1‖ := by ring
    calc ‖(g y - g y₀) * f y + g y₀ * (f y - f y₀)‖
        ≤ ‖(g y - g y₀) * f y‖ + ‖g y₀ * (f y - f y₀)‖ := norm_add_le _ _
      _ ≤ Lg * d y y₀ * (Kf * Y) + Mg * (Kf * (Y * d y y₀ + ‖y.1 - y₀.1‖)) := add_le_add hA hB
      _ ≤ Kf * (Lg + Mg) * (Y * d y y₀ + ‖y.1 - y₀.1‖) := by linarith [e2]

/-- A slot coordinate times a bounded Lipschitz coefficient. -/
private lemma slotBd_mul_blip {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {f g : PresVar m n → ℂ} (hf : SlotBd S d f) (hg : BLip S d g) :
    SlotBd S d (fun y => f y * g y) :=
  slotBd_congr (fun y => mul_comm (f y) (g y)) (slotBd_blip_mul hg hf)

/-- A bounded Lipschitz function is slot-linear with zero slot part (valid for `Y ≥ 1`). -/
private lemma slotBd_of_blip {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    (hd : ∀ y y₀, 0 ≤ d y y₀) {f : PresVar m n → ℂ} (hf : BLip S d f) :
    SlotBd S d f := by
  obtain ⟨M, L, hM, hL, hb⟩ := hf
  refine ⟨M + L, add_nonneg hM hL, fun Y hY y hy y₀ hy₀ _ _ => ⟨?_, ?_⟩⟩
  · have h1 := (hb y hy).1
    have h2 : M ≤ (M + L) * Y := by nlinarith
    linarith
  · have h1 := (hb y hy).2 y₀ hy₀
    have h3 : 0 ≤ d y y₀ := hd y y₀
    have h4 : d y y₀ ≤ Y * d y y₀ := le_mul_of_one_le_left h3 hY
    have h5 : L * d y y₀ ≤ L * (Y * d y y₀) := mul_le_mul_of_nonneg_left h4 hL
    have h6 : L * (Y * d y y₀) ≤ (M + L) * (Y * d y y₀) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) h3)
    have h7 : (M + L) * (Y * d y y₀ + ‖y.1 - y₀.1‖)
        = (M + L) * (Y * d y y₀) + (M + L) * ‖y.1 - y₀.1‖ := by ring
    linarith [mul_nonneg (add_nonneg hM hL) (norm_nonneg (y.1 - y₀.1))]

/-- The slot `j` times a constant, switched on or off by a proposition. -/
private lemma slotBd_ite_mul_slot {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    (hd : ∀ y y₀, 0 ≤ d y y₀) (p : Prop) {_h : Decidable p} (c : ℂ) (j : Fin (5 + 6 * m)) :
    SlotBd S d (fun y => if p then c * y.1 j else 0) := by
  by_cases hp : p
  · have e : (fun y : PresVar m n => if p then c * y.1 j else 0) = fun y => c * y.1 j :=
      funext fun y => by simp [hp]
    rw [e]
    exact slotBd_blip_mul (blip_const S d c) (slotBd_slot hd j)
  · have e : (fun y : PresVar m n => if p then c * y.1 j else 0) = fun _ => 0 :=
      funext fun y => by simp [hp]
    rw [e]
    exact slotBd_zero S d

/-- Finite sums of slot-linear functions. -/
private lemma slotBd_sum {S : Set (PresVar m n)} {d : PresVar m n → PresVar m n → ℝ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → PresVar m n → ℂ)
    (h : ∀ i ∈ s, SlotBd S d (g i)) : SlotBd S d (fun y => ∑ i ∈ s, g i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using slotBd_zero S d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact slotBd_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Good set, distances, analytic facts on the quadruple ball -/

/-- Points whose ordinary part lies in the double ball and whose corrections are at most `1/8`. -/
private def goodSet (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : Set (PresVar m n) :=
  {y | y.2 ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) ∧
    ‖additiveThetaQ hmodel G y‖ ≤ 1 / 8 ∧ ‖additiveThetaInner G y‖ ≤ 1 / 8}

/-- Points whose ordinary part lies in the double ball. -/
private def ordSet (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    Set (PresVar m n) :=
  {y | y.2 ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G)}

/-- The distance controlling the corrections and the ordinary part. -/
private def thetaDist (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y y₀ : PresVar m n) : ℝ :=
  ‖additiveThetaQ hmodel G y - additiveThetaQ hmodel G y₀‖ +
    ‖additiveThetaInner G y - additiveThetaInner G y₀‖ + ‖y.2 - y₀.2‖

/-- The distance of the ordinary parts. -/
private def ordDist (y y₀ : PresVar m n) : ℝ := ‖y.2 - y₀.2‖

private lemma ordDist_nonneg (y y₀ : PresVar m n) : 0 ≤ ordDist y y₀ := norm_nonneg _

private lemma thetaDist_nonneg (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y y₀ : PresVar m n) : 0 ≤ thetaDist hmodel G y y₀ := by
  unfold thetaDist
  positivity

private lemma thetaQ_dist_le (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y y₀ : PresVar m n) :
    ‖additiveThetaQ hmodel G y - additiveThetaQ hmodel G y₀‖ ≤ thetaDist hmodel G y y₀ := by
  unfold thetaDist
  linarith [norm_nonneg (additiveThetaInner G y - additiveThetaInner G y₀), norm_nonneg (y.2 - y₀.2)]

private lemma thetaInner_dist_le (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y y₀ : PresVar m n) :
    ‖additiveThetaInner G y - additiveThetaInner G y₀‖ ≤ thetaDist hmodel G y y₀ := by
  unfold thetaDist
  linarith [norm_nonneg (additiveThetaQ hmodel G y - additiveThetaQ hmodel G y₀),
    norm_nonneg (y.2 - y₀.2)]

private lemma ordDist_le_theta (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y y₀ : PresVar m n) : ordDist y y₀ ≤ thetaDist hmodel G y y₀ := by
  unfold thetaDist ordDist
  linarith [norm_nonneg (additiveThetaQ hmodel G y - additiveThetaQ hmodel G y₀),
    norm_nonneg (additiveThetaInner G y - additiveThetaInner G y₀)]

/-- The ball of radius `4ρ` lies in the chart domains. -/
private lemma ball4_chart_domains (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {w : ComplexSpace n} (hw : w ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :
    w ∈ (additiveChartExtension G).domain ∧ w ∈ (additiveChartData G).clock0.domain ∧
      w ∈ (additiveChartData G).clock1.domain := by
  have ht := ball_four_additiveOrdRadius_subset X G hw
  exact ⟨ht.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2⟩

private lemma analyticOn_background_ball4 (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (l : Fin m) :
    AnalyticOnNhd ℂ (fun w => (additiveChartExtension G).background w l)
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :=
  fun w hw => (additiveChartExtension G).background_analytic l w (ball4_chart_domains X G hw).1

private lemma analyticOn_clock0_ball4 (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    AnalyticOnNhd ℂ (chartClock0Ord G) (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :=
  fun _ hw => analyticAt_chartClock0Ord G (ball4_chart_domains X G hw).2.1

private lemma analyticOn_clock1_ball4 (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    AnalyticOnNhd ℂ (chartClock1Ord G) (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :=
  fun _ hw => analyticAt_chartClock1Ord G (ball4_chart_domains X G hw).2.2

/-- On the ordinary branch, the inner clock has positive real part on the quadruple ball. -/
private lemma re_pos_clock0_ball4 (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) {w : ComplexSpace n}
    (hw : w ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :
    0 < (chartClock0Ord G w).re := by
  have ht := ball_four_additiveOrdRadius_subset X G hw
  have hmatch := ht.2.2.2.2
  rw [hc] at hmatch
  dsimp only at hmatch
  have h1 := (ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains).1
  have h2 := X.threshold_large
  linarith [hmatch.1]

private lemma analyticOn_chargePower_ball4 (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (j : ℤ) :
    AnalyticOnNhd ℂ (fun w => chargePower X.denominator j (chartClock0Ord G w))
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) := fun _ hw =>
  (analyticAt_chartClock0Ord G (ball4_chart_domains X G hw).2.1).cpow analyticAt_const
    (Or.inl (re_pos_clock0_ball4 X G hc hw))

private lemma analyticOn_clog_ball4 (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) :
    AnalyticOnNhd ℂ (fun w => Complex.log (chartClock0Ord G w))
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) := fun _ hw =>
  (analyticAt_chartClock0Ord G (ball4_chart_domains X G hw).2.1).clog
    (Or.inl (re_pos_clock0_ball4 X G hc hw))


/-! ### Corrections: bounded Lipschitz in the presentation variables -/

private lemma blip_unitQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (α : ℝ) :
    BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => unitPower α (additiveThetaQ hmodel G y)) :=
  blip_theta (fun θ => unitPower α θ) (Real.exp |α|) (Real.exp |α| * (|α| * 2))
    (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg α) (by norm_num)))
    (fun θ hθ => norm_unitPower_le hθ) (fun θ θ' hθ hθ' => norm_unitPower_sub_le hθ hθ')
    (θf := fun y => additiveThetaQ hmodel G y) (fun _ hy => hy.2.1)
    (fun y y₀ => thetaQ_dist_le hmodel G y y₀)

private lemma blip_unitInner (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (α : ℝ) :
    BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => unitPower α (additiveThetaInner G y)) :=
  blip_theta (fun θ => unitPower α θ) (Real.exp |α|) (Real.exp |α| * (|α| * 2))
    (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg α) (by norm_num)))
    (fun θ hθ => norm_unitPower_le hθ) (fun θ θ' hθ hθ' => norm_unitPower_sub_le hθ hθ')
    (θf := fun y => additiveThetaInner G y) (fun _ hy => hy.2.2)
    (fun y y₀ => thetaInner_dist_le hmodel G y y₀)

private lemma blip_logQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => Complex.log (1 + additiveThetaQ hmodel G y)) :=
  blip_theta (fun θ => Complex.log (1 + θ)) (1 / 4) 2 (by norm_num) (by norm_num)
    (fun θ hθ => by have := norm_log_one_add_le hθ; linarith)
    (fun θ θ' hθ hθ' => norm_log_one_add_sub_le hθ hθ')
    (θf := fun y => additiveThetaQ hmodel G y) (fun _ hy => hy.2.1)
    (fun y y₀ => thetaQ_dist_le hmodel G y y₀)

private lemma blip_logInner (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => Complex.log (1 + additiveThetaInner G y)) :=
  blip_theta (fun θ => Complex.log (1 + θ)) (1 / 4) 2 (by norm_num) (by norm_num)
    (fun θ hθ => by have := norm_log_one_add_le hθ; linarith)
    (fun θ θ' hθ hθ' => norm_log_one_add_sub_le hθ hθ')
    (θf := fun y => additiveThetaInner G y) (fun _ hy => hy.2.2)
    (fun y y₀ => thetaInner_dist_le hmodel G y y₀)

/-! ### Slot-linear bounds for the correction functions (on the ordinary set) -/

private lemma slotBd_thetaQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    SlotBd (ordSet X G) ordDist (fun y => additiveThetaQ hmodel G y) := by
  have hC1 : BLip (ordSet X G) ordDist (fun y => chartClock1Ord G y.2) :=
    blip_ord X G (fun _ hy => hy) (fun _ _ => le_rfl) (analyticOn_clock1_ball4 X G)
  unfold additiveThetaQ
  dsimp only
  refine slotBd_add ?_ (slotBd_blip_mul hC1 (slotBd_slot (fun y y₀ => ordDist_nonneg y y₀) _))
  refine slotBd_sum _ _ (fun u _ => ?_)
  exact slotBd_ite_mul_slot (fun y y₀ => ordDist_nonneg y y₀) _ _ _

private lemma slotBd_thetaInner (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    SlotBd (ordSet X G) ordDist (fun y => additiveThetaInner G y) := by
  have hC0 : BLip (ordSet X G) ordDist (fun y => chartClock0Ord G y.2) :=
    blip_ord X G (fun _ hy => hy) (fun _ _ => le_rfl) (analyticOn_clock0_ball4 X G)
  unfold additiveThetaInner
  cases hc : G.clockExpression 0 with
  | primary r0 =>
    dsimp only
    refine slotBd_add ?_ (slotBd_blip_mul hC0 (slotBd_slot (fun y y₀ => ordDist_nonneg y y₀) _))
    refine slotBd_sum _ _ (fun u _ => ?_)
    exact slotBd_ite_mul_slot (fun y y₀ => ordDist_nonneg y y₀) _ _ _
  | ordinary v =>
    dsimp only
    exact slotBd_zero _ _


/-! ### The five coordinates of the small arguments -/

/-- The coordinates of the small arguments on the primary branch. -/
private lemma smallArgs_primary (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) :
    SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 0) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 1) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 2) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 3) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 4) := by
  have hd : ∀ y y₀ : PresVar m n, 0 ≤ thetaDist hmodel G y y₀ := thetaDist_nonneg hmodel G
  have hS : ∀ y ∈ goodSet hmodel X G,
      y.2 ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) := fun _ hy => hy.1
  have hdO : ∀ y y₀ : PresVar m n, ‖y.2 - y₀.2‖ ≤ thetaDist hmodel G y y₀ :=
    fun y y₀ => ordDist_le_theta hmodel G y y₀
  have hbg : ∀ l : Fin m, BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => (additiveChartExtension G).background y.2 l) := fun l =>
    blip_ord X G hS hdO (analyticOn_background_ball4 X G l)
  have hU1 := blip_unitInner hmodel X G (1 / (X.denominator : ℝ))
  have hU2 := blip_unitQ hmodel X G (-1 / (X.denominator : ℝ))
  have hU3 := blip_unitInner hmodel X G (-1 / (X.denominator : ℝ))
  have hLQ := blip_logQ hmodel X G
  have hLq := blip_logInner hmodel X G
  simp only [additiveSmallArgs, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact slotBd_mul_blip (slotBd_mul_blip (slotBd_slot hd _) hU1) hU2
  · exact slotBd_blip_mul (blip_mul hU1 hU2)
      (slotBd_add
        (slotBd_mul_blip (slotBd_slot hd _)
          (blip_sub (blip_add (blip_sub (blip_add (blip_const _ _ _) (hbg _)) (hbg _)) hLQ) hLq))
        (slotBd_sum _ _ (fun u _ => slotBd_ite_mul_slot hd _ _ _)))
  · exact slotBd_blip_mul hU2
      (slotBd_add
        (slotBd_mul_blip (slotBd_slot hd _) (blip_add (blip_add (blip_const _ _ _) (hbg _)) hLQ))
        (slotBd_sum _ _ (fun u _ => slotBd_ite_mul_slot hd _ _ _)))
  · exact slotBd_blip_mul hU2
      (slotBd_add
        (slotBd_mul_blip (slotBd_slot hd _) (blip_add (blip_add (blip_const _ _ _) (hbg _)) hLq))
        (slotBd_sum _ _ (fun u _ => slotBd_ite_mul_slot hd _ _ _)))
  · exact slotBd_blip_mul hU3
      (slotBd_add
        (slotBd_mul_blip (slotBd_slot hd _) (blip_add (blip_add (blip_const _ _ _) (hbg _)) hLq))
        (slotBd_sum _ _ (fun u _ => slotBd_ite_mul_slot hd _ _ _)))


/-- The coordinates of the small arguments on the ordinary branch. -/
private lemma smallArgs_ordinary (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) :
    SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 0) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 1) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 2) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 3) ∧
      SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
        (fun y => additiveSmallArgs hmodel X G y 4) := by
  have hd : ∀ y y₀ : PresVar m n, 0 ≤ thetaDist hmodel G y y₀ := thetaDist_nonneg hmodel G
  have hS : ∀ y ∈ goodSet hmodel X G,
      y.2 ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) := fun _ hy => hy.1
  have hdO : ∀ y y₀ : PresVar m n, ‖y.2 - y₀.2‖ ≤ thetaDist hmodel G y y₀ :=
    fun y y₀ => ordDist_le_theta hmodel G y y₀
  have hbg : ∀ l : Fin m, BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => (additiveChartExtension G).background y.2 l) := fun l =>
    blip_ord X G hS hdO (analyticOn_background_ball4 X G l)
  have hU2 := blip_unitQ hmodel X G (-1 / (X.denominator : ℝ))
  have hLQ := blip_logQ hmodel X G
  have hC1 : BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => chargePower X.denominator 1 (chartClock0Ord G y.2)) :=
    blip_ord X G hS hdO (analyticOn_chargePower_ball4 X G hc 1)
  have hC2 : BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => chargePower X.denominator (-1) (chartClock0Ord G y.2)) :=
    blip_ord X G hS hdO (analyticOn_chargePower_ball4 X G hc (-1))
  have hC3 : BLip (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => Complex.log (chartClock0Ord G y.2)) :=
    blip_ord X G hS hdO (analyticOn_clog_ball4 X G hc)
  have hL : SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => y.1 (slotHQ m) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background y.2 (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G y)) +
        ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
          (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) * y.1 (slotBlock 1 u)
        else 0) :=
    slotBd_add
      (slotBd_mul_blip (slotBd_slot hd _)
        (blip_add (blip_add (blip_const _ _ _) (hbg _)) hLQ))
      (slotBd_sum _ _ (fun u _ => slotBd_ite_mul_slot hd _ _ _))
  simp only [additiveSmallArgs, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact slotBd_mul_blip (slotBd_blip_mul hC1 (slotBd_slot hd _)) hU2
  · exact slotBd_blip_mul (blip_mul hC1 hU2)
      (slotBd_sub hL (slotBd_mul_blip (slotBd_slot hd _) hC3))
  · exact slotBd_blip_mul hU2 hL
  · exact slotBd_mul_blip (slotBd_mul_blip (slotBd_slot hd _) hU2) hC3
  · exact slotBd_of_blip hd (blip_mul hC2 hC3)

/-- All five coordinates of the small arguments are slot-linear on the good set. -/
private lemma slotBd_smallArgs (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (k : Fin 5) :
    SlotBd (goodSet hmodel X G) (thetaDist hmodel G)
      (fun y => additiveSmallArgs hmodel X G y k) := by
  cases hc : G.clockExpression 0 with
  | primary r0 =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := smallArgs_primary hmodel X G r0 hc
    fin_cases k
    exacts [h0, h1, h2, h3, h4]
  | ordinary v =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := smallArgs_ordinary hmodel X G hc
    fin_cases k
    exacts [h0, h1, h2, h3, h4]


/- Proof sketch. Let `ρ := additiveOrdRadius X G`. On `ball (complexify b) (4ρ) ⊆ additiveOrdTarget X G`
(`ball_four_additiveOrdRadius_subset`) the ordinary functions entering the corrections and the small
arguments (`E.background · l`, `chartClock0Ord G`, `chartClock1Ord G`, and for an ordinary inner
clock `chargePower X.denominator (±1) (chartClock0Ord G w)` and `Complex.log (chartClock0Ord G w)`,
the clock having real part above the threshold there, `ordinary_clock0_mem_innerRoom_on_geomOrd`'s
argument) are analytic, so bounded by `K` and `L`-Lipschitz on `ball (2ρ)`
(`exists_lipschitz_on_double_ball_local`, `PrefixValues.lean`). `additiveThetaQ` and
`additiveThetaInner` (`PrefixShifts.lean`) are linear in the slots with coefficients bounded by
`A := ∑ u, (|P1.coefficient u / A0| + |P0.coefficient u / A1|) + K`; so
`‖Δθ‖ ≤ A ‖y.1 - y₀.1‖ + L Y ‖y.2 - y₀.2‖ ≤ (A + L) η` (here `η := η₀ / Y^3`), and `‖θ(y)‖ ≤ 1/16 + 1/32`
once `(A + L) η₀ ≤ 1/32`. For `‖θ‖ ≤ 1/8`, `unitPower α θ` (`exp (α log (1 + θ))`) and
`log (1 + θ)` are bounded and Lipschitz in `θ` with constants depending only on `α`
(`|log (1 + θ)| ≤ 2 |θ|`). Each coordinate of `additiveSmallArgs` is a sum of products of at most two
slot coordinates (each `≤ Y + 1`), one or two unit powers or logarithms of the corrections, and
ordinary functions; hence `‖Δ smallArgs‖ ≤ B₁ (Y + 1)^2 η ≤ 4 B₁ η₀ / Y ≤ 4 B₁ η₀` with `B₁` depending
on `X`, `G` only, and `‖smallArgs y‖ ≤ X.radius / 2 + X.radius / 4` once `4 B₁ η₀ ≤ X.radius / 4`.
Take `η₀` the minimum of these requirements. Source: `07-regular.tex:436–447,528–557`. -/
/-- Points within `η₀ / Y^3` of a point of the presentation room with slots bounded by `Y`, and
with ordinary part in the ball of radius `3/2` times the ordinary radius, lie in the middle room.
Source: `07-regular.tex:436–447,528–557`. -/
theorem additiveGeom_room_stability (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ y₀ y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n,
        y₀ ∈ additiveGeomRoom hmodel X G → ‖y₀.1‖ ≤ Y →
        y.2 ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
        ‖y.1 - y₀.1‖ ≤ η₀ / Y ^ 3 → ‖y.2 - y₀.2‖ ≤ η₀ / Y ^ 3 →
        y ∈ additiveGeomMidRoom hmodel X G := by
  -- Slot-linear bounds for the corrections (on the ordinary set) and for the small arguments.
  obtain ⟨KQ, hKQ0, hKQ⟩ := slotBd_thetaQ hmodel X G
  obtain ⟨Kq, hKq0, hKq⟩ := slotBd_thetaInner X G
  have hA : ∀ k : Fin 5, ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ y ∈ goodSet hmodel X G,
      ∀ y₀ ∈ goodSet hmodel X G, ‖y.1‖ ≤ Y → ‖y₀.1‖ ≤ Y →
        ‖additiveSmallArgs hmodel X G y k‖ ≤ K * Y ∧
        ‖additiveSmallArgs hmodel X G y k - additiveSmallArgs hmodel X G y₀ k‖ ≤
          K * (Y * thetaDist hmodel G y y₀ + ‖y.1 - y₀.1‖) :=
    fun k => slotBd_smallArgs hmodel X G k
  choose Kc hKc0 hKc using hA
  -- Constants.
  set CT : ℝ := 3 * KQ + 3 * Kq + 1 with hCT
  set KA : ℝ := ∑ k : Fin 5, Kc k with hKA
  have hKA0 : 0 ≤ KA := Finset.sum_nonneg fun k _ => hKc0 k
  have hKc_le : ∀ k, Kc k ≤ KA := fun k =>
    Finset.single_le_sum (f := Kc) (fun j _ => hKc0 j) (Finset.mem_univ k)
  have hCT0 : 0 ≤ CT := by rw [hCT]; linarith
  set B : ℝ := KA * (2 * CT + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg hKA0 (by linarith)
  have hr : 0 < X.radius := X.radius_positive
  have hS0 : 0 < KQ + Kq + 1 := by linarith
  have hden1 : 0 < 1 / (96 * (KQ + Kq + 1)) := div_pos one_pos (by linarith)
  have hden2 : 0 < X.radius / (4 * (B + 1)) := div_pos hr (by linarith)
  set η₀ : ℝ := min (min 1 (1 / (96 * (KQ + Kq + 1)))) (X.radius / (4 * (B + 1))) with hη₀def
  have hη₀ : 0 < η₀ := lt_min (lt_min one_pos hden1) hden2
  have hη₀1 : η₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀Q : η₀ * (96 * (KQ + Kq + 1)) ≤ 1 := by
    have h : η₀ ≤ 1 / (96 * (KQ + Kq + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (by linarith)).mp h
  have hη₀B : η₀ ≤ X.radius / (4 * (B + 1)) := min_le_right _ _
  refine ⟨η₀, hη₀, ?_⟩
  intro Y hY y₀ y hy₀ hy₀Y hy2 hΔ1 hΔ2
  -- The perturbation size and its basic properties.
  set η : ℝ := η₀ / Y ^ 3 with hη
  have hY0 : 0 < Y := by linarith
  have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
  have hη0 : 0 ≤ η := div_nonneg hη₀.le (pow_pos hY0 3).le
  have hηle : η ≤ η₀ := div_le_self hη₀.le hY3
  have hη1 : η ≤ 1 := hηle.trans hη₀1
  have hYη : Y * η ≤ η₀ := by
    have e : Y * η = η₀ / Y ^ 2 := by rw [hη]; field_simp
    rw [e]
    exact div_le_self hη₀.le (one_le_pow₀ hY)
  have hZ : Y ^ 2 * η ≤ η₀ := by
    have e : Y ^ 2 * η = η₀ / Y := by rw [hη]; field_simp
    rw [e]
    exact div_le_self hη₀.le hY
  have hηY : η ≤ Y ^ 2 * η := le_mul_of_one_le_left hη0 (one_le_pow₀ hY)
  -- The points: `y₀` lies in the presentation room, `y` in the double ball.
  obtain ⟨hy₀ball, hy₀Q, hy₀q, hy₀SA⟩ := hy₀
  have hy₀G : y₀ ∈ goodSet hmodel X G :=
    ⟨hy₀ball, by linarith, by linarith⟩
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hyball : y.2 ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hy2
  have hyS : y ∈ ordSet X G := hyball
  have hy₀S : y₀ ∈ ordSet X G := hy₀ball
  have hy1 : ‖y.1‖ ≤ Y + 1 := by
    have h := norm_add_le y₀.1 (y.1 - y₀.1)
    have e : y₀.1 + (y.1 - y₀.1) = y.1 := by abel
    rw [e] at h
    linarith
  have hy₀1 : ‖y₀.1‖ ≤ Y + 1 := by linarith
  -- Step 1: the corrections move by at most `1/32`.
  have hod : ordDist y y₀ ≤ η := hΔ2
  have hQd := hKQ (Y + 1) (by linarith) y hyS y₀ hy₀S hy1 hy₀1
  have hqd := hKq (Y + 1) (by linarith) y hyS y₀ hy₀S hy1 hy₀1
  have hA3 : (Y + 1) * ordDist y y₀ + ‖y.1 - y₀.1‖ ≤ 3 * (Y * η) := by
    have h1 : (Y + 1) * ordDist y y₀ ≤ (Y + 1) * η :=
      mul_le_mul_of_nonneg_left hod (by linarith)
    have h2 : 0 ≤ (2 * Y - 2) * η := mul_nonneg (by linarith) hη0
    have h3 : ‖y.1 - y₀.1‖ ≤ η := hΔ1
    have e : 3 * (Y * η) = (Y + 1) * η + η + (2 * Y - 2) * η := by ring
    linarith
  have hKQ3 : KQ * (3 * η₀) ≤ 1 / 32 := by
    have h1 : KQ * η₀ ≤ (KQ + Kq + 1) * η₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hη₀.le
    linarith [mul_nonneg hKq0 hη₀.le]
  have hKq3 : Kq * (3 * η₀) ≤ 1 / 32 := by
    have h1 : Kq * η₀ ≤ (KQ + Kq + 1) * η₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hη₀.le
    linarith [mul_nonneg hKQ0 hη₀.le]
  have hQdiff : ‖additiveThetaQ hmodel G y - additiveThetaQ hmodel G y₀‖ ≤ 1 / 32 := by
    have h1 := hQd.2
    have h2 : KQ * ((Y + 1) * ordDist y y₀ + ‖y.1 - y₀.1‖) ≤ KQ * (3 * (Y * η)) :=
      mul_le_mul_of_nonneg_left hA3 hKQ0
    have h3 : KQ * (3 * (Y * η)) ≤ KQ * (3 * η₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYη (by norm_num)) hKQ0
    linarith
  have hqdiff : ‖additiveThetaInner G y - additiveThetaInner G y₀‖ ≤ 1 / 32 := by
    have h1 := hqd.2
    have h2 : Kq * ((Y + 1) * ordDist y y₀ + ‖y.1 - y₀.1‖) ≤ Kq * (3 * (Y * η)) :=
      mul_le_mul_of_nonneg_left hA3 hKq0
    have h3 : Kq * (3 * (Y * η)) ≤ Kq * (3 * η₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYη (by norm_num)) hKq0
    linarith
  have hQy : ‖additiveThetaQ hmodel G y‖ ≤ 3 / 32 := by
    have := norm_sub_norm_le (additiveThetaQ hmodel G y) (additiveThetaQ hmodel G y₀)
    linarith [norm_nonneg (additiveThetaQ hmodel G y₀)]
  have hqy : ‖additiveThetaInner G y‖ ≤ 3 / 32 := by
    have := norm_sub_norm_le (additiveThetaInner G y) (additiveThetaInner G y₀)
    linarith [norm_nonneg (additiveThetaInner G y₀)]
  have hyG : y ∈ goodSet hmodel X G :=
    ⟨hyball, by linarith, by linarith⟩
  -- Step 2: the small arguments move by at most `B η₀ ≤ r/4`.
  have hT : thetaDist hmodel G y y₀ ≤ CT * (Y * η) := by
    unfold thetaDist
    have h1 : ‖additiveThetaQ hmodel G y - additiveThetaQ hmodel G y₀‖ ≤ KQ * (3 * (Y * η)) := by
      have h2 : KQ * ((Y + 1) * ordDist y y₀ + ‖y.1 - y₀.1‖) ≤ KQ * (3 * (Y * η)) :=
        mul_le_mul_of_nonneg_left hA3 hKQ0
      exact hQd.2.trans h2
    have h2 : ‖additiveThetaInner G y - additiveThetaInner G y₀‖ ≤ Kq * (3 * (Y * η)) := by
      have h2' : Kq * ((Y + 1) * ordDist y y₀ + ‖y.1 - y₀.1‖) ≤ Kq * (3 * (Y * η)) :=
        mul_le_mul_of_nonneg_left hA3 hKq0
      exact hqd.2.trans h2'
    have h3 : ‖y.2 - y₀.2‖ ≤ Y * η := le_trans hΔ2 (le_mul_of_one_le_left hη0 hY)
    have e : CT * (Y * η) = KQ * (3 * (Y * η)) + Kq * (3 * (Y * η)) + Y * η := by
      rw [hCT]; ring
    linarith
  have hcoord : ∀ k : Fin 5, ‖additiveSmallArgs hmodel X G y k - additiveSmallArgs hmodel X G y₀ k‖
      ≤ B * η₀ := by
    intro k
    have h := (hKc k (Y + 1) (by linarith) y hyG y₀ hy₀G hy1 hy₀1).2
    have hZ0 : 0 ≤ Y ^ 2 * η := mul_nonneg (by positivity) hη0
    -- (Y+1) T + ‖Δ slot‖ ≤ (2 CT + 1) Y² η
    have hT' : (Y + 1) * thetaDist hmodel G y y₀ ≤ (Y + 1) * (CT * (Y * η)) :=
      mul_le_mul_of_nonneg_left hT (by linarith)
    have hsum : (Y + 1) * (CT * (Y * η)) ≤ 2 * CT * (Y ^ 2 * η) := by
      have h5 : Y ≤ Y ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right hY0.le hY
      have h5' : (Y + 1) * Y ≤ 2 * Y ^ 2 := by
        have e0 : (Y + 1) * Y = Y ^ 2 + Y := by ring
        linarith
      have e1 : (Y + 1) * (CT * (Y * η)) = CT * ((Y + 1) * Y) * η := by ring
      have e2 : 2 * CT * (Y ^ 2 * η) = CT * (2 * Y ^ 2) * η := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5' hCT0) hη0
    have hinner : (Y + 1) * thetaDist hmodel G y y₀ + ‖y.1 - y₀.1‖ ≤ (2 * CT + 1) * (Y ^ 2 * η) := by
      have h3 : ‖y.1 - y₀.1‖ ≤ Y ^ 2 * η := hΔ1.trans hηY
      have e3 : (2 * CT + 1) * (Y ^ 2 * η) = 2 * CT * (Y ^ 2 * η) + Y ^ 2 * η := by ring
      linarith [hT', hsum, h3, e3]
    have hK : Kc k * ((Y + 1) * thetaDist hmodel G y y₀ + ‖y.1 - y₀.1‖)
        ≤ KA * ((2 * CT + 1) * (Y ^ 2 * η)) := by
      have h7 : Kc k * ((Y + 1) * thetaDist hmodel G y y₀ + ‖y.1 - y₀.1‖)
          ≤ Kc k * ((2 * CT + 1) * (Y ^ 2 * η)) :=
        mul_le_mul_of_nonneg_left hinner (hKc0 k)
      have h8 : 0 ≤ (2 * CT + 1) * (Y ^ 2 * η) := mul_nonneg (by linarith) hZ0
      exact h7.trans (mul_le_mul_of_nonneg_right (hKc_le k) h8)
    have hfin : KA * ((2 * CT + 1) * (Y ^ 2 * η)) ≤ B * η₀ := by
      rw [hB]
      have : KA * ((2 * CT + 1) * (Y ^ 2 * η)) = KA * (2 * CT + 1) * (Y ^ 2 * η) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hZ (mul_nonneg hKA0 (by linarith))
    linarith
  -- The final radius bound: `B η₀ ≤ r/4`.
  have hBr : B * η₀ ≤ X.radius / 4 := by
    have h1 : B * η₀ ≤ B * (X.radius / (4 * (B + 1))) := mul_le_mul_of_nonneg_left hη₀B hB0
    have h2 : B * (X.radius / (4 * (B + 1))) = X.radius / 4 * (B / (B + 1)) := by
      field_simp
    have h3 : B / (B + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h4 : X.radius / 4 * (B / (B + 1)) ≤ X.radius / 4 * 1 :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  -- Membership in the middle room.
  refine ⟨hy2, hQy, hqy, ?_⟩
  have hSA0 : ‖additiveSmallArgs hmodel X G y₀‖ < X.radius / 2 := by
    have := hy₀SA
    rwa [mem_ball_zero_iff] at this
  have hr4 : 0 ≤ X.radius / 4 := by linarith
  have hSAdiff : ‖additiveSmallArgs hmodel X G y - additiveSmallArgs hmodel X G y₀‖ ≤ X.radius / 4 :=
    (pi_norm_le_iff_of_nonneg (x := additiveSmallArgs hmodel X G y - additiveSmallArgs hmodel X G y₀)
      hr4).mpr fun k => by
      simp only [Pi.sub_apply]
      linarith [hcoord k]
  have htri := norm_sub_norm_le (additiveSmallArgs hmodel X G y) (additiveSmallArgs hmodel X G y₀)
  linarith


end Hilbert16.AdditiveA
