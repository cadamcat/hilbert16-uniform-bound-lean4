import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.CleanRoom.Calculus.RoomPathEqual
import Hilbert16.CleanRoom.Calculus.SheetRules
/-! # Segments of the collar of a band

Below the good contour of a band, the collar holds a vertical segment whose length is a fixed part of the square of
its height. The height is below the inverse speed of the band, which is at least the speed of the last node, so the
height and the last scale are small there. A free path whose free inputs at all points of the room of the band lie
extremely near to those of another free path at some time below the first period therefore has a segment of band
points at every far real time.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

private theorem lateralSign_sq (sign : Bool) : lateralSign sign * lateralSign sign = 1 := by
  cases sign <;> simp [lateralSign]

private theorem segment_abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

/-- The speed of the last node is the exponential. -/
theorem _root_.Hilbert16.Blueprint.FreePath.rate_smallest (P : FreePath F) {u : ℝ} (hu : P.start < u) : P.rate P.smallestNode u = Real.exp u := by
  have near : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp :=
    (eventually_gt_nhds hu).mono fun v hv => P.smallest_log v hv
  rw [FreePath.rate, near.deriv_eq, Real.deriv_exp]

/-- Every speed is at least that of the last node. -/
theorem _root_.Hilbert16.Blueprint.AngularGeometry.exp_le_rate {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (late : G.commonStart < u) : Real.exp u ≤ P.rate j u := by
  have start : (G.room sign j).start < u := by rw [G.common_start]; exact late
  rw [← P.rate_smallest (lt_of_le_of_lt G.path_start late)]
  rcases eq_or_lt_of_le (show j ≤ P.smallestNode from Fin.le_def.mpr (by
    have := P.smallest_last
    have := j.isLt
    omega)) with same | less
  · rw [same]
  · exact (G.real_rate_order sign j j P.smallestNode u start less).le

/-- Far out, the good contour of a band lies below the phase `2 π / 3` of the speed of the band. -/
theorem _root_.Hilbert16.Blueprint.AngularGeometry.good_rate {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) :
    ∀ᶠ u in atTop, (G.room sign j).good u * P.rate j u ≤ 2 * Real.pi / 3 := by
  have small : ∀ᶠ u in atTop, G.error.value u ≤ 1 / 4 :=
    G.error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [small, eventually_gt_atTop G.commonStart] with u small late
  have start : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have rate0 : 0 < P.rate j u := G.rates_positive sign j u start
  have ord := (G.room sign j).ordered u start
  have good0 := ((G.room sign j).collar_small u start).1
  set g : ℂ := atHeight sign u ((G.room sign j).good u) with hg
  have g_re : g.re = u := by simp [hg, atHeight]
  have g_im : g.im = lateralSign sign * (G.room sign j).good u := by simp [hg, atHeight]
  have g_height : signedHeight sign g = (G.room sign j).good u := by
    rw [signedHeight, g_im, ← mul_assoc, lateralSign_sq, one_mul]
  have g_abs : |g.im| = (G.room sign j).good u := by
    rw [g_im, abs_mul, segment_abs_lateralSign, one_mul, abs_of_pos good0]
  have g_domain : g ∈ (G.room sign j).domain := by
    refine ⟨by rw [g_re]; exact start, ?_, ?_⟩
    · rw [g_re, g_height]
      linarith [ord.1, (G.room sign j).collar_positive u start]
    · rw [g_re, g_height]
      linarith [ord.2.1, ord.2.2, (G.room sign j).collar_positive u start, (G.room sign j).side_positive u start]
  have phase := (G.good_phase sign j u start).2
  have speed := G.angular_imaginary sign j j g le_rfl g_domain
  rw [g_re, g_abs] at speed
  have form : lateralSign sign * ((G.determination sign j).logarithm j g).im =
      lateralSign sign * (((G.determination sign j).logarithm j g).im - g.im * P.rate j u) +
        (G.room sign j).good u * P.rate j u := by
    rw [g_im]
    have := lateralSign_sq sign
    linear_combination ((G.room sign j).good u * P.rate j u) * this
  have bound : -(G.error.value u * (G.room sign j).good u * P.rate j u) ≤
      lateralSign sign * (((G.determination sign j).logarithm j g).im - g.im * P.rate j u) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, segment_abs_lateralSign, one_mul, neg_le_neg_iff]
    exact speed
  have e0 := G.error.nonnegative u
  have prod0 : 0 ≤ (G.room sign j).good u * P.rate j u := by positivity
  have three : 3 / 4 * ((G.room sign j).good u * P.rate j u) < Real.pi / 2 := by
    have : (1 - G.error.value u) * ((G.room sign j).good u * P.rate j u) < Real.pi / 2 := by
      have := phase
      rw [form] at this
      nlinarith
    nlinarith
  linarith

/-- **A segment of band points at every far real time.** A free path whose free inputs at all points of the room of
one band of another path, far out, lie extremely near to its own inputs at some time below the first period, has
along the collar of the band a vertical segment of band points below the good contour, of length a fixed part of the
square of its height.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`; `04-calculus.tex:927–939`. -/
theorem _root_.Hilbert16.Blueprint.AngularGeometry.band_segments {P Q : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (near : ∀ᶠ u in atTop, ∀ z ∈ (G.room sign j).domain, z.re = u → ∃ z' : ℂ, |z'.im| < Real.pi ∧
      |(Complex.exp z').im| < Real.pi ∧ ∀ l, ‖Complex.exp (P.freeLog z l) - Complex.exp (Q.freeLog z' l)‖ <
        ‖Complex.exp (Q.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Q.freeLog z')))) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ u : ℝ in atTop, ∃ (c ω : ℂ) (y H : ℝ), ‖ω‖ = 1 ∧ ‖(u : ℂ) - c‖ ≤ y ∧ 0 < H ∧
      κ * (y + H) ^ 2 ≤ H ∧ 2 * Real.exp 1 * (y + H) ≤ Real.exp (-1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) H, BandPoint P Q (c + (t : ℂ) * ω) := by
  have C0 := G.constant_positive
  have ε0 := G.epsilon_positive j
  refine ⟨min 1 (G.epsilon j / (18 * G.constant)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  set κ := min 1 (G.epsilon j / (18 * G.constant)) with hκ
  have fast : ∀ᶠ u in atTop, 6 * Real.exp 1 * Real.exp 1 ≤ P.rate j u :=
    (G.rate_diverges j).eventually_ge_atTop _
  filter_upwards [near, G.good_rate sign j, fast, eventually_gt_atTop G.commonStart, eventually_ge_atTop 0]
    with u near goodRate fast late u0
  have start : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have rate0 : 0 < P.rate j u := G.rates_positive sign j u start
  have ord := (G.room sign j).ordered u start
  have cw0 := (G.room sign j).collar_positive u start
  have sw0 := (G.room sign j).side_positive u start
  obtain ⟨good0, cwSmall⟩ := (G.room sign j).collar_small u start
  have cwLow := G.collar_width_lower sign j u start
  set g := (G.room sign j).good u with hg
  set cw := (G.room sign j).collarWidth u with hcw
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have gRate : g * P.rate j u ≤ 3 := by linarith
  have gSmall : g ≤ 3 / P.rate j u := by rw [le_div_iff₀ rate0]; exact gRate
  have expRate := G.exp_le_rate sign j late
  refine ⟨atHeight sign u (g - cw / 2), Complex.I * (lateralSign sign : ℂ), g - cw / 2, cw / 2, ?_, ?_, by positivity,
    ?_, ?_, fun t ht => ?_⟩
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, segment_abs_lateralSign]
  · have : (u : ℂ) - atHeight sign u (g - cw / 2) = -(Complex.I * ((lateralSign sign * (g - cw / 2) : ℝ) : ℂ)) := by
      simp only [atHeight]
      push_cast
      ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      segment_abs_lateralSign, one_mul, abs_of_pos (by linarith)]
  · rw [show g - cw / 2 + cw / 2 = g by ring]
    have : κ * g ^ 2 ≤ G.epsilon j / (18 * G.constant) * (3 / P.rate j u) ^ 2 := by
      refine mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ good0.le gSmall 2) (by positivity) (by positivity)
    calc κ * g ^ 2 ≤ G.epsilon j / (18 * G.constant) * (3 / P.rate j u) ^ 2 := this
      _ = G.epsilon j / (G.constant * P.rate j u ^ 2) / 2 := by field_simp; ring
      _ ≤ cw / 2 := by linarith
  · rw [show g - cw / 2 + cw / 2 = g by ring]
    have e0 : 0 < Real.exp 1 := Real.exp_pos 1
    have em : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc 2 * Real.exp 1 * g ≤ 2 * Real.exp 1 * (3 / P.rate j u) := by gcongr
      _ = 6 * Real.exp 1 / P.rate j u := by ring
      _ ≤ Real.exp (-1) := by
          rw [div_le_iff₀ rate0]
          nlinarith [Real.exp_pos (-1)]
  · -- one point of the segment
    set h := g - cw / 2 + t with hh
    have h0 : 0 < h := by rw [hh]; linarith [ht.1]
    have hg' : h ≤ g := by rw [hh]; linarith [ht.2]
    have point : atHeight sign u (g - cw / 2) + (t : ℂ) * (Complex.I * (lateralSign sign : ℂ)) = atHeight sign u h := by
      simp only [atHeight, hh]
      push_cast
      ring
    rw [point]
    have v_re : (atHeight sign u h).re = u := by simp [atHeight]
    have v_im : (atHeight sign u h).im = lateralSign sign * h := by simp [atHeight]
    have v_height : signedHeight sign (atHeight sign u h) = h := by
      rw [signedHeight, v_im, ← mul_assoc, lateralSign_sq, one_mul]
    have v_abs : |(atHeight sign u h).im| = h := by rw [v_im, abs_mul, segment_abs_lateralSign, one_mul, abs_of_pos h0]
    have domain : atHeight sign u h ∈ (G.room sign j).domain := by
      refine ⟨by rw [v_re]; exact start, ?_, ?_⟩
      · rw [v_re, v_height, hh]
        linarith [ord.1, ht.1]
      · rw [v_re, v_height]
        linarith [ord.2.1, ord.2.2]
    obtain ⟨z', low', inner', close⟩ := near _ domain v_re
    refine ⟨by rw [v_re]; exact u0, ?_, ?_, z', low', inner', close⟩
    · rw [v_abs]
      have : 3 / P.rate j u ≤ 1 := by
        rw [div_le_one rate0]
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    · rw [Complex.exp_im, v_re, abs_mul, abs_of_pos (Real.exp_pos u)]
      have sin := Real.abs_sin_le_abs (x := (atHeight sign u h).im)
      rw [v_abs] at sin
      calc Real.exp u * |Real.sin (atHeight sign u h).im| ≤ Real.exp u * h :=
            mul_le_mul_of_nonneg_left sin (Real.exp_pos u).le
        _ ≤ P.rate j u * g := mul_le_mul expRate hg' h0.le rate0.le
        _ ≤ 2 * Real.pi / 3 := by linarith
        _ ≤ Real.pi - 1 := by linarith

#print axioms Hilbert16.Blueprint.FreePath.rate_smallest
#print axioms Hilbert16.Blueprint.AngularGeometry.exp_le_rate
#print axioms Hilbert16.Blueprint.AngularGeometry.good_rate
#print axioms Hilbert16.Blueprint.AngularGeometry.band_segments

end Hilbert16.CleanRoom
