import Hilbert16.PackageProofs.TerminalWindowLimits.WindowBarrier
/-!
# Scalar estimates for the real target of a logarithmic window

A sufficiently small bound on either lateral side makes the affine
interpolation small at angle zero. The two end barriers vanish as the
coordinate distances escape to infinity.
Source: 03-separation.tex:1171–1197,1410–1427.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalWindowLimits

open Set Filter
open scoped Topology

/-- Small lateral data on either side give a small central affine factor.
Source: 03-separation.tex:1171–1197. -/
theorem real_window_parameters {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (sign : Bool) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ < Real.pi / 4 ∧
      Real.exp ((Real.log (if sign then η else M) +
        Real.log (if sign then M else η)) / 2 +
          |(Real.log (if sign then η else M) - Real.log (if sign then M else η)) /
            (Real.pi - 2 * δ)| * (2 * δ)) ≤ ε / 8 := by
  let η := (ε / 16) ^ 2 / M
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηM : η * M = (ε / 16) ^ 2 := by
    dsimp [η]
    field_simp [ne_of_gt hM]
  have hroot : Real.sqrt (η * M) = ε / 16 := by
    rw [hηM, Real.sqrt_sq (by positivity)]
  let ηp := if sign then η else M
  let ηm := if sign then M else η
  have hηp : 0 < ηp := by
    cases sign <;> simp [ηp] <;> positivity
  have hηm : 0 < ηm := by
    cases sign <;> simp [ηm] <;> positivity
  have hηprod : ηp * ηm = η * M := by
    cases sign <;> simp [ηp, ηm] <;> ring
  let d := |Real.log η - Real.log M|
  have hlogdiff : |Real.log ηp - Real.log ηm| = d := by
    cases sign <;> simp [ηp, ηm, d, abs_sub_comm]
  have hlogs : Real.log ηp + Real.log ηm = Real.log η + Real.log M := by
    calc
      Real.log ηp + Real.log ηm = Real.log (ηp * ηm) := by
        rw [Real.log_mul (ne_of_gt hηp) (ne_of_gt hηm)]
      _ = Real.log (η * M) := congrArg Real.log hηprod
      _ = Real.log η + Real.log M :=
        Real.log_mul (ne_of_gt hη) (ne_of_gt hM)

  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let δ := min (Real.pi / 8) (Real.pi * L / (8 * (d + 1)))
  have hδ : 0 < δ := lt_min (by positivity)
    (div_pos (mul_pos Real.pi_pos hL) (by positivity))
  have hδπ : δ < Real.pi / 4 := by
    have hδupper := min_le_left (Real.pi / 8) (Real.pi * L / (8 * (d + 1)))
    nlinarith [Real.pi_pos]
  have hδupper : δ ≤ Real.pi * L / (8 * (d + 1)) :=
    min_le_right _ _
  let β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
  let γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
  have hden : 0 < Real.pi - 2 * δ := by
    nlinarith [Real.pi_pos, hδπ]
  have hβabs : |β| = d / (Real.pi - 2 * δ) := by
    dsimp [β]
    rw [abs_div, abs_of_pos hden, hlogdiff]

  have hratio : 2 * δ / (Real.pi - 2 * δ) ≤ 4 * δ / Real.pi := by
    apply (div_le_iff₀ hden).2
    have hprod : 0 ≤ (2 * δ) * (Real.pi - 4 * δ) :=
      mul_nonneg (by positivity) (by nlinarith [hδπ, Real.pi_pos])
    field_simp [ne_of_gt Real.pi_pos]
    nlinarith [hprod]
  have hδcross : 8 * δ * (d + 1) ≤ Real.pi * L := by
    have hden' : 0 < 8 * (d + 1) := by positivity
    have h := (le_div_iff₀ hden').mp hδupper
    nlinarith [h]
  have hratio_small : 4 * δ / Real.pi ≤ L / (2 * (d + 1)) := by
    apply (div_le_iff₀ Real.pi_pos).2
    calc
      4 * δ ≤ (Real.pi * L) / (2 * (d + 1)) := by
        apply (le_div_iff₀ (by positivity : 0 < 2 * (d + 1))).2
        nlinarith [hδcross]
      _ = (L / (2 * (d + 1))) * Real.pi := by ring
  have hratio_coeff : d / (2 * (d + 1)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (d + 1))]
    nlinarith [abs_nonneg (Real.log η - Real.log M)]
  have hslack : |β| * (2 * δ) ≤ L := by
    rw [hβabs]
    calc
      d / (Real.pi - 2 * δ) * (2 * δ) = d * (2 * δ / (Real.pi - 2 * δ)) := by
        field_simp [ne_of_gt hden]
      _ ≤ d * (4 * δ / Real.pi) :=
        mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ ≤ d * (L / (2 * (d + 1))) :=
        mul_le_mul_of_nonneg_left hratio_small (abs_nonneg _)
      _ = L * (d / (2 * (d + 1))) := by ring
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hratio_coeff hL.le
      _ = L := by ring

  have hbase : Real.exp ((Real.log ηp + Real.log ηm) / 2) = Real.sqrt (η * M) := by
    have hbaseExp : (Real.log ηp + Real.log ηm) / 2 =
        Real.log (Real.sqrt (η * M)) := by
      calc
      (Real.log ηp + Real.log ηm) / 2 = (Real.log η + Real.log M) / 2 := by
        rw [hlogs]
      _ = Real.log (Real.sqrt (η * M)) := by
        rw [Real.log_sqrt (mul_nonneg hη.le hM.le),
          Real.log_mul (ne_of_gt hη) (ne_of_gt hM)]
    rw [hbaseExp, Real.exp_log (Real.sqrt_pos.mpr (mul_pos hη hM))]
  have hgamma : Real.exp γ ≤ 2 * Real.sqrt (η * M) := by
    dsimp [γ]
    rw [Real.exp_add, hbase]
    calc
      Real.sqrt (η * M) * Real.exp (|β| * (2 * δ)) ≤
          Real.sqrt (η * M) * Real.exp L :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hslack) (Real.sqrt_nonneg _)
      _ = Real.sqrt (η * M) * 2 := by
        dsimp [L]
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = 2 * Real.sqrt (η * M) := by ring

  refine ⟨η, δ, hη, hδ, hδπ, ?_⟩
  calc
    Real.exp γ ≤ 2 * Real.sqrt (η * M) := hgamma
    _ = ε / 8 := by rw [hroot]; ring

/-- At a real coordinate, symmetric end columns give equal end barriers.
Source: 03-separation.tex:1171–1197. -/
theorem centered_real_window_majorant (δ κ ηp ηm M d : ℝ) (w : ℂ)
    (hreal : w.im = 0) :
    windowMajorant δ κ ηp ηm M (w.re - d) (w.re + d) w =
      let β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
      let γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
      let K := max 0 ((Real.log M - (γ - |β| * (Real.pi / 2 + δ))) /
        Real.cos (κ * (Real.pi / 2 + δ)))
      γ + 2 * K * Real.exp (-(κ * d)) := by
  simp only [windowMajorant, hreal, mul_zero, add_zero,
    sub_sub_cancel, add_sub_cancel_left]
  rw [show -κ * d = -(κ * d) by ring]
  ring

/-- The exponential factor contributed by both receding ends approaches one.
Source: 03-separation.tex:1185–1192,1410–1427. -/
theorem end_barrier_factor {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (hd : Tendsto d l atTop) (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ q in l, Real.exp (2 * K * Real.exp (-(κ * d q))) < 2 := by
  have hscaled : Tendsto (fun q => κ * d q) l atTop := hd.const_mul_atTop hκ
  have hdecay : Tendsto (fun q => Real.exp (-(κ * d q))) l (𝓝 0) := by
    simpa only [Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaled
  have hperturb : Tendsto (fun q => 2 * K * Real.exp (-(κ * d q))) l (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (2 * K)
  have hfactor : Tendsto (fun q => Real.exp (2 * K * Real.exp (-(κ * d q))))
      l (𝓝 1) := by
    simpa only [Function.comp_def] using
      Real.tendsto_exp_nhds_zero_nhds_one.comp hperturb
  exact hfactor.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))

end Hilbert16.PackageProofs.TerminalWindowLimits
