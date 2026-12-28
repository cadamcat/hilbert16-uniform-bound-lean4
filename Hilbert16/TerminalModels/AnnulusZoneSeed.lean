import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusZoneField
import Hilbert16.TerminalModels.RootShellLower
/-! # Seed zeros and the slope of the resonant rate

A real function with derivative bounded below on an interval and small at its
center has a zero near the center. Along the rescaled weighted state the
factor of an annulus has logarithmic derivative equal to the annulus'
logarithmic state derivative of the factor.
Source: 09-subdivision.tex:370–378,583–595.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

/-- A zero near the center of an interval with a derivative margin. -/
theorem zero_near_of_margin {f : ℝ → ℝ} {v s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hdiff : ∀ w ∈ Icc (v - s) (v + s), DifferentiableAt ℝ f w)
    (hder : ∀ w ∈ Icc (v - s) (v + s), c ≤ |deriv f w|) (hf : |f v| < c * s) :
    ∃ z₀ ∈ Icc (v - s) (v + s), f z₀ = 0 ∧ c * |z₀ - v| ≤ |f v| := by
  have hcont : ContinuousOn f (Icc (v - s) (v + s)) := fun w hw =>
    (hdiff w hw).continuousAt.continuousWithinAt
  have hle : v - s ≤ v + s := by linarith
  have hvI : v ∈ Icc (v - s) (v + s) := ⟨by linarith, by linarith⟩
  -- moving away from the center changes `f` by at least `c` times the distance
  have hmvt : ∀ w ∈ Icc (v - s) (v + s), c * |w - v| ≤ |f w - f v| := by
    intro w hw
    have hsub : uIcc v w ⊆ Icc (v - s) (v + s) := uIcc_subset_Icc hvI hw
    refine mvt_abs_lower_bound (hcont.mono hsub) (fun y hy => ?_) (fun y hy => ?_)
    · exact (hdiff y (hsub (interior_subset hy))).differentiableWithinAt
    · exact hder y (hsub (interior_subset hy))
  have hR := hmvt (v + s) ⟨by linarith, le_rfl⟩
  have hL := hmvt (v - s) ⟨le_rfl, by linarith⟩
  rw [show v + s - v = s by ring, abs_of_pos hs] at hR
  rw [show v - s - v = -s by ring, abs_neg, abs_of_pos hs] at hL
  -- the values at the two ends have opposite signs
  have hopp : f (v - s) * f (v + s) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hfv := abs_lt.mp hf
    rcases lt_or_gt_of_ne (mul_pos_iff.mp hpos |>.elim (fun h => h.1.ne') (fun h => h.1.ne)) with
      hneg | hposL
    · -- both ends negative: an interior maximum
      have hRneg : f (v + s) < 0 := by nlinarith
      have hRlt : f (v + s) < f v := by
        rcases abs_le.mp (le_of_eq rfl : |f (v + s) - f v| ≤ |f (v + s) - f v|) with ⟨-, -⟩
        by_contra h; push Not at h
        have : f (v + s) - f v ≤ |f (v + s) - f v| := le_abs_self _
        have h3 := abs_sub_abs_le_abs_sub (f (v + s)) (f v)
        rw [abs_of_neg hRneg] at h3
        have : |f (v + s) - f v| = f (v + s) - f v := abs_of_nonneg (by linarith)
        linarith [abs_nonneg (f v)]
      have hLlt : f (v - s) < f v := by
        by_contra h; push Not at h
        have : |f (v - s) - f v| = f (v - s) - f v := abs_of_nonneg (by linarith)
        linarith [abs_nonneg (f v)]
      obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle) hcont
      have hwv : f v ≤ f w := hmax hvI
      have hwI : w ∈ Ioo (v - s) (v + s) := by
        refine ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩
        · rintro rfl; linarith
        · rintro rfl; linarith
      have hloc : IsLocalMax f w :=
        hmax.isLocalMax (Icc_mem_nhds hwI.1 hwI.2)
      have h0 := hloc.deriv_eq_zero
      have := hder w hw
      rw [h0, abs_zero] at this; linarith
    · -- both ends positive: an interior minimum
      have hRpos : 0 < f (v + s) := by nlinarith
      have hRgt : f v < f (v + s) := by
        by_contra h; push Not at h
        have : |f (v + s) - f v| = f v - f (v + s) := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        linarith [le_abs_self (f v)]
      have hLgt : f v < f (v - s) := by
        by_contra h; push Not at h
        have : |f (v - s) - f v| = f v - f (v - s) := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        linarith [le_abs_self (f v)]
      obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) hcont
      have hwv : f w ≤ f v := hmin hvI
      have hwI : w ∈ Ioo (v - s) (v + s) := by
        refine ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩
        · rintro rfl; linarith
        · rintro rfl; linarith
      have hloc : IsLocalMin f w :=
        hmin.isLocalMin (Icc_mem_nhds hwI.1 hwI.2)
      have h0 := hloc.deriv_eq_zero
      have := hder w hw
      rw [h0, abs_zero] at this; linarith
  obtain ⟨z₀, hz₀, hz₀0⟩ : ∃ z₀ ∈ Icc (v - s) (v + s), f z₀ = 0 := by
    have hLI : v - s ∈ Icc (v - s) (v + s) := ⟨le_rfl, hle⟩
    rcases le_total (f (v - s)) 0 with h1 | h1
    · by_cases h2 : 0 ≤ f (v + s)
      · exact intermediate_value_Icc hle hcont ⟨h1, h2⟩
      · push Not at h2
        exact ⟨v - s, hLI, by nlinarith⟩
    · by_cases h2 : f (v + s) ≤ 0
      · exact intermediate_value_Icc' hle hcont ⟨h2, h1⟩
      · push Not at h2
        exact ⟨v - s, hLI, by nlinarith⟩
  refine ⟨z₀, hz₀, hz₀0, ?_⟩
  have := hmvt z₀ hz₀
  rwa [hz₀0, zero_sub, abs_neg] at this

/-- The factor along the rescaled weighted state: its derivative is the
logarithmic state derivative divided by the state. -/
theorem slice_hasDerivAt {k r : ℕ} (F0 : BoundedAnalyticField (k + r + 1)) (o : Space k)
    (c Y : Space r) (es : Fin r → ℝ) {v : ℝ} (hv : 0 < v)
    (hG : DifferentiableAt ℝ (fun Y' : Space r =>
      F0.realValue (Fin.append (Fin.append o Y') (fun _ : Fin 1 => (0 : ℝ))))
      (fun j => (c j + Y j) * v ^ (es j))) :
    HasDerivAt (fun w : ℝ => F0.realValue (Fin.append (Fin.append o
        (fun j => (c j + Y j) * w ^ (es j))) (fun _ : Fin 1 => (0 : ℝ))))
      ((1 / v) * ∑ j, es j * ((c j + Y j) * v ^ (es j)) *
        fderiv ℝ (fun Y' : Space r =>
          F0.realValue (Fin.append (Fin.append o Y') (fun _ : Fin 1 => (0 : ℝ))))
          (fun j => (c j + Y j) * v ^ (es j)) (Pi.single j 1)) v := by
  set G := fun Y' : Space r => F0.realValue (Fin.append (Fin.append o Y') (fun _ : Fin 1 => (0 : ℝ)))
  set γ' : Space r := fun j => (c j + Y j) * (es j * v ^ (es j - 1))
  have hγ : HasDerivAt (fun w : ℝ => (fun j => (c j + Y j) * w ^ (es j) : Space r)) γ' v := by
    refine hasDerivAt_pi.2 fun j => ?_
    exact (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul _
  have hcomp := hG.hasFDerivAt.comp_hasDerivAt v hγ
  have hsum : γ' = ∑ j, γ' j • (Pi.single j 1 : Space r) := by
    ext i; simp [Pi.single_apply]
  convert hcomp using 1
  · rfl
  rw [hsum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [γ']
  rw [Real.rpow_sub_one hv.ne']
  field_simp

end Hilbert16.TerminalModels
