import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Motion of `Θ_L`, `Θ_H`, `δ` and clock slots for `MixedSeparatedChart.later_bound`
-/

noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLaterBoundDiagnostic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem sep_sum_mul_diff_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u v : ι → ℂ) {d : ℝ}
    (h : ∀ i ∈ s, ‖u i - v i‖ ≤ d) :
    ‖∑ i ∈ s, (c i : ℂ) * u i - ∑ i ∈ s, (c i : ℂ) * v i‖ ≤ (∑ i ∈ s, |c i|) * d := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem sep_mul_sub_mul_le (p p0 x x0 : ℂ) :
    ‖p * x - p0 * x0‖ ≤ ‖p - p0‖ * ‖x‖ + ‖p0‖ * ‖x - x0‖ := by
  have h : p * x - p0 * x0 = (p - p0) * x + p0 * (x - x0) := by ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem sep_inv_sub_inv_le (u u0 : ℂ) {α α0 : ℝ} (hα : 0 < α) (hα0 : 0 < α0)
    (hu : α ≤ ‖u‖) (hu0 : α0 ≤ ‖u0‖) : ‖u⁻¹ - u0⁻¹‖ ≤ ‖u - u0‖ / (α * α0) := by
  have hu' : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hu0' : u0 ≠ 0 := by intro h; rw [h, norm_zero] at hu0; linarith
  have h : u⁻¹ - u0⁻¹ = (u0 - u) * (u⁻¹ * u0⁻¹) := by field_simp
  have hprod : ‖u⁻¹ * u0⁻¹‖ ≤ (α * α0)⁻¹ := by
    rw [norm_mul, norm_inv, norm_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos hα hα0) (mul_le_mul hu hu0 hα0.le (norm_nonneg _))
  rw [h, norm_mul, norm_sub_rev, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

theorem sep_one_add_norm_bounds (Θ : ℂ) : 1 - ‖Θ‖ ≤ ‖1 + Θ‖ ∧ ‖1 + Θ‖ ≤ 1 + ‖Θ‖ := by
  refine ⟨?_, ?_⟩
  · have h := norm_sub_le (1 + Θ) Θ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  · have h := norm_add_le (1 : ℂ) Θ
    rw [norm_one] at h
    exact h

theorem sep_pointAt_succ_sub_le {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) {r : ℝ} (hr : 0 ≤ r)
    (hcurr : ∀ t, P.Early (j + 1) t → ¬ P.Early j t → ‖P.argument t x‖ ≤ r) (t : Fin P.count) :
    ‖(P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t‖ ≤ r := by
  classical
  by_cases hj : P.Early j t
  · have hj1 : P.Early (j + 1) t := Nat.lt_succ_of_lt hj
    simp [FlagPresentation.pointAt, hj, hj1, hr]
  · by_cases hj1 : P.Early (j + 1) t
    · simp [FlagPresentation.pointAt, hj, hj1, hcurr t hj1 hj]
    · simp [FlagPresentation.pointAt, hj, hj1, hr]

set_option maxHeartbeats 1000000 in
/-- Motion of `mixedSepThetaL`, `mixedSepThetaH`, and `mixedSepDelta` when the ordinary point is
fixed (`y.2 = y0.2`) and `‖(X.baseData.clock 0).value y0.2‖ ≤ K₀`,
`‖mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ ≤ K_H`. -/
theorem sep_theta_delta_motion_same_ord (X : MixedSeparatedChart G c₀ word A)
    (Q : ℕ) (ρ K₀ K_H : ℝ) (hρ : 0 < ρ) (hK₀ : 0 ≤ K₀) (hKH : 0 ≤ K_H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y0 y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (H : ℝ),
      0 ≤ H → H ≤ 1 → y.2 = y0.2 →
      ‖mixedSepThetaL X.baseData Q y0‖ ≤ 3 / 8 →
      ‖mixedSepThetaH X.baseData c₀ Q y0‖ ≤ 3 / 8 →
      ‖mixedSepDelta X.baseData c₀ Q y0‖ ≤ 3 / 2 * ρ →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ H) →
      ‖(X.baseData.clock 0).value y0.2‖ ≤ K₀ →
      ‖mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ ≤ K_H →
      C * H ≤ min (1 / 16) (ρ / 4) →
      ‖mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0‖ ≤ C * H ∧
      ‖mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0‖ ≤ C * H ∧
      ‖mixedSepDelta X.baseData c₀ Q y - mixedSepDelta X.baseData c₀ Q y0‖ ≤ C * H := by
  classical
  have hL : 0 < mixedLeadCoeff A := mixedLeadCoeff_pos A
  have hAHpos : 0 < |mixedDetuningLeadCoeff A c₀| := abs_pos.mpr X.detuning_coeff
  have hR0 : 0 ≤ ∑ l : Fin m, |mixedRatioCoeff A l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD0 : 0 ≤ ∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨CL, hCL⟩ : ∃ CL : ℝ, CL = (∑ l : Fin m, |mixedRatioCoeff A l|) + K₀ := ⟨_, rfl⟩
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) + K_H := ⟨_, rfl⟩
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = 3 * (|mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A) +
      4 * ρ * (2 * CH + 9 / 2 * CL) := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by rw [hCL]; exact add_nonneg hR0 hK₀
  have hCH0 : 0 ≤ CH := by rw [hCH]; exact add_nonneg hD0 hKH
  have hCd0 : 0 ≤ Cd := by
    have : 0 ≤ |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A := div_nonneg hAHpos.le hL.le
    rw [hCd]
    nlinarith
  refine ⟨CL + CH + Cd + 1, by linarith, ?_⟩
  intro y0 y H hH _ hy2 hΘL0 hΘH0 hδ0 hslot hclk0 hdet0 hsm
  have hCD1 : (CL + CH + Cd + 1) * H ≤ 1 / 16 := hsm.trans (min_le_left _ _)
  have hCD2 : (CL + CH + Cd + 1) * H ≤ ρ / 4 := hsm.trans (min_le_right _ _)
  have hLD : CL * H ≤ 1 / 16 := (mul_le_mul_of_nonneg_right (by linarith) hH).trans hCD1
  have hHDc : CH * H ≤ 1 / 16 := (mul_le_mul_of_nonneg_right (by linarith) hH).trans hCD1
  have hΘLd : ‖mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0‖ ≤ CL * H := by
    have hsplit : mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0 =
        (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ -
          ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y0.1 ⟨Q + 1 + l.val, by omega⟩) +
        (X.baseData.clock 0).value y0.2 * (y.1 ⟨Q, by omega⟩ - y0.1 ⟨Q, by omega⟩) := by
      simp only [mixedSepThetaL, hy2]
      ring
    have h1 := sep_sum_mul_diff_le Finset.univ (fun l : Fin m => mixedRatioCoeff A l)
      (fun l : Fin m => y.1 ⟨Q + 1 + l.val, by omega⟩)
      (fun l : Fin m => y0.1 ⟨Q + 1 + l.val, by omega⟩) (fun _ _ => hslot _)
    have h2 : ‖(X.baseData.clock 0).value y0.2 * (y.1 ⟨Q, by omega⟩ - y0.1 ⟨Q, by omega⟩)‖ ≤
        K₀ * H := by
      rw [norm_mul]
      exact mul_le_mul hclk0 (hslot _) (norm_nonneg _) hK₀
    rw [hsplit]
    exact (norm_add_le _ _).trans (by rw [hCL]; linarith)
  have hΘHd : ‖mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0‖ ≤ CH * H := by
    have hsplit : mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0 =
        (∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ -
          ∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y0.1 ⟨Q + 2 + m + l.val, by omega⟩) +
        mixedSepDetuningOrdinary X.baseData c₀ y0.2 *
          (y.1 ⟨Q + 1 + m, by omega⟩ - y0.1 ⟨Q + 1 + m, by omega⟩) := by
      simp only [mixedSepThetaH, hy2]
      ring
    have h1 := sep_sum_mul_diff_le Finset.univ (fun l : Fin m => mixedDetuningRatioCoeff A c₀ l)
      (fun l : Fin m => y.1 ⟨Q + 2 + m + l.val, by omega⟩)
      (fun l : Fin m => y0.1 ⟨Q + 2 + m + l.val, by omega⟩) (fun _ _ => hslot _)
    have h2 : ‖mixedSepDetuningOrdinary X.baseData c₀ y0.2 *
        (y.1 ⟨Q + 1 + m, by omega⟩ - y0.1 ⟨Q + 1 + m, by omega⟩)‖ ≤ K_H * H := by
      rw [norm_mul]
      exact mul_le_mul hdet0 (hslot _) (norm_nonneg _) hKH
    rw [hsplit]
    exact (norm_add_le _ _).trans (by rw [hCH]; linarith)
  have hΘLy : ‖mixedSepThetaL X.baseData Q y‖ ≤ 7 / 16 := by
    have := norm_sub_norm_le (mixedSepThetaL X.baseData Q y) (mixedSepThetaL X.baseData Q y0)
    linarith [hΘLd, hLD, hΘL0]
  have hΘHy : ‖mixedSepThetaH X.baseData c₀ Q y‖ ≤ 7 / 16 := by
    have := norm_sub_norm_le (mixedSepThetaH X.baseData c₀ Q y) (mixedSepThetaH X.baseData c₀ Q y0)
    linarith [hΘHd, hHDc, hΘH0]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 1 + mixedSepThetaL X.baseData Q y := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℂ, a0 = 1 + mixedSepThetaL X.baseData Q y0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = 1 + mixedSepThetaH X.baseData c₀ Q y := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℂ, b0 = 1 + mixedSepThetaH X.baseData c₀ Q y0 := ⟨_, rfl⟩
  have haN : 9 / 16 ≤ ‖a‖ := by rw [ha]; linarith [(sep_one_add_norm_bounds (mixedSepThetaL X.baseData Q y)).1]
  have ha0N1 : ‖a0‖ ≤ 11 / 8 := by rw [ha0]; linarith [(sep_one_add_norm_bounds (mixedSepThetaL X.baseData Q y0)).2]
  have ha0N2 : 5 / 8 ≤ ‖a0‖ := by rw [ha0]; linarith [(sep_one_add_norm_bounds (mixedSepThetaL X.baseData Q y0)).1]
  have hbN1 : ‖b‖ ≤ 3 / 2 := by rw [hb]; linarith [(sep_one_add_norm_bounds (mixedSepThetaH X.baseData c₀ Q y)).2]
  have hb0N1 : ‖b0‖ ≤ 11 / 8 := by rw [hb0]; linarith [(sep_one_add_norm_bounds (mixedSepThetaH X.baseData c₀ Q y0)).2]
  have hb0N2 : 5 / 8 ≤ ‖b0‖ := by rw [hb0]; linarith [(sep_one_add_norm_bounds (mixedSepThetaH X.baseData c₀ Q y0)).1]
  have ha0pos : 0 < ‖a0‖ := by linarith
  have haPos : 0 < ‖a‖ := by linarith
  have hainv : ‖a⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    nlinarith [inv_mul_cancel₀ haPos.ne', inv_nonneg.2 haPos.le]
  have ha0inv : 2 / 3 ≤ ‖a0⁻¹‖ := by
    rw [norm_inv]
    nlinarith [inv_mul_cancel₀ ha0pos.ne', inv_nonneg.2 ha0pos.le]
  have hb0a0 : 2 / 5 ≤ ‖b0 * a0⁻¹‖ := by
    rw [norm_mul]
    linarith [mul_le_mul hb0N2 ha0inv (by norm_num) (by linarith)]
  obtain ⟨Kd, hKd⟩ : ∃ Kd : ℂ, Kd = (mixedDetuningLeadCoeff A c₀ : ℂ) / (mixedLeadCoeff A : ℂ) := ⟨_, rfl⟩
  have hKdN : ‖Kd‖ = |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A := by
    rw [hKd, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hL.le]
  have hδy : mixedSepDelta X.baseData c₀ Q y =
      (Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) * (b * a⁻¹) := by
    rw [hKd, ha, hb]; unfold mixedSepDelta; ring
  have hδy0 : mixedSepDelta X.baseData c₀ Q y0 =
      (Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) * (b0 * a0⁻¹) := by
    rw [hKd, ha0, hb0]; unfold mixedSepDelta; ring
  have hKu0 : ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ ≤ 4 * ρ := by
    have h1 : ‖mixedSepDelta X.baseData c₀ Q y0‖ =
        ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ * ‖b0 * a0⁻¹‖ := by
      rw [hδy0, norm_mul]
    have h2 := mul_le_mul_of_nonneg_left hb0a0
      (norm_nonneg (Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩))
    linarith
  have hKuD : ‖Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ -
      Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ ≤
      |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * H := by
    rw [← mul_sub, norm_mul, hKdN]
    exact mul_le_mul_of_nonneg_left (hslot _) (div_nonneg hAHpos.le hL.le)
  have hainvd : ‖a⁻¹ - a0⁻¹‖ ≤ 3 * (CL * H) := by
    have h1 := sep_inv_sub_inv_le a a0 (α := 9 / 16) (α0 := 5 / 8) (by norm_num) (by norm_num) haN ha0N2
    have h2 : ‖a - a0‖ / (9 / 16 * (5 / 8)) ≤ 3 * (CL * H) := by
      rw [div_le_iff₀ (by norm_num)]
      have had : a - a0 = mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0 := by
        rw [ha, ha0]; ring
      rw [had]
      nlinarith [hΘLd, norm_nonneg (mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0)]
    exact h1.trans h2
  have hdiffab : ‖b * a⁻¹ - b0 * a0⁻¹‖ ≤ 2 * (CH * H) + 9 / 2 * (CL * H) := by
    have h := sep_mul_sub_mul_le b b0 a⁻¹ a0⁻¹
    have hbd : b - b0 = mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0 := by
      rw [hb, hb0]; ring
    have e1 : ‖b - b0‖ * ‖a⁻¹‖ ≤ CH * H * 2 := by
      rw [hbd]
      exact mul_le_mul hΘHd hainv (norm_nonneg _) (by positivity)
    have e2 : ‖b0‖ * ‖a⁻¹ - a0⁻¹‖ ≤ 11 / 8 * (3 * (CL * H)) :=
      mul_le_mul hb0N1 hainvd (norm_nonneg _) (by norm_num)
    nlinarith [h, e1, e2]
  have hδdiff : ‖mixedSepDelta X.baseData c₀ Q y - mixedSepDelta X.baseData c₀ Q y0‖ ≤ Cd * H := by
    rw [hδy, hδy0]
    have h := sep_mul_sub_mul_le (Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩)
      (Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) (b * a⁻¹) (b0 * a0⁻¹)
    have hba : ‖b * a⁻¹‖ ≤ 3 := by rw [norm_mul]; nlinarith [norm_nonneg a⁻¹, norm_nonneg b]
    have e1 := mul_le_mul hKuD hba (norm_nonneg _) (by positivity)
    have e2 := mul_le_mul hKu0 hdiffab (norm_nonneg _) (by positivity)
    have e3 : Cd * H = |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * H * 3 +
        4 * ρ * (2 * (CH * H) + 9 / 2 * (CL * H)) := by rw [hCd]; ring
    linarith [h, e1, e2, e3]
  exact ⟨hΘLd.trans (mul_le_mul_of_nonneg_right (by linarith) hH),
    hΘHd.trans (mul_le_mul_of_nonneg_right (by linarith) hH),
    hδdiff.trans (mul_le_mul_of_nonneg_right (by linarith) hH)⟩

private theorem sep_detuningCoeff_zero_before_lead (X : MixedSeparatedChart G c₀ word A)
    (l : Fin m) (hl : l ≤ mixedLeadNode A) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hne
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hmin : (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l :=
    Finset.min_le hmem
  have hdet : mixedLeadNode A < mixedDetuningNode A c₀ := X.detuning_lead
  change leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) at hmin
  cases hlead : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode; rw [hlead]; rfl
      exact (lt_irrefl _) (hnode ▸ hdet)
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode; rw [hlead]; rfl
      rw [hlead] at hmin
      exact (not_lt_of_ge (le_trans (WithTop.coe_le_coe.mp hmin) hl)) (hnode ▸ hdet)

private theorem sep_mixedLeadClockCoeff (A : PrimitiveFlagMap (.mixed S C) D) :
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
  unfold mixedLeadCoeff mixedPrimary
  exact congrArg (fun e => clockCoefficients e (mixedLeadNode A))
    (mixed_first_clock_primary A).choose_spec

private theorem sep_flagFirstIndex_le_of_ne_zero {ν : Space m} (i : Fin m) (hi : ν i ≠ 0) :
    flagFirstIndex ν ≤ i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, by simpa using hi⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, hex, dite_true]
  rw [hfind]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hi⟩

theorem sep_pointAt_clockSlot (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hl : (mixedLeadNode A).val < j) (x : ComplexSpace (n + k))
    (t : Fin (X.baseRooms.size ν + 2 * m + 2)) (ht : t.val < X.baseRooms.size ν) :
    ((X.baseRooms.presentation ν hν).pointAt j x).1 t = 0 := by
  classical
  by_cases hν0 : ν = 0
  · by_cases hearly : (X.baseRooms.presentation ν hν).Early j t
    · simp [FlagPresentation.pointAt, hearly]
    · have hfac : (X.baseRooms.presentation ν hν).factor t (complexOrdinaryPart x) = 0 := by
        change mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
          (complexOrdinaryPart x) = 0
        simp only [mixedSepFactor, ht, dite_true]
        simp only [hν0, ite_true]
      simp [FlagPresentation.pointAt, FlagPresentation.argument, hearly, hfac]
  · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
    have hFi : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 := F.triangular _ _ le_rfl
    have hFip : F.coefficient (mixedDetuningNode A c₀) (mixedLeadNode A) = 0 :=
      F.triangular _ _ (by have := X.detuning_lead; omega)
    have hdet := sep_detuningCoeff_zero_before_lead X (mixedLeadNode A) le_rfl
    have hclock := sep_mixedLeadClockCoeff A
    have hne : mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
        (mixedLeadNode A) ≠ 0 := by
      simp only [mixedSepExponent, ht, dite_true, hν0, ite_false, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hFi, hFip, hdet, hclock, mul_zero, add_zero, sub_zero]
      exact ne_of_gt (mul_pos hνpos (mixedLeadCoeff_pos A))
    have hearly : (X.baseRooms.presentation ν hν).Early j t :=
      (sep_flagFirstIndex_le_of_ne_zero (mixedLeadNode A) hne).trans_lt hl
    simp [FlagPresentation.pointAt, hearly]

end Hilbert16.MixedLayers.SeparatedFieldsLaterBoundDiagnostic
