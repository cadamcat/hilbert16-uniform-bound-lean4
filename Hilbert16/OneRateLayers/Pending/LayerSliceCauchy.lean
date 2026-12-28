import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.Pending.LayerFieldTaylorBound
/-!
# Shrinking step boxes and one-variable Cauchy slice estimates

To bound the state derivatives in `layerDriftProduct` and the slow-time
derivative in the recursion for `X.transform`, we work on a family of open
boxes `layerStepBox R J j k` indexed by a target slow order `J`, a current slow
order `j ≤ J`, and a minimum side degree `k = layerMinSideDegree S μ`.
Each state derivative steps from `k` to `k + 1` with Cauchy circle radius
`R.stateRadius / (16 * 2 ^ k)` (half the state-radius gap), and each slow-time
derivative steps from `j` to `j + 1` with Cauchy circle radius
`R.timeRadius / (8 * (J + 1))` (half the time-radius gap).
Source: `07-regular.tex:251–288`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {S : LayerSpec}

/-- Time radius of the shrinking step box at target slow order `J` and step `j`. -/
def layerStepTimeRadius (R : LayerRectification S) (J j : ℕ) : ℝ :=
  R.timeRadius / 2 - (j : ℝ) * (R.timeRadius / (4 * ((J : ℝ) + 1)))

/-- State radius of the shrinking step box at minimum side degree `k`. -/
def layerStepStateRadius (R : LayerRectification S) (k : ℕ) : ℝ :=
  R.stateRadius / 4 + R.stateRadius / (4 * (2 : ℝ) ^ k)

/-- The shrinking step box at `(J, j, k)`. -/
def layerStepBox (R : LayerRectification S) (J j k : ℕ) :
    Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter
    (layerStepTimeRadius R J j) (layerStepStateRadius R k) (R.parameterRadius / 4)

theorem layerStepTimeRadius_mono (R : LayerRectification S) {J j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    layerStepTimeRadius R J j₂ ≤ layerStepTimeRadius R J j₁ := by
  unfold layerStepTimeRadius
  have ht := R.time_positive
  have hjr : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj
  have hstep : 0 ≤ R.timeRadius / (4 * ((J : ℝ) + 1)) := by positivity
  nlinarith

theorem layerStepStateRadius_mono (R : LayerRectification S) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    layerStepStateRadius R k₂ ≤ layerStepStateRadius R k₁ := by
  unfold layerStepStateRadius
  have hs := R.state_positive
  have hpow : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hk
  have hdiv : R.stateRadius / (4 * (2 : ℝ) ^ k₂) ≤ R.stateRadius / (4 * (2 : ℝ) ^ k₁) := by
    gcongr
  linarith

theorem layerStepBox_mono (R : LayerRectification S) {J j₁ j₂ k₁ k₂ : ℕ}
    (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂) :
    layerStepBox R J j₂ k₂ ⊆ layerStepBox R J j₁ k₁ := by
  rintro x ⟨⟨t, ht, h1⟩, h2, h3⟩
  exact ⟨⟨t, ht, lt_of_lt_of_le h1 (layerStepTimeRadius_mono R hj)⟩,
    lt_of_lt_of_le h2 (layerStepStateRadius_mono R hk), h3⟩

theorem layerStepTimeRadius_le_half (R : LayerRectification S) (J j : ℕ) :
    layerStepTimeRadius R J j ≤ R.timeRadius / 2 := by
  unfold layerStepTimeRadius
  have ht := R.time_positive
  have hpos : 0 ≤ (j : ℝ) * (R.timeRadius / (4 * ((J : ℝ) + 1))) := by positivity
  linarith

theorem layerStepStateRadius_le_half (R : LayerRectification S) (k : ℕ) :
    layerStepStateRadius R k ≤ R.stateRadius / 2 := by
  have h0 : layerStepStateRadius R k ≤ layerStepStateRadius R 0 :=
    layerStepStateRadius_mono R (Nat.zero_le k)
  unfold layerStepStateRadius at h0 ⊢
  norm_num at h0
  linarith

theorem layerStepBox_subset_layerFormalRoom (R : LayerRectification S) (J j k : ℕ) :
    layerStepBox R J j k ⊆ layerFormalRoom R := by
  rintro x ⟨⟨t, ht, h1⟩, h2, h3⟩
  have hp := R.parameter_positive
  exact ⟨⟨t, ht, lt_of_lt_of_le h1 (layerStepTimeRadius_le_half R J j)⟩,
    lt_of_lt_of_le h2 (layerStepStateRadius_le_half R k),
    by linarith⟩

theorem layerStepTimeRadius_ge_quarter (R : LayerRectification S) {J j : ℕ} (hj : j ≤ J) :
    R.timeRadius / 4 ≤ layerStepTimeRadius R J j := by
  unfold layerStepTimeRadius
  have ht := R.time_positive
  have hjr : (j : ℝ) ≤ (J : ℝ) + 1 := by
    have : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
    linarith
  have hmul : (j : ℝ) * (R.timeRadius / (4 * ((J : ℝ) + 1))) ≤
      ((J : ℝ) + 1) * (R.timeRadius / (4 * ((J : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_right hjr (by positivity)
  have hcancel : ((J : ℝ) + 1) * (R.timeRadius / (4 * ((J : ℝ) + 1))) = R.timeRadius / 4 := by
    have hJ : ((J : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  linarith

theorem layerStepStateRadius_ge_quarter (R : LayerRectification S) (k : ℕ) :
    R.stateRadius / 4 ≤ layerStepStateRadius R k := by
  unfold layerStepStateRadius
  have hs := R.state_positive
  have hpos : 0 ≤ R.stateRadius / (4 * (2 : ℝ) ^ k) := by positivity
  linarith

theorem quarterBox_subset_layerStepBox (R : LayerRectification S) {J j : ℕ} (hj : j ≤ J) (k : ℕ) :
    oneRateBox S.base.stateCenter S.base.parameterCenter
      (R.timeRadius / 4) (R.stateRadius / 4) (R.parameterRadius / 4) ⊆
      layerStepBox R J j k := by
  rintro x ⟨⟨t, ht, h1⟩, h2, h3⟩
  exact ⟨⟨t, ht, lt_of_lt_of_le h1 (layerStepTimeRadius_ge_quarter R hj)⟩,
    lt_of_lt_of_le h2 (layerStepStateRadius_ge_quarter R k), h3⟩

/-! ### 1D Cauchy estimates on state and slow-time slices -/

theorem analyticAt_stateSlice {f : OneRatePoint S.ordinaryDimension → ℂ}
    {U : Set (OneRatePoint S.ordinaryDimension)} (hf : AnalyticOnNhd ℂ f U)
    (x : OneRatePoint S.ordinaryDimension) {z : ℂ} (hz : (x.1, z, x.2.2) ∈ U) :
    AnalyticAt ℂ (fun w : ℂ => f (x.1, w, x.2.2)) z := by
  have hemb : AnalyticAt ℂ (fun w : ℂ => (x.1, w, x.2.2)) z :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  exact AnalyticAt.comp (g := f) (hf (x.1, z, x.2.2) hz) hemb

theorem analyticAt_timeSlice {f : OneRatePoint S.ordinaryDimension → ℂ}
    {U : Set (OneRatePoint S.ordinaryDimension)} (hf : AnalyticOnNhd ℂ f U)
    (x : OneRatePoint S.ordinaryDimension) {s : ℂ} (hs : (s, x.2.1, x.2.2) ∈ U) :
    AnalyticAt ℂ (fun w : ℂ => f (w, x.2.1, x.2.2)) s := by
  have hemb : AnalyticAt ℂ (fun w : ℂ => (w, x.2.1, x.2.2)) s :=
    analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  exact AnalyticAt.comp (g := f) (hf (s, x.2.1, x.2.2) hs) hemb

/-- Cauchy bound for the state derivative stepping from `layerStepBox R J j k` to
`layerStepBox R J j (k + 1)`. -/
theorem norm_stateDeriv_le_of_layerStepBox (R : LayerRectification S)
    {f : OneRatePoint S.ordinaryDimension → ℂ}
    (hf : AnalyticOnNhd ℂ f (layerFormalRoom R))
    {J j k : ℕ} {M : ℝ}
    (hbound : ∀ y ∈ layerStepBox R J j k, ‖f y‖ ≤ M)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerStepBox R J j (k + 1)) :
    ‖deriv (fun z => f (x.1, z, x.2.2)) x.2.1‖ ≤
      (16 * (R.stateRadius)⁻¹) * (2 : ℝ) ^ k * M := by
  let δ : ℝ := R.stateRadius / (16 * (2 : ℝ) ^ k)
  have hs_pos := R.state_positive
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hmem_step : ∀ z ∈ Metric.closedBall x.2.1 δ, (x.1, z, x.2.2) ∈ layerStepBox R J j k := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rcases hx with ⟨hxt, hxs, hxp⟩
    refine ⟨hxt, ?_, hxp⟩
    dsimp [layerStepStateRadius] at hxs ⊢
    have htri : ‖z - (S.base.stateCenter : ℂ)‖ ≤
        ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖z - x.2.1‖ := by
      have heq : z - (S.base.stateCenter : ℂ) =
          (x.2.1 - (S.base.stateCenter : ℂ)) + (z - x.2.1) := by ring
      rw [heq]
      exact norm_add_le _ _
    have hgap : R.stateRadius / (4 * (2 : ℝ) ^ (k + 1)) + δ <
        R.stateRadius / (4 * (2 : ℝ) ^ k) := by
      dsimp [δ]
      rw [pow_succ']
      have hpos : 0 < R.stateRadius / (16 * (2 : ℝ) ^ k) := hδ_pos
      have heq1 : R.stateRadius / (4 * (2 * (2 : ℝ) ^ k)) =
          2 * (R.stateRadius / (16 * (2 : ℝ) ^ k)) := by
        field_simp; ring
      have heq2 : R.stateRadius / (4 * (2 : ℝ) ^ k) =
          4 * (R.stateRadius / (16 * (2 : ℝ) ^ k)) := by
        field_simp; ring
      linarith
    linarith
  have hanal : AnalyticOnNhd ℂ (fun z => f (x.1, z, x.2.2)) (Metric.closedBall x.2.1 δ) :=
    fun z hz => analyticAt_stateSlice hf x
      (layerStepBox_subset_layerFormalRoom R J j k (hmem_step z hz))
  have hdiff : DifferentiableOn ℂ (fun z => f (x.1, z, x.2.2)) (closure (Metric.ball x.2.1 δ)) :=
    hanal.differentiableOn.mono
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hsphere : ∀ z ∈ Metric.sphere x.2.1 δ, ‖f (x.1, z, x.2.2)‖ ≤ M :=
    fun z hz => hbound (x.1, z, x.2.2) (hmem_step z (Metric.sphere_subset_closedBall hz))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    hδ_pos hdiff.diffContOnCl hsphere
  have hrew : M / δ = (16 * (R.stateRadius)⁻¹) * (2 : ℝ) ^ k * M := by
    dsimp [δ]
    field_simp
  linarith

/-- Cauchy bound for the slow-time derivative stepping from `layerStepBox R J j k` to
`layerStepBox R J (j + 1) k`. -/
theorem norm_timeDeriv_le_of_layerStepBox (R : LayerRectification S)
    {f : OneRatePoint S.ordinaryDimension → ℂ}
    (hf : AnalyticOnNhd ℂ f (layerFormalRoom R))
    {J j k : ℕ} {M : ℝ}
    (hbound : ∀ y ∈ layerStepBox R J j k, ‖f y‖ ≤ M)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerStepBox R J (j + 1) k) :
    ‖deriv (fun s => f (s, x.2.1, x.2.2)) x.1‖ ≤
      (8 * (R.timeRadius)⁻¹) * ((J : ℝ) + 1) * M := by
  let δ : ℝ := R.timeRadius / (8 * ((J : ℝ) + 1))
  have ht_pos := R.time_positive
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hmem_step : ∀ s ∈ Metric.closedBall x.1 δ, (s, x.2.1, x.2.2) ∈ layerStepBox R J j k := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    rcases hx with ⟨⟨t, ht, hxt⟩, hxs, hxp⟩
    refine ⟨⟨t, ht, ?_⟩, hxs, hxp⟩
    dsimp [layerStepTimeRadius] at hxt ⊢
    have htri : ‖s - (t : ℂ)‖ ≤ ‖x.1 - (t : ℂ)‖ + ‖s - x.1‖ := by
      have heq : s - (t : ℂ) = (x.1 - (t : ℂ)) + (s - x.1) := by ring
      rw [heq]
      exact norm_add_le _ _
    have hgap : R.timeRadius / 2 - ((j + 1 : ℕ) : ℝ) * (R.timeRadius / (4 * ((J : ℝ) + 1))) + δ <
        R.timeRadius / 2 - (j : ℝ) * (R.timeRadius / (4 * ((J : ℝ) + 1))) := by
      dsimp [δ]
      push_cast
      have heq : R.timeRadius / (4 * ((J : ℝ) + 1)) =
          2 * (R.timeRadius / (8 * ((J : ℝ) + 1))) := by
        field_simp; ring
      linarith
    linarith
  have hanal : AnalyticOnNhd ℂ (fun s => f (s, x.2.1, x.2.2)) (Metric.closedBall x.1 δ) :=
    fun s hs => analyticAt_timeSlice hf x
      (layerStepBox_subset_layerFormalRoom R J j k (hmem_step s hs))
  have hdiff : DifferentiableOn ℂ (fun s => f (s, x.2.1, x.2.2)) (closure (Metric.ball x.1 δ)) :=
    hanal.differentiableOn.mono
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hsphere : ∀ s ∈ Metric.sphere x.1 δ, ‖f (s, x.2.1, x.2.2)‖ ≤ M :=
    fun s hs => hbound (s, x.2.1, x.2.2) (hmem_step s (Metric.sphere_subset_closedBall hs))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    hδ_pos hdiff.diffContOnCl hsphere
  have hrew : M / δ = (8 * (R.timeRadius)⁻¹) * ((J : ℝ) + 1) * M := by
    dsimp [δ]
    field_simp
  linarith

end Hilbert16.OneRateLayers
