import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
/-!
# Bounded passage jets near the passage sector
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a : ℕ} {K : ScalarKernel a}

private lemma fderiv_slice_deriv (g : ℂ × LayerBoundedPoint S → ℂ)
    (y v : ℂ × LayerBoundedPoint S) (hg : DifferentiableAt ℂ g y) :
    fderiv ℂ g y v = deriv (fun t : ℂ => g (y + t • v)) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) y).add h1
    rw [zero_add] at h2
    exact h2
  have e0 : (fun t : ℂ => y + t • v) (0 : ℂ) = y := by simp
  have hg0 : DifferentiableAt ℂ g ((fun t : ℂ => y + t • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun t : ℂ => y + t • v) (x := 0)
    hg0 hline.differentiableAt
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  simpa only [Function.comp_def] using hcomp.symm

private def layerOuterDomain (Φ : LayerComplexPassage B) : Set (ℂ × LayerBoundedPoint S) :=
  clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
    layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)

private lemma isOpen_layerOuterDomain (Φ : LayerComplexPassage B) :
    IsOpen (layerOuterDomain Φ) :=
  (isOpen_clockSector Φ.outerThreshold_nonneg).prod (isOpen_layerBoundedBox S _ _ _)

private lemma analyticOnNhd_layerComplexJet_outer (Φ : LayerComplexPassage B)
    (C : LayerCertificate K S) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (layerComplexJet Φ C word) (layerOuterDomain Φ) := by
  induction word with
  | nil =>
      exact Φ.outer_analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (layerComplexJet Φ C rest))
          (layerOuterDomain Φ) := ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (layerDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (layerComplexJet Φ C rest)) (layerOuterDomain Φ) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (layerDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      exact happly

private def jetDelta (B : LayerLibrarySize N) : ℝ :=
  min (1 / 2 : ℝ) (min (B.amplitude / 2) (min (B.inputRadius / 2) (B.parameterRadius / 2)))

private lemma jetDelta_pos (B : LayerLibrarySize N) : 0 < jetDelta B := by
  dsimp [jetDelta]
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : 0 < B.amplitude / 2 := by linarith [B.amplitude_positive]
  have h3 : 0 < B.inputRadius / 2 := by linarith [B.input_positive]
  have h4 : 0 < B.parameterRadius / 2 := by linarith [B.parameter_positive]
  exact lt_min h1 (lt_min h2 (lt_min h3 h4))

private lemma jetDelta_le_half (B : LayerLibrarySize N) : jetDelta B ≤ 1 / 2 :=
  min_le_left _ _

private lemma jetDelta_le_amp (B : LayerLibrarySize N) : jetDelta B ≤ B.amplitude / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma jetDelta_le_input (B : LayerLibrarySize N) : jetDelta B ≤ B.inputRadius / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

private lemma jetDelta_le_param (B : LayerLibrarySize N) : jetDelta B ≤ B.parameterRadius / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

private def jetDir (C : LayerCertificate K S) (j : Fin a) : ℂ × LayerBoundedPoint S :=
  layerDirection (C.layout (Pi.single j 1))

private def jetBoundV (C : LayerCertificate K S) : ℝ :=
  1 + ∑ j : Fin a, ‖jetDir C j‖

private lemma jetDir_norm_le_V (C : LayerCertificate K S) (j : Fin a) :
    ‖jetDir C j‖ ≤ jetBoundV C := by
  have he : ∑ i : Fin a, ‖jetDir C i‖ = ‖jetDir C j‖ + ∑ i ∈ Finset.univ.erase j, ‖jetDir C i‖ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hpos : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖jetDir C i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  dsimp [jetBoundV]
  linarith

private lemma one_le_jetBoundV (C : LayerCertificate K S) : 1 ≤ jetBoundV C := by
  dsimp [jetBoundV]
  have : 0 ≤ ∑ j : Fin a, ‖jetDir C j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  linarith

private lemma jetBoundV_pos (C : LayerCertificate K S) : 0 < jetBoundV C := by
  linarith [one_le_jetBoundV C]

private lemma ball_subset_layerOuterDomain (Φ : LayerComplexPassage B)
    {q₀ : ℂ} (hq₀ : q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope)
    {p : ℂ × LayerBoundedPoint S} (hp1 : ‖p.1 - q₀‖ < 1 / 2)
    (hp2 : p.2 ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)) :
    Metric.ball p (jetDelta B) ⊆ layerOuterDomain Φ := by
  intro p' hp'
  have hdist : ‖p' - p‖ < jetDelta B := by
    rw [Metric.mem_ball, dist_eq_norm] at hp'
    exact hp'
  have hq_diff : ‖p'.1 - p.1‖ ≤ ‖p' - p‖ := norm_fst_le (p' - p)
  have hw1_diff : ‖p'.2.1 - p.2.1‖ ≤ ‖p' - p‖ :=
    (norm_fst_le (p' - p).2).trans (norm_snd_le (p' - p))
  have hw2_diff : ‖p'.2.2.1 - p.2.2.1‖ ≤ ‖p' - p‖ :=
    ((norm_fst_le (p' - p).2.2).trans (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hw3_diff : ‖p'.2.2.2.1 - p.2.2.2.1‖ ≤ ‖p' - p‖ :=
    (((norm_fst_le (p' - p).2.2.2).trans (norm_snd_le (p' - p).2.2)).trans
      (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hw4_diff : ‖p'.2.2.2.2 - p.2.2.2.2‖ ≤ ‖p' - p‖ :=
    (((norm_snd_le (p' - p).2.2.2).trans (norm_snd_le (p' - p).2.2)).trans
      (norm_snd_le (p' - p).2)).trans (norm_snd_le (p' - p))
  have hq_ball : p'.1 ∈ Metric.ball q₀ 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖p'.1 - q₀‖ = ‖(p'.1 - p.1) + (p.1 - q₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p'.1 - p.1‖ + ‖p.1 - q₀‖ := norm_add_le _ _
    _ < jetDelta B + 1 / 2 := by linarith
    _ ≤ 1 / 2 + 1 / 2 := by linarith [jetDelta_le_half B]
    _ = 1 := by norm_num
  have hq_sec : p'.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
    Φ.sector_margin q₀ hq₀ hq_ball
  rcases hp2 with ⟨hp2_1, hp2_2, hp2_3, hp2_4⟩
  have hw1 : ‖p'.2.1‖ < 2 * B.amplitude := by
    calc ‖p'.2.1‖ = ‖p.2.1 + (p'.2.1 - p.2.1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖p.2.1‖ + ‖p'.2.1 - p.2.1‖ := norm_add_le _ _
    _ < 3 / 2 * B.amplitude + B.amplitude / 2 := by
      linarith [jetDelta_le_amp B]
    _ = 2 * B.amplitude := by ring
  have hw2 : ‖p'.2.2.1‖ < 2 * B.amplitude := by
    calc ‖p'.2.2.1‖ = ‖p.2.2.1 + (p'.2.2.1 - p.2.2.1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖p.2.2.1‖ + ‖p'.2.2.1 - p.2.2.1‖ := norm_add_le _ _
    _ < 3 / 2 * B.amplitude + B.amplitude / 2 := by
      linarith [jetDelta_le_amp B]
    _ = 2 * B.amplitude := by ring
  have hw3 : ‖p'.2.2.2.1 - (S.base.stateCenter : ℂ)‖ < 2 * B.inputRadius := by
    calc ‖p'.2.2.2.1 - (S.base.stateCenter : ℂ)‖ =
        ‖(p'.2.2.2.1 - p.2.2.2.1) + (p.2.2.2.1 - (S.base.stateCenter : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p'.2.2.2.1 - p.2.2.2.1‖ + ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ := norm_add_le _ _
    _ < B.inputRadius / 2 + 3 / 2 * B.inputRadius := by
      linarith [jetDelta_le_input B]
    _ = 2 * B.inputRadius := by ring
  have hw4 : ‖p'.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * B.parameterRadius := by
    calc ‖p'.2.2.2.2 - complexify S.base.parameterCenter‖ =
        ‖(p'.2.2.2.2 - p.2.2.2.2) + (p.2.2.2.2 - complexify S.base.parameterCenter)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p'.2.2.2.2 - p.2.2.2.2‖ + ‖p.2.2.2.2 - complexify S.base.parameterCenter‖ := norm_add_le _ _
    _ < B.parameterRadius / 2 + 3 / 2 * B.parameterRadius := by
      linarith [jetDelta_le_param B]
    _ = 2 * B.parameterRadius := by ring
  exact ⟨hq_sec, hw1, hw2, hw3, hw4⟩

private lemma layerComplexJet_bound_of_ball (Φ : LayerComplexPassage B) (C : LayerCertificate K S)
    {x : ℂ × LayerBoundedPoint S} {R : ℝ}
    (hball : Metric.ball x R ⊆ layerOuterDomain Φ)
    (word : List (Fin a)) {δ : ℝ} (hδ : 0 < δ)
    {y : ℂ × LayerBoundedPoint S} (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖layerComplexJet Φ C word y‖ ≤ max 0 Φ.outputBound * (jetBoundV C / δ) ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [layerComplexJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one] at hy ⊢
    have hy_outer : y ∈ layerOuterDomain Φ := hball hy
    exact (Φ.output_bounded y hy_outer).trans (le_max_right _ _)
  | cons j rest ih =>
    have hlen : ((((j :: rest).length : ℕ) : ℝ) : ℝ) = (rest.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hjetana : AnalyticOnNhd ℂ (layerComplexJet Φ C rest) (layerOuterDomain Φ) :=
      analyticOnNhd_layerComplexJet_outer Φ C rest
    have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hle_R : R - ((rest.length : ℝ) + 1) * δ ≤ R := by
      have : 0 ≤ ((rest.length : ℝ) + 1) * δ := by positivity
      linarith
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (lt_of_lt_of_le hmem0 hle_R)
    have hy_outer : y ∈ layerOuterDomain Φ := hball hUmem
    have hdiff : DifferentiableAt ℂ (layerComplexJet Φ C rest) y :=
      hjetana.differentiableOn.differentiableAt
        ((isOpen_layerOuterDomain Φ).mem_nhds hy_outer)
    have hstep : layerComplexJet Φ C (j :: rest) y =
        deriv (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j)) 0 := by
      change fderiv ℂ (layerComplexJet Φ C rest) y (jetDir C j) = _
      exact fderiv_slice_deriv (layerComplexJet Φ C rest) y (jetDir C j) hdiff
    rw [hstep]
    by_cases hv0 : jetDir C j = 0
    · rw [hv0]
      have hconst : (fun t : ℂ => layerComplexJet Φ C rest (y + t • (0 : ℂ × LayerBoundedPoint S))) =
          fun _ : ℂ => layerComplexJet Φ C rest y := by
        ext t; simp
      rw [hconst, deriv_const]
      simp only [norm_zero]
      have hM_nonneg : 0 ≤ max 0 Φ.outputBound := le_max_left _ _
      have hV_pos : 0 ≤ jetBoundV C / δ := div_nonneg (jetBoundV_pos C).le hδ.le
      have : 0 ≤ max 0 Φ.outputBound * (jetBoundV C / δ) ^ (j :: rest).length :=
        mul_nonneg hM_nonneg (pow_nonneg hV_pos _)
      exact this
    · have hv_pos : 0 < ‖jetDir C j‖ := norm_pos_iff.mpr hv0
      let ρ : ℝ := δ / ‖jetDir C j‖
      have hρ : 0 < ρ := div_pos hδ hv_pos
      have hSana : AnalyticOnNhd ℂ
          (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j))
          ((fun t : ℂ => y + t • jetDir C j) ⁻¹' (Metric.ball x R)) := by
        intro t ht
        have hline : AnalyticAt ℂ (fun u : ℂ => y + u • jetDir C j) t :=
          analyticAt_const.add
            ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (jetDir C j)).analyticAt t)
        have hpt' : y + t • jetDir C j ∈ layerOuterDomain Φ := hball ht
        have hcomp := AnalyticAt.comp (g := layerComplexJet Φ C rest)
          (f := fun u : ℂ => y + u • jetDir C j) (x := t)
          (hjetana _ hpt') hline
        simpa only [Function.comp_def] using hcomp
      have hsub : Metric.closedBall (0 : ℂ) ρ ⊆
          (fun t : ℂ => y + t • jetDir C j) ⁻¹' (Metric.ball x R) := by
        intro t ht
        have htnorm : ‖t‖ ≤ ρ := by
          rw [Metric.mem_closedBall, dist_zero_right] at ht
          exact ht
        have htri : dist (y + t • jetDir C j) x ≤ dist y x + ‖t‖ * ‖jetDir C j‖ := by
          have e2 : (y + t • jetDir C j) - x = (y - x) + t • jetDir C j := by abel
          calc dist (y + t • jetDir C j) x
              = ‖(y + t • jetDir C j) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + t • jetDir C j‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖t • jetDir C j‖ := norm_add_le _ _
            _ = dist y x + ‖t‖ * ‖jetDir C j‖ := by rw [dist_eq_norm, norm_smul]
        have hle_δ : ‖t‖ * ‖jetDir C j‖ ≤ δ := by
          calc ‖t‖ * ‖jetDir C j‖ ≤ ρ * ‖jetDir C j‖ :=
              mul_le_mul_of_nonneg_right htnorm (norm_nonneg _)
            _ = (δ / ‖jetDir C j‖) * ‖jetDir C j‖ := rfl
            _ = δ := div_mul_cancel₀ δ (ne_of_gt hv_pos)
        have he : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by ring
        have hdist_lt : dist (y + t • jetDir C j) x < R := by
          have : (0 : ℝ) ≤ (rest.length : ℝ) * δ := by positivity
          linarith [htri, hle_δ, hmem0, he]
        exact Metric.mem_ball.mpr hdist_lt
      have hdiffU : DifferentiableOn ℂ
          (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j))
          ((fun t : ℂ => y + t • jetDir C j) ⁻¹' (Metric.ball x R)) :=
        hSana.differentiableOn
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j))
          (Metric.ball (0 : ℂ) ρ) :=
        hdiffU.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
          ‖(fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j)) z‖ ≤
            max 0 Φ.outputBound * (jetBoundV C / δ) ^ rest.length := by
        intro z hz
        have hznorm : ‖z‖ = ρ := by
          rw [Metric.mem_sphere, dist_zero_right] at hz
          exact hz
        have hz_mul : ‖z‖ * ‖jetDir C j‖ = δ := by
          rw [hznorm]
          exact div_mul_cancel₀ δ (ne_of_gt hv_pos)
        have hzmem : y + z • jetDir C j ∈ Metric.ball x (R - rest.length * δ) := by
          apply Metric.mem_ball.mpr
          have htri : dist (y + z • jetDir C j) x ≤ dist y x + ‖z‖ * ‖jetDir C j‖ := by
            have e2 : (y + z • jetDir C j) - x = (y - x) + z • jetDir C j := by abel
            calc dist (y + z • jetDir C j) x
                = ‖(y + z • jetDir C j) - x‖ := dist_eq_norm _ _
              _ = ‖(y - x) + z • jetDir C j‖ := by rw [e2]
              _ ≤ ‖y - x‖ + ‖z • jetDir C j‖ := norm_add_le _ _
              _ = dist y x + ‖z‖ * ‖jetDir C j‖ := by rw [dist_eq_norm, norm_smul]
          rw [hz_mul] at htri
          have he : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by ring
          linarith [htri, hmem0, he]
        exact ih hzmem
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hρ hdiffCl hsphere
      have hV_le : ‖jetDir C j‖ / δ ≤ jetBoundV C / δ :=
        div_le_div_of_nonneg_right (jetDir_norm_le_V C j) hδ.le
      have hpow_succ : (jetBoundV C / δ) ^ rest.length * (jetBoundV C / δ) =
          (jetBoundV C / δ) ^ (rest.length + 1) := by
        rw [pow_succ]
      have hdiv_rho : (max 0 Φ.outputBound * (jetBoundV C / δ) ^ rest.length) / ρ =
          max 0 Φ.outputBound * ((jetBoundV C / δ) ^ rest.length * (‖jetDir C j‖ / δ)) := by
        dsimp [ρ]
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        have hv0' : ‖jetDir C j‖ ≠ 0 := ne_of_gt hv_pos
        field_simp
      have hstep_le : max 0 Φ.outputBound * ((jetBoundV C / δ) ^ rest.length * (‖jetDir C j‖ / δ)) ≤
          max 0 Φ.outputBound * (jetBoundV C / δ) ^ (rest.length + 1) := by
        rw [← hpow_succ]
        have hA : 0 ≤ max 0 Φ.outputBound := le_max_left _ _
        have hB : 0 ≤ (jetBoundV C / δ) ^ rest.length :=
          pow_nonneg (div_nonneg (jetBoundV_pos C).le hδ.le) _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_le hB) hA
      have hfinal : ‖deriv (fun t : ℂ => layerComplexJet Φ C rest (y + t • jetDir C j)) 0‖ ≤
          max 0 Φ.outputBound * (jetBoundV C / δ) ^ (j :: rest).length := by
        rw [List.length_cons]
        exact hcauchy.trans (hdiv_rho.le.trans hstep_le)
      exact hfinal

/-- The passage jets of a fixed word are bounded at points whose clock is within `1/2` of the passage sector and whose bounded arguments lie in the box of radii `3/2` times the library radii. -/
theorem LayerComplexPassage.exists_jet_bound (Φ : LayerComplexPassage B) (C : LayerCertificate K S)
    (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope, ∀ p : ℂ × LayerBoundedPoint S,
      ‖p.1 - q₀‖ < 1 / 2 →
      p.2 ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖layerComplexJet Φ C word p‖ ≤ M := by
  let δ₀ := jetDelta B
  have hδ₀ : 0 < δ₀ := jetDelta_pos B
  let δ := δ₀ / ((word.length : ℝ) + 1)
  have hδ : 0 < δ := div_pos hδ₀ (by positivity)
  let M := max 0 Φ.outputBound * (jetBoundV C / δ) ^ word.length
  use M
  intro q₀ hq₀ p hp1 hp2
  have hball : Metric.ball p δ₀ ⊆ layerOuterDomain Φ :=
    ball_subset_layerOuterDomain Φ hq₀ hp1 hp2
  have hdist : dist p p < δ₀ - (word.length : ℝ) * δ := by
    rw [dist_self]
    have he : δ₀ = ((word.length : ℝ) + 1) * δ := by
      dsimp [δ]
      have : ((word.length : ℝ) + 1) ≠ 0 := by positivity
      rw [mul_comm, div_mul_cancel₀ δ₀ this]
    have he2 : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by ring
    rw [he, he2]
    linarith
  have hp_mem : p ∈ Metric.ball p (δ₀ - (word.length : ℝ) * δ) := Metric.mem_ball.mpr hdist
  exact layerComplexJet_bound_of_ball Φ C hball word hδ hp_mem

end Hilbert16.OneRateLayers
