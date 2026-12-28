import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Rooms
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. As `LayerComplexPassage.exists_jet_bound` (OneRateLayers/Pending/PassageJetBound.lean). Let
`δ₀ := min (1/2) (min (B.amplitude / 2) (min (B.inputRadius / 2) (B.parameterRadius / 2))) > 0` with
`B := mixedTreeSize G` (`B.amplitude_positive`, `B.input_positive`, `B.parameter_positive` of the library
bounds). For `p` as in the statement the ball `Metric.ball p δ₀` (max norm on the product) lies in
`mixedComparableDomain c₀ P.outerThreshold P.outerSlope (2 * P.ratioRadius) ×ˢ` the doubled box: the clock component is
within `1/2 + 1/2 = 1` of `q₀`, use `P.margin q₀ hq₀`; each coefficient component is within `δ₀ ≤ radius/2` of a point
of the `3/2` box (`mixedCoefficientBox`). There `Function.uncurry P.output` is analytic (`P.outer_analytic`) and bounded
by `P.outputBound` (`P.output_bounded`). `mixedComplexJet P C word` is the iterated `fderiv ℂ` of
`Function.uncurry P.output` in the fixed directions `v_j := mixedDirection (C.layout (Pi.single j 1))` (definition,
induction on `word`). Cauchy estimates for iterated directional derivatives (as `complexIndependentJet_bound_of_ball`,
`Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`, radius shares `δ₀ / (word.length + 1)`), with direction norms
`≤ V := 1 + ∑ j, ‖v_j‖`, give `‖mixedComplexJet P C word p‖ ≤ max 0 P.outputBound * (V * (word.length + 1) / δ₀) ^
word.length =: M`. -/
private lemma mixed_fderiv_slice_deriv (g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (y v : (ℂ × ℂ) × MixedCoefficientPoint S) (hg : DifferentiableAt ℂ g y) :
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
    rw [e0]
    exact hg
  have hcomp := fderiv_comp_deriv (f := fun t : ℂ => y + t • v) (x := 0)
    hg0 hline.differentiableAt
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  simpa only [Function.comp_def] using hcomp.symm

private def mixedJetOuterDomain (P : MixedComparablePassage G c₀) :
    Set (((ℂ × ℂ) × MixedCoefficientPoint S)) :=
  mixedComparableDomain c₀ P.outerThreshold P.outerSlope (2 * P.ratioRadius) ×ˢ
    mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
      (2 * (mixedTreeSize G).parameterRadius)

private lemma analyticOnNhd_mixedComplexJet_outer (P : MixedComparablePassage G c₀)
    (C : MixedCertificate K S) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedComplexJet P C word) (mixedJetOuterDomain P) := by
  induction word with
  | nil =>
      exact P.outer_analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (mixedComplexJet P C rest))
          (mixedJetOuterDomain P) := ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedComplexJet P C rest)) (mixedJetOuterDomain P) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      exact happly

private def mixedJetDelta (G : MixedTreeCoefficients S) : ℝ :=
  min (1 / 2 : ℝ) (min ((mixedTreeSize G).amplitude / 2)
    (min ((mixedTreeSize G).inputRadius / 2) ((mixedTreeSize G).parameterRadius / 2)))

private lemma mixedJetDelta_pos (G : MixedTreeCoefficients S) : 0 < mixedJetDelta G := by
  dsimp [mixedJetDelta]
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : 0 < (mixedTreeSize G).amplitude / 2 := by
    linarith [(mixedTreeSize G).amplitude_positive]
  have h3 : 0 < (mixedTreeSize G).inputRadius / 2 := by
    linarith [(mixedTreeSize G).input_positive]
  have h4 : 0 < (mixedTreeSize G).parameterRadius / 2 := by
    linarith [(mixedTreeSize G).parameter_positive]
  exact lt_min h1 (lt_min h2 (lt_min h3 h4))

private lemma mixedJetDelta_le_half (G : MixedTreeCoefficients S) :
    mixedJetDelta G ≤ 1 / 2 := min_le_left _ _

private lemma mixedJetDelta_le_amp (G : MixedTreeCoefficients S) :
    mixedJetDelta G ≤ (mixedTreeSize G).amplitude / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma mixedJetDelta_le_input (G : MixedTreeCoefficients S) :
    mixedJetDelta G ≤ (mixedTreeSize G).inputRadius / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

private lemma mixedJetDelta_le_param (G : MixedTreeCoefficients S) :
    mixedJetDelta G ≤ (mixedTreeSize G).parameterRadius / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

private def mixedJetDir (C : MixedCertificate K S) (j : Fin a) :
    (ℂ × ℂ) × MixedCoefficientPoint S :=
  mixedDirection (C.layout (Pi.single j 1))

private def mixedJetBoundV (C : MixedCertificate K S) : ℝ :=
  1 + ∑ j : Fin a, ‖mixedJetDir C j‖

private lemma mixedJetDir_norm_le_V (C : MixedCertificate K S) (j : Fin a) :
    ‖mixedJetDir C j‖ ≤ mixedJetBoundV C := by
  have he : ∑ i : Fin a, ‖mixedJetDir C i‖ = ‖mixedJetDir C j‖ +
      ∑ i ∈ Finset.univ.erase j, ‖mixedJetDir C i‖ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hpos : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖mixedJetDir C i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  dsimp [mixedJetBoundV]
  linarith

private lemma one_le_mixedJetBoundV (C : MixedCertificate K S) :
    1 ≤ mixedJetBoundV C := by
  dsimp [mixedJetBoundV]
  have : 0 ≤ ∑ j : Fin a, ‖mixedJetDir C j‖ :=
    Finset.sum_nonneg (fun j _ => norm_nonneg (mixedJetDir C j))
  linarith

private lemma mixedJetBoundV_pos (C : MixedCertificate K S) : 0 < mixedJetBoundV C := by
  linarith [one_le_mixedJetBoundV C]

private lemma ball_subset_mixedJetOuterDomain (P : MixedComparablePassage G c₀)
    {q₀ : ℂ × ℂ} (hq₀ : q₀ ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius)
    {p : (ℂ × ℂ) × MixedCoefficientPoint S} (hp1 : ‖p.1 - q₀‖ < 1 / 2)
    (hp2 : p.2 ∈ mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
      (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius)) :
    Metric.ball p (mixedJetDelta G) ⊆ mixedJetOuterDomain P := by
  intro p' hp'
  have hdist : ‖p' - p‖ < mixedJetDelta G := by
    rw [Metric.mem_ball, dist_eq_norm] at hp'
    exact hp'
  have hclock_diff : ‖p'.1 - p.1‖ ≤ ‖p' - p‖ := norm_fst_le (p' - p)
  have hq_diff : ‖p'.1 - q₀‖ < 1 := by
    calc ‖p'.1 - q₀‖ = ‖(p'.1 - p.1) + (p.1 - q₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p'.1 - p.1‖ + ‖p.1 - q₀‖ := norm_add_le _ _
      _ < mixedJetDelta G + 1 / 2 := by linarith
      _ ≤ 1 / 2 + 1 / 2 := by linarith [mixedJetDelta_le_half G]
      _ = 1 := by norm_num
  have hq_outer : p'.1 ∈ mixedComparableDomain c₀ P.outerThreshold P.outerSlope
      (2 * P.ratioRadius) :=
    P.margin q₀ hq₀ (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hq_diff))
  rcases hp2 with ⟨hp2_1, hp2_2, hp2_3, hp2_4⟩
  have hw1_diff : ‖p'.2.1 - p.2.1‖ ≤ ‖p' - p‖ :=
    (norm_fst_le (p' - p).2).trans (norm_snd_le (p' - p))
  have hw2_diff : ‖p'.2.2.1 - p.2.2.1‖ ≤ ‖p' - p‖ :=
    calc ‖((p' - p).2).2.1‖ ≤ ‖((p' - p).2).2‖ := norm_fst_le ((p' - p).2).2
      _ ≤ ‖(p' - p).2‖ := norm_snd_le (p' - p).2
      _ ≤ ‖p' - p‖ := norm_snd_le (p' - p)
  have hw3_diff : ‖p'.2.2.2.1 - p.2.2.2.1‖ ≤ ‖p' - p‖ :=
    calc ‖(((p' - p).2).2).2.1‖ ≤ ‖(((p' - p).2).2).2‖ :=
        norm_fst_le (((p' - p).2).2).2
      _ ≤ ‖((p' - p).2).2‖ := norm_snd_le ((p' - p).2).2
      _ ≤ ‖(p' - p).2‖ := norm_snd_le (p' - p).2
      _ ≤ ‖p' - p‖ := norm_snd_le (p' - p)
  have hw4_diff : ‖p'.2.2.2.2 - p.2.2.2.2‖ ≤ ‖p' - p‖ :=
    calc ‖(((p' - p).2).2).2.2‖ ≤ ‖(((p' - p).2).2).2‖ :=
        norm_snd_le (((p' - p).2).2).2
      _ ≤ ‖((p' - p).2).2‖ := norm_snd_le ((p' - p).2).2
      _ ≤ ‖(p' - p).2‖ := norm_snd_le (p' - p).2
      _ ≤ ‖p' - p‖ := norm_snd_le (p' - p)
  have hw1 : ‖p'.2.1‖ < 2 * (mixedTreeSize G).amplitude := by
    calc ‖p'.2.1‖ = ‖p.2.1 + (p'.2.1 - p.2.1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p.2.1‖ + ‖p'.2.1 - p.2.1‖ := norm_add_le _ _
      _ < 3 / 2 * (mixedTreeSize G).amplitude + (mixedTreeSize G).amplitude / 2 := by
        linarith [mixedJetDelta_le_amp G]
      _ = 2 * (mixedTreeSize G).amplitude := by ring
  have hw2 : ‖p'.2.2.1‖ < 2 * (mixedTreeSize G).amplitude := by
    calc ‖p'.2.2.1‖ = ‖p.2.2.1 + (p'.2.2.1 - p.2.2.1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p.2.2.1‖ + ‖p'.2.2.1 - p.2.2.1‖ := norm_add_le _ _
      _ < 3 / 2 * (mixedTreeSize G).amplitude + (mixedTreeSize G).amplitude / 2 := by
        linarith [mixedJetDelta_le_amp G]
      _ = 2 * (mixedTreeSize G).amplitude := by ring
  have hw3 : ‖p'.2.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * (mixedTreeSize G).inputRadius := by
    calc ‖p'.2.2.2.1 - (S.stateCenter : ℂ)‖ =
        ‖(p'.2.2.2.1 - p.2.2.2.1) + (p.2.2.2.1 - (S.stateCenter : ℂ))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖p'.2.2.2.1 - p.2.2.2.1‖ + ‖p.2.2.2.1 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
      _ < (mixedTreeSize G).inputRadius / 2 + 3 / 2 * (mixedTreeSize G).inputRadius := by
        linarith [mixedJetDelta_le_input G]
      _ = 2 * (mixedTreeSize G).inputRadius := by ring
  have hw4 : ‖p'.2.2.2.2 - complexify S.parameterCenter‖ <
      2 * (mixedTreeSize G).parameterRadius := by
    calc ‖p'.2.2.2.2 - complexify S.parameterCenter‖ =
        ‖(p'.2.2.2.2 - p.2.2.2.2) + (p.2.2.2.2 - complexify S.parameterCenter)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖p'.2.2.2.2 - p.2.2.2.2‖ + ‖p.2.2.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      _ < (mixedTreeSize G).parameterRadius / 2 + 3 / 2 * (mixedTreeSize G).parameterRadius := by
        linarith [mixedJetDelta_le_param G]
      _ = 2 * (mixedTreeSize G).parameterRadius := by ring
  exact ⟨hq_outer, ⟨hw1, hw2, hw3, hw4⟩⟩

private lemma mixedComplexJet_bound_of_ball (P : MixedComparablePassage G c₀)
    (C : MixedCertificate K S) {x : (ℂ × ℂ) × MixedCoefficientPoint S} {R : ℝ}
    (hball : Metric.ball x R ⊆ mixedJetOuterDomain P)
    (word : List (Fin a)) {δ : ℝ} (hδ : 0 < δ)
    {y : (ℂ × ℂ) × MixedCoefficientPoint S}
    (hy : y ∈ Metric.ball x (R - (word.length : ℝ) * δ)) :
    ‖mixedComplexJet P C word y‖ ≤
      max 0 P.outputBound * (mixedJetBoundV C / δ) ^ word.length := by
  induction word generalizing y with
  | nil =>
      simp only [mixedComplexJet, List.length_nil, Nat.cast_zero, zero_mul,
        sub_zero, pow_zero, mul_one] at hy ⊢
      rcases hball hy with ⟨hq, hbox⟩
      exact (P.output_bounded y.1 hq y.2 hbox).trans (le_max_right _ _)
  | cons j rest ih =>
      have hlen : ((((j :: rest).length : ℕ) : ℝ) : ℝ) =
          (rest.length : ℝ) + 1 := by
        rw [List.length_cons]
        push_cast
        ring
      rw [hlen] at hy
      have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ :=
        Metric.mem_ball.mp hy
      have hle_R : R - ((rest.length : ℝ) + 1) * δ ≤ R := by
        have hnonneg : (0 : ℝ) ≤ ((rest.length : ℝ) + 1) * δ := by positivity
        linarith
      have hUmem : y ∈ Metric.ball x R :=
        Metric.mem_ball.mpr (lt_of_lt_of_le hmem0 hle_R)
      have hy_outer : y ∈ mixedJetOuterDomain P := hball hUmem
      have hjetana : AnalyticOnNhd ℂ (mixedComplexJet P C rest) (mixedJetOuterDomain P) :=
        analyticOnNhd_mixedComplexJet_outer P C rest
      have hdiff : DifferentiableAt ℂ (mixedComplexJet P C rest) y :=
        (hjetana y hy_outer).differentiableAt
      have hstep : mixedComplexJet P C (j :: rest) y =
          deriv (fun t : ℂ => mixedComplexJet P C rest (y + t • mixedJetDir C j)) 0 := by
        change fderiv ℂ (mixedComplexJet P C rest) y (mixedJetDir C j) = _
        exact mixed_fderiv_slice_deriv (mixedComplexJet P C rest) y (mixedJetDir C j) hdiff
      rw [hstep]
      by_cases hv0 : mixedJetDir C j = 0
      · rw [hv0]
        have hconst :
            (fun t : ℂ => mixedComplexJet P C rest (y + t • (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) =
              fun _ : ℂ => mixedComplexJet P C rest y := by
          ext t
          simp
        rw [hconst, deriv_const]
        simp only [norm_zero]
        have hM_nonneg : 0 ≤ max 0 P.outputBound := le_max_left _ _
        have hV_pos : 0 ≤ mixedJetBoundV C / δ :=
          div_nonneg (mixedJetBoundV_pos C).le hδ.le
        have hnonneg :
            0 ≤ max 0 P.outputBound * (mixedJetBoundV C / δ) ^ (j :: rest).length :=
          mul_nonneg hM_nonneg (pow_nonneg hV_pos _)
        exact hnonneg
      · have hv_pos : 0 < ‖mixedJetDir C j‖ := norm_pos_iff.mpr hv0
        let ρ : ℝ := δ / ‖mixedJetDir C j‖
        have hρ : 0 < ρ := div_pos hδ hv_pos
        have hSana : AnalyticOnNhd ℂ
            (fun t : ℂ => mixedComplexJet P C rest (y + t • mixedJetDir C j))
            ((fun t : ℂ => y + t • mixedJetDir C j) ⁻¹' (Metric.ball x R)) := by
          intro t ht
          have hline : AnalyticAt ℂ
              (fun u : ℂ => y + u • mixedJetDir C j) t :=
            analyticAt_const.add
              ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
                (mixedJetDir C j)).analyticAt t)
          have hpt' : y + t • mixedJetDir C j ∈ mixedJetOuterDomain P := hball ht
          have hcomp := AnalyticAt.comp (g := mixedComplexJet P C rest)
            (f := fun u : ℂ => y + u • mixedJetDir C j) (x := t)
            (hjetana _ hpt') hline
          simpa only [Function.comp_def] using hcomp
        have hsub : Metric.closedBall (0 : ℂ) ρ ⊆
            (fun t : ℂ => y + t • mixedJetDir C j) ⁻¹' (Metric.ball x R) := by
          intro t ht
          have htnorm : ‖t‖ ≤ ρ := by
            rw [Metric.mem_closedBall, dist_zero_right] at ht
            exact ht
          have htri : dist (y + t • mixedJetDir C j) x ≤
              dist y x + ‖t‖ * ‖mixedJetDir C j‖ := by
            have e2 : (y + t • mixedJetDir C j) - x = (y - x) + t • mixedJetDir C j := by
              abel
            calc dist (y + t • mixedJetDir C j) x
                = ‖(y + t • mixedJetDir C j) - x‖ := dist_eq_norm _ _
              _ = ‖(y - x) + t • mixedJetDir C j‖ := by rw [e2]
              _ ≤ ‖y - x‖ + ‖t • mixedJetDir C j‖ := norm_add_le _ _
              _ = dist y x + ‖t‖ * ‖mixedJetDir C j‖ := by rw [dist_eq_norm, norm_smul]
          have hle_δ : ‖t‖ * ‖mixedJetDir C j‖ ≤ δ := by
            calc ‖t‖ * ‖mixedJetDir C j‖ ≤ ρ * ‖mixedJetDir C j‖ :=
                mul_le_mul_of_nonneg_right htnorm (norm_nonneg _)
              _ = (δ / ‖mixedJetDir C j‖) * ‖mixedJetDir C j‖ := rfl
              _ = δ := div_mul_cancel₀ δ (ne_of_gt hv_pos)
          have he : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by ring
          have hdist_lt : dist (y + t • mixedJetDir C j) x < R := by
            have hlen_nonneg : (0 : ℝ) ≤ (rest.length : ℝ) * δ := by positivity
            linarith [htri, hle_δ, hmem0, he]
          exact Metric.mem_ball.mpr hdist_lt
        have hdiffU : DifferentiableOn ℂ
            (fun t : ℂ => mixedComplexJet P C rest (y + t • mixedJetDir C j))
            ((fun t : ℂ => y + t • mixedJetDir C j) ⁻¹' (Metric.ball x R)) :=
          hSana.differentiableOn
        have hdiffCl : DiffContOnCl ℂ
            (fun t : ℂ => mixedComplexJet P C rest (y + t • mixedJetDir C j))
            (Metric.ball (0 : ℂ) ρ) := hdiffU.diffContOnCl_ball hsub
        have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
            ‖(fun t : ℂ => mixedComplexJet P C rest (y + t • mixedJetDir C j)) z‖ ≤
              max 0 P.outputBound * (mixedJetBoundV C / δ) ^ rest.length := by
          intro z hz
          have hznorm : ‖z‖ = ρ := by
            rw [Metric.mem_sphere, dist_zero_right] at hz
            exact hz
          have hz_mul : ‖z‖ * ‖mixedJetDir C j‖ = δ := by
            rw [hznorm]
            exact div_mul_cancel₀ δ (ne_of_gt hv_pos)
          have hzmem : y + z • mixedJetDir C j ∈
              Metric.ball x (R - (rest.length : ℝ) * δ) := by
            apply Metric.mem_ball.mpr
            have htri : dist (y + z • mixedJetDir C j) x ≤
                dist y x + ‖z‖ * ‖mixedJetDir C j‖ := by
              have e2 : (y + z • mixedJetDir C j) - x = (y - x) + z • mixedJetDir C j := by
                abel
              calc dist (y + z • mixedJetDir C j) x
                  = ‖(y + z • mixedJetDir C j) - x‖ := dist_eq_norm _ _
                _ = ‖(y - x) + z • mixedJetDir C j‖ := by rw [e2]
                _ ≤ ‖y - x‖ + ‖z • mixedJetDir C j‖ := norm_add_le _ _
                _ = dist y x + ‖z‖ * ‖mixedJetDir C j‖ := by rw [dist_eq_norm, norm_smul]
            rw [hz_mul] at htri
            have he : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by ring
            linarith [htri, hmem0, he]
          exact ih hzmem
        have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiffCl hsphere
        have hV_le : ‖mixedJetDir C j‖ / δ ≤ mixedJetBoundV C / δ :=
          div_le_div_of_nonneg_right (mixedJetDir_norm_le_V C j) hδ.le
        have hpow_succ : (mixedJetBoundV C / δ) ^ rest.length *
            (mixedJetBoundV C / δ) = (mixedJetBoundV C / δ) ^ (rest.length + 1) := by
          rw [pow_succ]
        have hdiv_ρ : (max 0 P.outputBound * (mixedJetBoundV C / δ) ^ rest.length) / ρ =
            max 0 P.outputBound *
              ((mixedJetBoundV C / δ) ^ rest.length * (‖mixedJetDir C j‖ / δ)) := by
          dsimp [ρ]
          have hδ0 : δ ≠ 0 := ne_of_gt hδ
          have hv0' : ‖mixedJetDir C j‖ ≠ 0 := ne_of_gt hv_pos
          field_simp
        have hstep_le : max 0 P.outputBound *
            ((mixedJetBoundV C / δ) ^ rest.length * (‖mixedJetDir C j‖ / δ)) ≤
              max 0 P.outputBound * (mixedJetBoundV C / δ) ^ (rest.length + 1) := by
          rw [← hpow_succ]
          have hA : 0 ≤ max 0 P.outputBound := le_max_left _ _
          have hB : 0 ≤ (mixedJetBoundV C / δ) ^ rest.length :=
            pow_nonneg (div_nonneg (mixedJetBoundV_pos C).le hδ.le) _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hV_le hB) hA
        have hfinal : ‖deriv
            (fun t : ℂ => mixedComplexJet P C rest (y + t • mixedJetDir C j)) 0‖ ≤
              max 0 P.outputBound * (mixedJetBoundV C / δ) ^ (j :: rest).length := by
          rw [List.length_cons]
          exact hcauchy.trans (hdiv_ρ.le.trans hstep_le)
        exact hfinal

/-- The jets of the continued passage are bounded uniformly at clock points within `1/2` of the comparable domain and
coefficient points of the `3/2` box. -/
theorem MixedComparablePassage.exists_jet_bound (P : MixedComparablePassage G c₀) (C : MixedCertificate K S)
    (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius,
      ∀ p : (ℂ × ℂ) × MixedCoefficientPoint S, ‖p.1 - q₀‖ < 1 / 2 →
      p.2 ∈ mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude) (3 / 2 * (mixedTreeSize G).inputRadius)
        (3 / 2 * (mixedTreeSize G).parameterRadius) →
        ‖mixedComplexJet P C word p‖ ≤ M := by
  let δ₀ := mixedJetDelta G
  have hδ₀ : 0 < δ₀ := mixedJetDelta_pos G
  let δ := δ₀ / ((word.length : ℝ) + 1)
  have hδ : 0 < δ := div_pos hδ₀ (by positivity)
  let M := max 0 P.outputBound * (mixedJetBoundV C / δ) ^ word.length
  use M
  intro q₀ hq₀ p hp1 hp2
  have hball : Metric.ball p δ₀ ⊆ mixedJetOuterDomain P :=
    ball_subset_mixedJetOuterDomain P hq₀ hp1 hp2
  have hdist : dist p p < δ₀ - (word.length : ℝ) * δ := by
    rw [dist_self]
    have he : δ₀ = ((word.length : ℝ) + 1) * δ := by
      dsimp [δ]
      have hne : ((word.length : ℝ) + 1) ≠ 0 := by positivity
      rw [mul_comm, div_mul_cancel₀ δ₀ hne]
    have he2 : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by ring
    rw [he, he2]
    linarith
  have hp_mem : p ∈ Metric.ball p (δ₀ - (word.length : ℝ) * δ) :=
    Metric.mem_ball.mpr hdist
  exact mixedComplexJet_bound_of_ball P C hball word hδ hp_mem

end Hilbert16.MixedLayers
