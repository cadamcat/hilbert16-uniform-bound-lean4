import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepDecay
import Hilbert16.OneRateLayers.Pending.AnalyticStepHolo
import Hilbert16.OneRateLayers.Pending.AnalyticStepReal
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.ConjAnalytic
import Hilbert16.OneRateLayers.Pending.CpowHalfNormSq
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.OneRateLayers.Pending.SqrtNear
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.BoxNear
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ThetaMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ThetaMotionPoly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedTaylorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Weighted prefix functions are diagonal restrictions on small bidisks

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}


private theorem freePart_motion (x₀ x : ComplexSpace (n + k)) :
    ‖complexFreePart x - complexFreePart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (x - x₀) (Fin.natAdd n i)

private theorem ordinaryPart_motion (x₀ x : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (x - x₀) (Fin.castAdd k i)

/-- Backgrounds are Lipschitz on the ball of radius `ρ` when the ball of radius `4ρ`
lies in the holomorphic domain. -/
private theorem background_motion_sharp {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (4 * ρ) ⊆ (stableBaseExtension D).domain) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w₀ : ComplexSpace n), w₀ ∈ Metric.ball (complexify b) ρ →
      ∀ (w : ComplexSpace n), ‖w - w₀‖ < ρ →
        ∀ l, ‖(stableBaseExtension D).background w l - (stableBaseExtension D).background w₀ l‖ ≤
          L * ‖w - w₀‖ := by
  obtain ⟨M, hM⟩ := exists_background_ball_bound (stableBaseExtension D) (ρ := 2 * ρ) (by positivity)
    (by
      have h2 : 2 * (2 * ρ) = 4 * ρ := by ring
      rw [h2]
      exact hball)
  refine ⟨max 0 (2 * M / ρ), le_max_left _ _, ?_⟩
  intro w₀ hw₀ w hw l
  have hw₀d : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀
  have hw₀2 : w₀ ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]; linarith
  have hdiff : DifferentiableOn ℂ (fun w => (stableBaseExtension D).background w l) (Metric.ball w₀ ρ) := by
    intro z hz
    have hz' : z ∈ (stableBaseExtension D).domain := by
      apply hball
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
        _ < 4 * ρ := by linarith
    exact ((stableBaseExtension D).background_analytic l z hz').differentiableWithinAt
  have hmaps : MapsTo (fun w => (stableBaseExtension D).background w l) (Metric.ball w₀ ρ)
      (Metric.closedBall ((stableBaseExtension D).background w₀ l) (2 * M)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz2 : z ∈ Metric.ball (complexify b) (2 * ρ) := by
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
    have h1 : ‖((stableBaseExtension D).background z l - (stableBaseExtension D).background w₀ l)‖ ≤
        ‖(stableBaseExtension D).background z l‖ + ‖(stableBaseExtension D).background w₀ l‖ :=
      norm_sub_le _ _
    have h2 := hM z hz2 l
    have h3 := hM w₀ hw₀2 l
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
    (show w ∈ Metric.ball w₀ ρ from by rw [Metric.mem_ball, dist_eq_norm]; exact hw)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- An ordinary extension is Lipschitz on the ball of radius `ρ` when it is analytic
on the doubled ball and bounded there. -/
private theorem ordinary_extension_lipschitz {f : Space n → ℝ} (o : FlagOrdinaryExtension E f)
    {ρ Kk : ℝ} (hρ : 0 < ρ) (hdom : Metric.ball (complexify b) (2 * ρ) ⊆ o.domain)
    (hK : ∀ w ∈ Metric.ball (complexify b) (2 * ρ), ‖o.value w‖ ≤ Kk) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w₀ : ComplexSpace n), w₀ ∈ Metric.ball (complexify b) ρ →
      ∀ (w : ComplexSpace n), ‖w - w₀‖ < ρ → ‖o.value w - o.value w₀‖ ≤ L * ‖w - w₀‖ := by
  refine ⟨max 0 (2 * Kk / ρ), le_max_left _ _, ?_⟩
  intro w₀ hw₀ w hw
  have hw₀d : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀
  have hw₀2 : w₀ ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]; linarith
  have hdiff : DifferentiableOn ℂ o.value (Metric.ball w₀ ρ) := by
    intro z hz
    have hz' : z ∈ o.domain := by
      apply hdom
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
    exact (o.analytic z hz').differentiableWithinAt
  have hmaps : MapsTo o.value (Metric.ball w₀ ρ) (Metric.closedBall (o.value w₀) (2 * Kk)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz2 : z ∈ Metric.ball (complexify b) (2 * ρ) := by
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
    have h1 : ‖o.value z - o.value w₀‖ ≤ ‖o.value z‖ + ‖o.value w₀‖ := norm_sub_le _ _
    have h2 := hK z hz2
    have h3 := hK w₀ hw₀2
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
    (show w ∈ Metric.ball w₀ ρ from by rw [Metric.mem_ball, dist_eq_norm]; exact hw)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Sharp motion of the scales from node `j` on: the bound is the input budget times
the polynomial factor `(4 (1 + Σ|c|) W)^m`. -/
private theorem flagScales_motion_sharp {W δ : ℝ} (hW : 1 ≤ W) (hδ : 0 ≤ δ) {j : ℕ} (hj : j < m)
    (x₀ x : ComplexSpace (n + k))
    (hZ : ∀ l : Fin m, j ≤ l.val → ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ W)
    (hB : ∀ l, ‖(stableBaseExtension D).background (complexOrdinaryPart x) l -
      (stableBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ δ)
    (hX : ‖complexFreePart x - complexFreePart x₀‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l : Fin m, j ≤ l.val →
      ‖flagScales (stableBaseExtension D) x l - flagScales (stableBaseExtension D) x₀ l‖ ≤
        δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m := by
  have h := flagScaleVector_perturb F ⟨j, hj⟩
    (B := (stableBaseExtension D).background (complexOrdinaryPart x₀))
    (B' := (stableBaseExtension D).background (complexOrdinaryPart x))
    (X := complexFreePart x₀) (X' := complexFreePart x) hW hδ
    (fun l hl => hZ l hl) (fun l => hB l) (fun l _ => by
      have := norm_le_pi_norm (complexFreePart x - complexFreePart x₀) l
      have hcomp : (complexFreePart x - complexFreePart x₀) l =
          complexFreePart x l - complexFreePart x₀ l := rfl
      rw [hcomp] at this
      exact this.trans hX) hsmall
  intro l hl
  exact h l hl

set_option maxHeartbeats 30000000 in
/-- Before the first index of `h₀`, the prefix function of a label after the leading node is, on complex balls of
radius `ε₀ (C₀ W)^{-(m+1)} (1 + |Z_i(x₀)|)^{-1}` about every point of the prefix domain whose scales from node `j` on are bounded
by `W ≥ 1`, have real parts of modulus at most `s`, whose late small arguments are bounded by `W` and whose leading
scale has modulus at least `η`, the diagonal
restriction of the polarized prefix function, holomorphic on the bidisk of the same radius and bounded there by
`M exp (c s)`. Source: `07-regular.tex:459–526,528–557`. -/
theorem stablePrefixWeighted_bidisk (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
          ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
          AnalyticOnNhd ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α)
            (Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)))) ∧
          (∀ x ∈ Metric.ball x₀ (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖))),
            stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x =
              stablePolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
          ∀ p ∈ Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖))),
            ‖stablePolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c * s) := by
  classical
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  have h2ρ : 0 < 2 * stableChartRadius A := by positivity
  set Yb := stableBaseChartData A with hYbdef
  set Y₂ := Yb.restrict (2 * stableChartRadius A) h2ρ with hY₂def
  have hj : j.val ≤ m := j.isLt.le
  set κ := stableCharge A α with hκdef
  set i := stableLeadNode A with hidef
  set A₀ := stableLeadCoeff A with hA₀def
  have hA₀pos : 0 < A₀ := stableLeadCoeff_pos A
  set p := stableProportion X C word κ with hpdef
  obtain ⟨hp0, hpG0⟩ := stableProportion_pos X C word κ
  have hp : 0 < p := by simpa [hpdef] using hp0
  set Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose with hGgdef
  have hGg : 0 < Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hpG : 8 * p * Gg ≤ 1 := by simpa [hpdef, hGgdef] using hpG0
  -- balls
  have hball : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    have h := ball_stableChartRadius A
    rw [show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
    exact h
  have hball4 : Metric.ball (complexify b) (4 * stableChartRadius A) ⊆ Yb.ordinaryDomain := by
    have h := ball_stableChartRadius A
    simpa using h
  have hballE : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ (stableBaseExtension D).domain :=
    fun w hw => (hball hw).1.1
  have hdomain4 : Metric.ball (complexify b) (4 * stableChartRadius A) ⊆ (stableBaseExtension D).domain :=
    fun w hw => (hball4 hw).1.1
  -- data bounds and constants of the interfaces
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound Yb h2ρ hball
  obtain ⟨K_B, hKB⟩ := exists_background_ball_bound (stableBaseExtension D) h2ρ hballE
  obtain ⟨C_late, hC_late1, hmot⟩ := stableLatePoint_motion A
  obtain ⟨κ₁, hκ₁, hθ⟩ := stableTheta_pointAt_motion_poly X C word Y₂ j.val K₀
  obtain ⟨C₁, hC₁, hlead⟩ := stableLeadScale_motion_rel A (stableBaseExtension D) j.val hσ
  -- Lipschitz constants on the fixed ball
  obtain ⟨Lb, hLb0, hLb⟩ := background_motion_sharp (D := D) hρ hdomain4
  have hKb : ∀ w ∈ Metric.ball (complexify b) (2 * stableChartRadius A), ‖Yb.clock.value w‖ ≤ K₀ := by
    intro w hw
    have hw4 : w ∈ Yb.ordinaryDomain := hball4 (Metric.ball_subset_ball (by linarith) hw)
    exact hK₀ w (StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hw4 hw)
  have hdomc : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆ Yb.clock.domain := by
    intro w hw
    exact (hball4 (Metric.ball_subset_ball (by linarith) hw)).1.2
  obtain ⟨Lc, hLc0, hLc⟩ := ordinary_extension_lipschitz (o := Y₂.clock) (Kk := K₀) hρ hdomc hKb
  -- the finite set of matching multi-indices and the Taylor constants
  have hfin := (stablePresentation X C word Y₂ 0 0).matches_finite j.val hj α
  have hβearly : ∀ β ∈ hfin.toFinset, ∀ t, β t ≠ 0 →
      (stablePresentation X C word Y₂ 0 0).Early j.val t :=
    fun β hβ t ht => by
      by_contra h
      exact ht ((hfin.mem_toFinset.mp hβ).1 t h)
  have hW4 : ∀ β : Fin (m + 3) → ℕ, ∃ Cb : ℝ, 0 ≤ Cb ∧ (β ∈ hfin.toFinset →
      ∀ (d : ℕ) (y : (Fin (m + 3) → ℂ) × ComplexSpace n), y.2 ∈ Y₂.ordinaryDomain →
        stableBoundedPointAt Y₂ y.2 ∈
          stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        (∀ t, (stablePresentation X C word Y₂ 0 0).Early j.val t → y.1 t = 0) →
        ‖stableTheta Y₂ y‖ ≤ 3 / 8 →
        ‖smallTaylorCoeff (stableValue X C word Y₂ κ d) y β‖ ≤
          Cb * (1 + d : ℝ) ^ (∑ t, β t) * Gg ^ (d + 1) * (d.factorial : ℝ) *
            (‖y.1 2‖ / ‖1 + stableTheta Y₂ y‖) ^ d) := by
    intro β
    by_cases hβ : β ∈ hfin.toFinset
    · obtain ⟨Cb, h0, h⟩ := stableValue_smallTaylorCoeff_bound_weighted X C word Y₂ κ j.val hl hσ hK₀ β
        (hβearly β hβ)
      exact ⟨Cb, h0, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hβ⟩
  choose Cβ hCβ0 hCβ using hW4
  -- exponents and constants
  set nν : Fin (m + 3) → ℝ := fun t => ∑ l, |stableExponent A t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (m + 3) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ =>
    mul_nonneg (by positivity) (hnν0 t)
  set c := ∑ β ∈ hfin.toFinset, cβ β with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun β _ => hcβ0 β
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    Finset.single_le_sum (f := fun β => cβ β) (fun β _ => hcβ0 β) hβ
  set Nn := ∑ β ∈ hfin.toFinset, ∑ t, β t with hNndef
  have hNβ : ∀ β ∈ hfin.toFinset, ∑ t, β t ≤ Nn := fun β hβ =>
    Finset.single_le_sum (f := fun β : Fin (m + 3) → ℕ => ∑ t, β t)
      (fun _ _ => Nat.zero_le _) hβ
  set K₁' := max 1 K₁ with hK₁'def
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  have hK₁'0 : 0 < K₁' := lt_of_lt_of_le zero_lt_one hK₁'1
  set Ct0 := ∑ β ∈ hfin.toFinset, Cβ β * K₁' ^ (∑ t, β t) with hCt0def
  have hCt00 : 0 ≤ Ct0 := Finset.sum_nonneg fun β _ =>
    mul_nonneg (hCβ0 β) (by positivity)
  obtain ⟨Sg, hSg⟩ := gevrey_weighted_sum_bound Gg p (A₀ * η) Nn hGg hp hpG (by positivity)
  set M := Ct0 * Real.exp c * max Sg 0 with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]; positivity
  set μ := min B.inputRadius (min B.inputRadius B.parameterRadius) / 2 with hμdef
  have hμ0 : 0 < μ := by
    have h2 := B.input_positive
    have h3 := B.parameter_positive
    rw [hμdef]; positivity
  -- the sharp motion scale
  set Sc := ∑ ip, ∑ l, |F.coefficient ip l| with hScdef
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Qw := 4 * (1 + Sc) with hQwdef
  have hQw1 : 1 ≤ Qw := by rw [hQwdef]; linarith only [hSc0]
  have hQw0 : 0 < Qw := lt_of_lt_of_le zero_lt_one hQw1
  set βm := Lb + Lc + 1 with hβmdef
  have hβm1 : 1 ≤ βm := by rw [hβmdef]; linarith
  have hβm0 : 0 < βm := lt_of_lt_of_le zero_lt_one hβm1
  set C₀ := max C_late (max (2 / stableChartRadius A) (max (βm * Qw ^ m + 1) 2)) with hC₀def
  have hC₀1 : 1 ≤ C₀ := le_trans hC_late1 (le_max_left _ _)
  have hC₀late : C_late ≤ C₀ := le_max_left _ _
  have hC₀ρ : 2 / stableChartRadius A ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀Q : βm * Qw ^ m + 1 ≤ C₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₀2 : 2 ≤ C₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₀pow : βm * Qw ^ m ≤ C₀ ^ (m + 1) := by
    have h1 : C₀ ^ 1 ≤ C₀ ^ (m + 1) := pow_le_pow_right₀ hC₀1 (by omega)
    have h2 : βm * Qw ^ m ≤ C₀ := by linarith
    calc βm * Qw ^ m ≤ C₀ := h2
      _ = C₀ ^ 1 := (pow_one _).symm
      _ ≤ C₀ ^ (m + 1) := h1
  -- the small radius parameter
  set ε₀ := min 1 (min μ (min (1 / κ₁) (min (1 / (24 * C₁)) (min (η / (24 * C₁))
    (min (Real.pi / (12 * p * A₀ * C₁)) (1 / (16 * κ₁ * βm * Qw ^ m))))))) with hε₀def
  have hε₀0 : 0 < ε₀ := by
    have h1 := Real.pi_pos
    refine lt_min one_pos (lt_min hμ0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ ≤ 1 / κ₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀C : ε₀ ≤ 1 / (24 * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀η : ε₀ ≤ η / (24 * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀π : ε₀ ≤ Real.pi / (12 * p * A₀ * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hε₀β : ε₀ ≤ 1 / (16 * κ₁ * βm * Qw ^ m) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨C₀, ε₀, M, c, hC₀1, hε₀0, hM0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx hηx hWxLate
  set Z₀ := ‖flagScales (stableChartExtension A) x₀ i‖ with hZ₀def
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hZ₀η : η ≤ Z₀ := hηx
  have hZ₀pos : 0 < Z₀ := lt_of_lt_of_le hη hZ₀η
  set εm := ε₀ / (1 + Z₀) with hεmdef
  have h1Z₀ : (0 : ℝ) < 1 + Z₀ := by positivity
  have hεm0 : 0 < εm := by rw [hεmdef]; positivity
  have hεm_le : εm ≤ ε₀ := by
    rw [hεmdef]
    exact div_le_self hε₀0.le (by linarith)
  have hεm1 : εm ≤ 1 := hεm_le.trans hε₀1
  set r := ε₀ / ((C₀ * W) ^ (m + 1) * (1 + Z₀)) with hrdef
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hpow_ge : C₀ ≤ (C₀ * W) ^ (m + 1) * (1 + Z₀) := by
    have h1 : C₀ ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := by
      have hbase : C₀ ≤ C₀ * W := le_mul_of_one_le_right hC₀pos.le hW
      exact pow_le_pow_left₀ hC₀pos.le hbase _
    have h2 : C₀ ≤ C₀ ^ (m + 1) := by
      simpa using pow_le_pow_right₀ hC₀1 (show 1 ≤ m + 1 by omega)
    have h3 : C₀ ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) * (1 + Z₀) := by
      have h4 : C₀ ^ (m + 1) * 1 ≤ (C₀ * W) ^ (m + 1) * (1 + Z₀) :=
        mul_le_mul h1 (by linarith : (1 : ℝ) ≤ 1 + Z₀) (by norm_num)
          (by positivity)
      linarith
    linarith
  have hr_le_C : r ≤ 1 / C₀ := by
    rw [hrdef, div_le_div_iff₀ (by positivity) hC₀pos]
    nlinarith only [hε₀1, hpow_ge, hC₀pos]
  have hr_le_rho : r ≤ stableChartRadius A := by
    have h1 : 1 / C₀ ≤ stableChartRadius A / 2 := by
      rw [div_le_div_iff₀ hC₀pos (by norm_num)]
      have h2 : 2 / stableChartRadius A ≤ C₀ := hC₀ρ
      rw [div_le_iff₀ hρ] at h2
      linarith
    linarith
  -- the motion budget of the poly theta lemma
  set εs := βm * r * (Qw * W) ^ m with hεsdef
  have hεs0 : 0 ≤ εs := by rw [hεsdef]; positivity
  have hεs_le : εs ≤ ε₀ / (W * (1 + Z₀)) := by
    have h1 : εs = (βm * Qw ^ m) * (r * W ^ m) := by
      rw [hεsdef, mul_pow]; ring
    rw [h1]
    calc (βm * Qw ^ m) * (r * W ^ m) ≤ C₀ ^ (m + 1) * (r * W ^ m) :=
          mul_le_mul_of_nonneg_right hC₀pow (by positivity)
      _ = ε₀ / (W * (1 + Z₀)) := by
          rw [hrdef]
          field_simp
          ring
  have hεs_le₀ : εs ≤ ε₀ := by
    have h1 : ε₀ / (W * (1 + Z₀)) ≤ ε₀ := by
      exact div_le_self hε₀0.le (by nlinarith only [hW, hZ₀pos.le])
    linarith
  have hεs1 : εs ≤ 1 := hεs_le₀.trans hε₀1
  have hβmr_εs : βm * r ≤ εs := by
    rw [hεsdef]
    have h1 : (1 : ℝ) ≤ (Qw * W) ^ m := one_le_pow₀ (by nlinarith only [hQw1, hW])
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβm0.le hr0.le)
    simpa only [mul_one] using hmul
  have hεs_C : εs * C₁ ≤ 1 := by
    have h1 : C₁ * εs ≤ C₁ * ε₀ := mul_le_mul_of_nonneg_left hεs_le₀ hC₁.le
    have h2 : C₁ * ε₀ ≤ 1 := by
      have h := hε₀C
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      linarith
    calc εs * C₁ = C₁ * εs := by ring
      _ ≤ C₁ * ε₀ := h1
      _ ≤ 1 := h2
  have hεs_κ : εs * κ₁ ≤ 1 := by
    have h1 : κ₁ * εs ≤ κ₁ * ε₀ := mul_le_mul_of_nonneg_left hεs_le₀ hκ₁.le
    have h2 : κ₁ * ε₀ ≤ 1 := by
      have h := hε₀κ
      rw [le_div_iff₀ hκ₁] at h
      linarith
    calc εs * κ₁ = κ₁ * εs := by ring
      _ ≤ κ₁ * ε₀ := h1
      _ ≤ 1 := h2
  have hεs_24 : C₁ * εs ≤ 1 / 24 := by
    have h1 : C₁ * εs ≤ C₁ * ε₀ := mul_le_mul_of_nonneg_left hεs_le₀ hC₁.le
    have h2 : C₁ * ε₀ ≤ 1 / 24 := by
      have h := hε₀C
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      linarith only [h]
    linarith
  have hΘsmall : κ₁ * εs * (1 + W) ≤ 1 / 8 := by
    have h1 : εs * (1 + W) ≤ ε₀ / (W * (1 + Z₀)) * (1 + W) :=
      mul_le_mul_of_nonneg_right hεs_le (by linarith)
    have h2 : ε₀ / (W * (1 + Z₀)) * (1 + W) ≤ ε₀ * 2 := by
      have hr1 : (1 + W) / (W * (1 + Z₀)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hW, hZ₀pos.le]
      have h3 : ε₀ * ((1 + W) / (W * (1 + Z₀))) ≤ ε₀ * 2 :=
        mul_le_mul_of_nonneg_left hr1 hε₀0.le
      calc ε₀ / (W * (1 + Z₀)) * (1 + W) = ε₀ * ((1 + W) / (W * (1 + Z₀))) := by
            field_simp
        _ ≤ ε₀ * 2 := h3
    have hq1 : (1 : ℝ) ≤ βm * Qw ^ m := by
      have : (1 : ℝ) ≤ Qw ^ m := one_le_pow₀ hQw1
      have hmul := mul_le_mul hβm1 this (by norm_num) hβm0.le
      simpa only [one_mul] using hmul
    have hκ₁ε : κ₁ * ε₀ ≤ 1 / 16 := by
      have h := hε₀β
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * κ₁ * βm * Qw ^ m)] at h
      nlinarith only [h, hκ₁.le, hβm0.le, hq1]
    have h12 := h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h12 hκ₁.le
    calc κ₁ * εs * (1 + W) = κ₁ * (εs * (1 + W)) := by ring
      _ ≤ κ₁ * (ε₀ * 2) := hmul
      _ = (κ₁ * ε₀) * 2 := by ring
      _ ≤ (1 / 16) * 2 := mul_le_mul_of_nonneg_right hκ₁ε (by norm_num)
      _ = 1 / 8 := by norm_num
  -- the constants of the series and the bidisk
  set Λ₀ := A₀ * Z₀ with hΛ₀def
  have hΛ₀η : A₀ * η ≤ Λ₀ := mul_le_mul_of_nonneg_left hZ₀η hA₀pos.le
  have hΛ₀pos : 0 < Λ₀ := by rw [hΛ₀def]; positivity
  set aa := 9 / 8 * p * Λ₀ with haadef
  set wgt : ℕ → ℝ := fun d =>
    if aa ≤ d then 2 * Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) else 2 with hwgtdef
  set T : ℕ → ℝ := fun d =>
    (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d with hTdef
  have hT0 : ∀ d, 0 ≤ T d := fun d => by rw [hTdef]; positivity
  set Ct := ∑ β ∈ hfin.toFinset, Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) with hCtdef
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun β _ => by
    have := hCβ0 β
    positivity
  have hCtM : Ct * max Sg 0 ≤ M * Real.exp (c * s) := by
    have h1 : Ct ≤ Ct0 * (Real.exp c * Real.exp (c * s)) := by
      rw [hCtdef, hCt0def, Finset.sum_mul]
      refine Finset.sum_le_sum fun β hβ => ?_
      have he : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
        rw [← Real.exp_add]
        have hlin : cβ β * (s + 1) ≤ c + c * s := by
          calc cβ β * (s + 1) ≤ c * (s + 1) :=
                mul_le_mul_of_nonneg_right (hcβc β hβ) (by linarith [hs])
            _ = c + c * s := by ring
        exact Real.exp_le_exp.mpr hlin
      calc Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)
          = Cβ β * K₁' ^ (∑ t, β t) * Real.exp (cβ β * (s + 1)) := by ring
        _ ≤ Cβ β * K₁' ^ (∑ t, β t) * (Real.exp c * Real.exp (c * s)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (hCβ0 β) (by positivity))
    calc Ct * max Sg 0 ≤ Ct0 * (Real.exp c * Real.exp (c * s)) * max Sg 0 :=
          mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
      _ = M * Real.exp (c * s) := by rw [hMdef]; ring
  have hwgt02 : ∀ d, 0 ≤ wgt d ∧ wgt d ≤ 2 := by
    intro d
    simp only [hwgtdef]
    split_ifs with had
    · refine ⟨by positivity, ?_⟩
      have h1 : Real.sinh (aa - d) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have h2 : Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h1)
      linarith
    · exact ⟨by norm_num, le_rfl⟩
  have hwdec : ∀ d : ℕ, aa ≤ d →
      wgt d ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) := by
    intro d hd
    have h : wgt d = 2 * Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) := by
      simp only [hwgtdef]
      exact if_pos hd
    rw [h]
  obtain ⟨hsumT, hSbound⟩ := hSg Λ₀ aa wgt hΛ₀η le_rfl hwgt02 hwdec
  have hsumT' : Summable (fun d : ℕ => T d * wgt d) := by
    have heq : (fun d : ℕ => T d * wgt d) = (fun d : ℕ =>
        (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d * wgt d) := by
      funext d
      rw [hTdef]
    rw [heq]
    exact hsumT
  -- the leading scale motion budget
  set δ_lead := C₁ * εs * Z₀ with hδleaddef
  have hSbound' : ∑' d : ℕ, T d * wgt d ≤ Sg := by
    have heq : (fun d : ℕ => T d * wgt d) = (fun d : ℕ =>
        (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d * wgt d) := by
      funext d
      rw [hTdef]
    rw [heq]
    exact hSbound
  have hδlead0 : 0 ≤ δ_lead := by
    rw [hδleaddef]
    exact mul_nonneg (mul_nonneg hC₁.le hεs0) hZ₀pos.le
  have hδZ : δ_lead ≤ Z₀ / 24 := by
    rw [hδleaddef]
    calc C₁ * εs * Z₀ ≤ (1 / 24) * Z₀ :=
          mul_le_mul_of_nonneg_right hεs_24 hZ₀pos.le
      _ = Z₀ / 24 := by ring
  have hδ_ε : δ_lead ≤ C₁ * ε₀ := by
    rw [hδleaddef]
    have h1 : C₁ * εs * Z₀ ≤ C₁ * εs * (1 + Z₀) := by
      have := hεs0
      exact mul_le_mul_of_nonneg_left (by linarith only [hZ₀pos]) (mul_nonneg hC₁.le hεs0)
    have h2 : C₁ * εs * (1 + Z₀) ≤ C₁ * (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) := by
      have h3 : εs * (1 + Z₀) ≤ (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) :=
        mul_le_mul_of_nonneg_right hεs_le (by linarith)
      calc C₁ * εs * (1 + Z₀) = C₁ * (εs * (1 + Z₀)) := by ring
        _ ≤ C₁ * ((ε₀ / (W * (1 + Z₀))) * (1 + Z₀)) :=
          mul_le_mul_of_nonneg_left h3 hC₁.le
        _ = C₁ * (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) := by ring
    have h4 : C₁ * (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) = C₁ * ε₀ / W := by
      field_simp
    have h5 : C₁ * ε₀ / W ≤ C₁ * ε₀ := div_le_self (by positivity) hW
    linarith
  have hδη : δ_lead ≤ η / 24 := by
    have h1 : C₁ * ε₀ ≤ η / 24 := by
      have h := hε₀η
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      linarith only [h]
    linarith
  have hδπ : 3 * p * A₀ * δ_lead ≤ Real.pi / 4 := by
    have h1 : 3 * p * A₀ * C₁ * ε₀ ≤ Real.pi / 4 := by
      have h := hε₀π
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 12 * p * A₀ * C₁)] at h
      nlinarith only [h]
    have h2 : 3 * p * A₀ * δ_lead ≤ 3 * p * A₀ * (C₁ * ε₀) := by
      have h3 : 0 ≤ 3 * p * A₀ := by positivity
      exact mul_le_mul_of_nonneg_left hδ_ε h3
    linarith only [h1, h2]
  -- the radius written with the coarse motion budget
  have hr_late : r ≤ εm / (C_late * W) ^ (m + 1) := by
    have h1 : (C_late * W) ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := by
      have hbase : C_late * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀late hW0.le
      exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ C_late * W) hbase (m + 1)
    have h2 : r ≤ ε₀ / ((C_late * W) ^ (m + 1) * (1 + Z₀)) := by
      rw [hrdef]
      exact div_le_div_of_nonneg_left hε₀0.le (by positivity)
        (mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ 1 + Z₀))
    refine h2.trans (le_of_eq ?_)
    rw [hεmdef, div_div]
    congr 1
    ring
  -- facts at the center
  have hx₀ord : complexOrdinaryPart x₀ ∈ Yb.ordinaryDomain ∩
      Metric.ball (complexify b) (stableChartRadius A) :=
    StableChartData.restrict_ordinaryDomain Yb _ hρ hx₀.1.1
  have hx₀Y : complexOrdinaryPart x₀ ∈ Y₂.ordinaryDomain :=
    StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hx₀ord.1
      (Metric.ball_subset_ball (by linarith) hx₀ord.2)
  have hx₀θ : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ < 1 / 4 :=
    hx₀.1.2.2.2
  have hx₀box : stableBoundedPointAt Yb (complexOrdinaryPart x₀) ∈
      stableBoundedBox S B.inputRadius B.parameterRadius := hx₀.2
  -- sharp facts for a point of the ball
  have hsharpBg : ∀ x, ‖x - x₀‖ < r → ∀ l,
      ‖(stableBaseExtension D).background (complexOrdinaryPart x) l -
        (stableBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ εs := by
    intro x hd l
    have hlt : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < r :=
      lt_of_le_of_lt (ordinaryPart_motion x₀ x) hd
    have h := hLb (complexOrdinaryPart x₀) hx₀ord.2 (complexOrdinaryPart x) (lt_of_lt_of_le hlt hr_le_rho) l
    have h2 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ βm * r := by
      have h3 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Lb * r :=
        mul_le_mul_of_nonneg_left hlt.le hLb0
      have h4 : Lb * r ≤ βm * r :=
        mul_le_mul_of_nonneg_right (by rw [hβmdef]; linarith) hr0.le
      linarith
    linarith [h, h2, hβmr_εs]
  have hsharpClk : ∀ x, ‖x - x₀‖ < r →
      ‖Y₂.clock.value (complexOrdinaryPart x) - Y₂.clock.value (complexOrdinaryPart x₀)‖ ≤ εs := by
    intro x hd
    have hlt : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < r :=
      lt_of_le_of_lt (ordinaryPart_motion x₀ x) hd
    have h := hLc (complexOrdinaryPart x₀) hx₀ord.2 (complexOrdinaryPart x) (lt_of_lt_of_le hlt hr_le_rho)
    have h2 : Lc * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ βm * r := by
      have h3 : Lc * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Lc * r :=
        mul_le_mul_of_nonneg_left hlt.le hLc0
      have h4 : Lc * r ≤ βm * r :=
        mul_le_mul_of_nonneg_right (by rw [hβmdef]; linarith) hr0.le
      linarith
    linarith [h, h2, hβmr_εs]
  have hsharpScales : ∀ x, ‖x - x₀‖ < r → ∀ l : Fin m, j.val ≤ l.val →
      ‖flagScales (stableBaseExtension D) x l - flagScales (stableBaseExtension D) x₀ l‖ ≤ εs := by
    intro x hd l hl'
    have hXsh : ‖complexFreePart x - complexFreePart x₀‖ ≤ βm * r := by
      have h1 : ‖complexFreePart x - complexFreePart x₀‖ ≤ ‖x - x₀‖ := freePart_motion x₀ x
      have hβmr : r ≤ βm * r := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hβm1 hr0.le
      have h2 : ‖x - x₀‖ ≤ βm * r := hd.le.trans hβmr
      linarith
    have hsmall : βm * r * (4 * (1 + ∑ i', ∑ l', |F.coefficient i' l'|) * W) ^ m ≤ 1 := by
      have h1 : εs ≤ 1 := hεs1
      simpa [hεsdef, hQwdef, hScdef] using h1
    have hBraw : ∀ l, ‖(stableBaseExtension D).background (complexOrdinaryPart x) l -
        (stableBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ βm * r := by
      intro l
      have hlt : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < r :=
        lt_of_le_of_lt (ordinaryPart_motion x₀ x) hd
      have h := hLb (complexOrdinaryPart x₀) hx₀ord.2 (complexOrdinaryPart x) (lt_of_lt_of_le hlt hr_le_rho) l
      have h2 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ βm * r := by
        have h3 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Lb * r :=
          mul_le_mul_of_nonneg_left hlt.le hLb0
        have h4 : Lb * r ≤ βm * r :=
          mul_le_mul_of_nonneg_right (by rw [hβmdef]; linarith) hr0.le
        linarith
      linarith
    have hbound := flagScales_motion_sharp (D := D) (F := F) hW (by positivity : 0 ≤ βm * r)
      (j := j.val) j.isLt x₀ x (fun l' hl'' => hWx l' (Fin.le_iff_val_le_val.mpr hl''))
      hBraw hXsh hsmall
    exact hbound l hl'
  -- the combined motion facts
  have hmotion : ∀ x, ‖x - x₀‖ < r →
      complexOrdinaryPart x ∈ Y₂.ordinaryDomain ∧
      stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (stableBaseExtension D) x l).re| ≤ s + 1) ∧
      x ∈ stableWideDomain X C word Y₂ j.val ∧
      ‖flagScales (stableBaseExtension D) x i - flagScales (stableBaseExtension D) x₀ i‖ ≤ δ_lead ∧
      (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (stableBaseExtension D) x l -
        flagScales (stableBaseExtension D) x₀ l‖ ≤ εs) ∧
      (∀ l, ‖(stableBaseExtension D).background (complexOrdinaryPart x) l -
        (stableBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ εs) ∧
      ‖Y₂.clock.value (complexOrdinaryPart x) - Y₂.clock.value (complexOrdinaryPart x₀)‖ ≤ εs := by
    intro x hd
    have hdC : ‖x - x₀‖ < εm / (C_late * W) ^ (m + 1) := lt_of_lt_of_le hd hr_late
    obtain ⟨hxo, hxb, hbpt, hbgc, hclkc, hscC, hfac⟩ :=
      hmot j W εm hW hεm0 hεm1 x₀ x hx₀ord.2 hWx hdC
    have hxY : complexOrdinaryPart x ∈ Y₂.ordinaryDomain :=
      StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hxo hxb
    have hbox : stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      mem_stableBoundedBox_of_near hx₀box (hbpt.trans (hεm_le.trans hε₀μ))
    have hssh := hsharpScales x hd
    have hbgsh := hsharpBg x hd
    have hclksh := hsharpClk x hd
    have hWxY : ∀ t : Fin (stablePresentation X C word Y₂ 0 0).count,
        ¬ (stablePresentation X C word Y₂ 0 0).Early j.val t →
        ‖((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀).1 t‖ ≤ W := by
      intro t ht
      exact hWxLate t ht
    have hθpoly := hθ W εs x₀ x hεs0 (by linarith : (0:ℝ) ≤ W) hεs_κ hWxY
      (fun l hl' => hssh l hl') hbgsh (hK₀ _ hx₀Y) hclksh
    have hθ38 : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 := by
      have hn := norm_sub_norm_le (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x))
        (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀))
      have hlt : κ₁ * εs * (1 + W) ≤ 1 / 8 := hΘsmall
      have h1 : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤
          ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ + 1 / 8 := by
        linarith
      linarith
    have hδ : ‖flagScales (stableBaseExtension D) x i - flagScales (stableBaseExtension D) x₀ i‖ ≤ δ_lead :=
      hlead εs x₀ x hεs0 hεs_C hbgsh hssh
    refine ⟨hxY, hbox, hθ38, ?_, ?_, hδ, hssh, hbgsh, hclksh⟩
    · intro l hl'
      have h1 := hsx l (Fin.le_iff_val_le_val.mpr hl')
      have h2 := hscC l (Fin.le_iff_val_le_val.mpr hl')
      have h3 : |(flagScales (stableBaseExtension D) x l).re -
          (flagScales (stableBaseExtension D) x₀ l).re| ≤ εm := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans h2
      have h4 := abs_sub_abs_le_abs_sub (flagScales (stableBaseExtension D) x l).re
        (flagScales (stableBaseExtension D) x₀ l).re
      have h5 : |(flagScales (stableBaseExtension D) x₀ l).re| ≤ s := h1
      have h5' : |(flagScales (stableBaseExtension D) x₀ l).re - 0| ≤ s := by simpa using h5
      linarith [hεm1]
    · exact ⟨hxY, hxY,
        stableBoundedBox_mono (by linarith [B.input_positive])
          (by linarith [B.parameter_positive]) hbox, by linarith [hθ38]⟩


  -- the holomorphic extension
  set Zi : ComplexSpace (n + k) → ℂ := fun x => flagScales (stableBaseExtension D) x i with hZidef
  have hZi0 : ‖Zi x₀‖ = Z₀ := rfl
  set sq : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    fun pr => (Zi pr.1 * star (Zi (star pr.2))) ^ (1 / 2 : ℂ) with hsqdef
  set Ψ : ℕ → ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    fun d pr => analyticStepC ((p : ℂ) * ((A₀ : ℂ) * sq pr) - d) with hΨdef
  set ext : ℕ → ComplexSpace (n + k) → ℂ :=
    fun d => (stablePresentation X C word Y₂ κ d).extract j.val hj α with hextdef
  have h2exp : stableExponent A (2 : Fin (m + 3)) = F.coefficient i := by
    simp [stableExponent, hidef, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
  have hnot2 : ¬ (stablePresentation X C word Y₂ 0 0).Early j.val (2 : Fin (m + 3)) := by
    change ¬ flagFirstIndex (stableExponent A (2 : Fin (m + 3))) < j.val
    rw [h2exp]
    exact not_lt.mpr (by simpa [stableInverseIndex, ← hidef] using hσ)
  have hy2 : ∀ x : ComplexSpace (n + k),
      ((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3)) =
        1 / ((A₀ : ℂ) * Zi x) := by
    intro x
    have h := stableArgument_two_eq X C word Y₂ x
    simp only [FlagPresentation.pointAt]
    rw [if_neg hnot2]
    exact h
  have hbi : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖pr.1 - x₀‖ < r ∧ ‖star pr.2 - x₀‖ < r := by
    intro pr hpr
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpr
    refine ⟨hpr.1, ?_⟩
    have h : star pr.2 - x₀ = star (pr.2 - star x₀) := by rw [star_sub, star_star]
    rw [h, norm_star]
    exact hpr.2
  -- the product of the leading scales is close to the squared modulus
  have hw : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      ‖Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2‖ ≤ 3 * δ_lead * Z₀ := by
    intro pr hpr
    obtain ⟨h1, h2⟩ := hbi pr hpr
    obtain ⟨-, -, -, -, -, hda, -, -, -⟩ := hmotion pr.1 h1
    obtain ⟨-, -, -, -, -, hdb, -, -, -⟩ := hmotion (star pr.2) h2
    have hda' : ‖Zi pr.1 - Zi x₀‖ ≤ δ_lead := hda
    have hdb' : ‖Zi (star pr.2) - Zi x₀‖ ≤ δ_lead := hdb
    have hZ : (Z₀ : ℂ) ^ 2 = Zi x₀ * star (Zi x₀) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hZi0]
      norm_cast
    have hexp : Zi pr.1 * star (Zi (star pr.2)) - Zi x₀ * star (Zi x₀) =
        (Zi pr.1 - Zi x₀) * star (Zi x₀) + Zi x₀ * star (Zi (star pr.2) - Zi x₀) +
          (Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀) := by
      rw [star_sub]; ring
    rw [hZ, hexp]
    have hn1 : ‖(Zi pr.1 - Zi x₀) * star (Zi x₀)‖ ≤ δ_lead * Z₀ := by
      rw [norm_mul, norm_star, hZi0]
      exact mul_le_mul_of_nonneg_right hda' hZ₀pos.le
    have hn2 : ‖Zi x₀ * star (Zi (star pr.2) - Zi x₀)‖ ≤ Z₀ * δ_lead := by
      rw [norm_mul, norm_star, hZi0]
      exact mul_le_mul_of_nonneg_left hdb' hZ₀pos.le
    have hn3 : ‖(Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀)‖ ≤ δ_lead * δ_lead := by
      rw [norm_mul, norm_star]
      exact mul_le_mul hda' hdb' (norm_nonneg _) hδlead0
    calc _ ≤ ‖(Zi pr.1 - Zi x₀) * star (Zi x₀) +
          Zi x₀ * star (Zi (star pr.2) - Zi x₀)‖ +
          ‖(Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀)‖ := norm_add_le _ _
      _ ≤ δ_lead * Z₀ + Z₀ * δ_lead + δ_lead * δ_lead := by
          have := norm_add_le ((Zi pr.1 - Zi x₀) * star (Zi x₀))
            (Zi x₀ * star (Zi (star pr.2) - Zi x₀))
          linarith
      _ ≤ 3 * δ_lead * Z₀ := by
        have hquad : δ_lead * δ_lead ≤ δ_lead * Z₀ / 24 := by
          calc δ_lead * δ_lead ≤ δ_lead * (Z₀ / 24) :=
                mul_le_mul_of_nonneg_left hδZ hδlead0
            _ = δ_lead * Z₀ / 24 := by ring
        have hdz : 0 ≤ δ_lead * Z₀ := mul_nonneg hδlead0 hZ₀pos.le
        calc δ_lead * Z₀ + Z₀ * δ_lead + δ_lead * δ_lead =
              2 * (δ_lead * Z₀) + δ_lead * δ_lead := by ring
          _ ≤ 2 * (δ_lead * Z₀) + (δ_lead * Z₀) / 24 := by
            calc 2 * (δ_lead * Z₀) + δ_lead * δ_lead =
                  δ_lead * δ_lead + 2 * (δ_lead * Z₀) := by ring
              _ ≤ (δ_lead * Z₀) / 24 + 2 * (δ_lead * Z₀) := add_le_add_left hquad _
              _ = 2 * (δ_lead * Z₀) + (δ_lead * Z₀) / 24 := by ring
          _ ≤ 3 * (δ_lead * Z₀) := by linarith only [hdz]
          _ = 3 * δ_lead * Z₀ := by ring
  have hsqb : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖sq pr - (Z₀ : ℂ)‖ ≤ 3 * δ_lead := by
    intro pr hpr
    have h := norm_cpow_half_sub_le (Zi pr.1 * star (Zi (star pr.2))) hZ₀pos
    calc ‖sq pr - (Z₀ : ℂ)‖ ≤ ‖Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2‖ / Z₀ := h
      _ ≤ 3 * δ_lead * Z₀ / Z₀ := by gcongr; exact hw pr hpr
      _ = 3 * δ_lead := by rw [mul_div_assoc, div_self hZ₀pos.ne', mul_one]
  have hvre : ∀ (z : ℂ) (d : ℕ), ((p : ℂ) * ((A₀ : ℂ) * z) - d).re = p * A₀ * z.re - d := by
    intro z d
    simp
    ring
  have hvim : ∀ (z : ℂ) (d : ℕ), ((p : ℂ) * ((A₀ : ℂ) * z) - d).im = p * A₀ * z.im := by
    intro z d
    simp
    ring
  have hvIm : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ∀ d : ℕ,
      |((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).im| ≤ Real.pi / 4 := by
    intro pr hpr d
    rw [hvim]
    have h1 : |(sq pr).im| ≤ 3 * δ_lead := by
      have h2 : (sq pr).im = (sq pr - (Z₀ : ℂ)).im := by simp
      rw [h2]
      exact (Complex.abs_im_le_norm _).trans (hsqb pr hpr)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp.le hA₀pos.le)]
    calc p * A₀ * |(sq pr).im| ≤ p * A₀ * (3 * δ_lead) := by gcongr
      _ = 3 * p * A₀ * δ_lead := by ring
      _ ≤ Real.pi / 4 := hδπ
  have hvRe : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ∀ d : ℕ,
      ((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).re ≤ aa - d := by
    intro pr hpr d
    rw [hvre]
    have h1 : (sq pr).re ≤ Z₀ + 3 * δ_lead := by
      have h2 : (sq pr).re = Z₀ + (sq pr - (Z₀ : ℂ)).re := by simp
      rw [h2]
      linarith [(Complex.re_le_norm _).trans (hsqb pr hpr)]
    have h2 : p * A₀ * (sq pr).re ≤ p * A₀ * (Z₀ + 3 * δ_lead) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hp.le hA₀pos.le)
    have h3 : p * A₀ * (Z₀ + 3 * δ_lead) ≤ aa := by
      rw [haadef, hΛ₀def]
      have hδsmall : 3 * δ_lead ≤ Z₀ / 8 := by linarith only [hδZ]
      have hZsmall : Z₀ + 3 * δ_lead ≤ 9 / 8 * Z₀ := by linarith only [hδsmall]
      calc p * A₀ * (Z₀ + 3 * δ_lead) ≤ p * A₀ * (9 / 8 * Z₀) :=
            mul_le_mul_of_nonneg_left hZsmall (mul_nonneg hp.le hA₀pos.le)
        _ = 9 / 8 * p * (A₀ * Z₀) := by ring
        _ = 9 / 8 * p * Λ₀ := by rw [hΛ₀def]
    linarith
  have hΨb : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ∀ d : ℕ, ‖Ψ d pr‖ ≤ wgt d := by
    intro pr hpr d
    have him : |((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).im| ≤ Real.pi / 4 := hvIm pr hpr d
    simp only [hΨdef, hwgtdef]
    split_ifs with had
    · have hre := hvRe pr hpr d
      refine (norm_analyticStepC_le_of_re_nonpos him (by linarith)).trans ?_
      gcongr
      exact Real.sinh_le_sinh.mpr hre
    · exact norm_analyticStepC_le him
  -- the bounds of the extractions on the ball
  have hextb : ∀ x, ‖x - x₀‖ < r → ∀ d, ‖ext d x‖ ≤ Ct * T d := by
    intro x hd d
    obtain ⟨hxY, hbox, hθ38, hre, -, hδx, -, hbgx, -⟩ := hmotion x hd
    have hδx' : ‖Zi x - Zi x₀‖ ≤ δ_lead := hδx
    have hZxl : 23 / 24 * Z₀ ≤ ‖Zi x‖ := by
      have h1 := norm_sub_norm_le (Zi x₀) (Zi x)
      rw [norm_sub_rev (Zi x₀) (Zi x), hZi0] at h1
      linarith [hδx', hδZ]
    have hρb : ‖((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
        ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 2 / Λ₀ := by
      rw [hy2 x, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀pos.le]
      have h1 : 5 / 8 ≤ ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ := by
        have h := norm_sub_norm_le (1 : ℂ)
          (-(stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)))
        rw [sub_neg_eq_add, norm_one, norm_neg] at h
        linarith
      have hpos : 0 < A₀ * ‖Zi x‖ * ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ :=
        mul_pos (mul_pos hA₀pos (by linarith [hZxl, hZ₀pos])) (by linarith [h1])
      rw [div_div, div_le_div_iff₀ hpos hΛ₀pos]
      have hprod : (23 / 24 * Z₀) * (5 / 8) ≤ ‖Zi x‖ *
          ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ :=
        mul_le_mul hZxl h1 (by norm_num) (norm_nonneg _)
      rw [hΛ₀def]
      nlinarith only [hprod, mul_le_mul_of_nonneg_left hprod hA₀pos.le,
        mul_pos hA₀pos hZ₀pos]
    rw [show ext d x = (stablePresentation X C word Y₂ κ d).extract j.val hj α x from rfl,
      (stablePresentation X C word Y₂ κ d).extract_eq_sum j.val hj α hfin x, hCtdef,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t, (stablePresentation X C word Y₂ 0 0).Early j.val t →
        ((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 t = 0 := fun t ht => by
      simp only [FlagPresentation.pointAt]
      exact if_pos ht
    have hcoef := hCβ β hβ d ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) hxY hbox
      hearly hθ38
    have hpt : (stablePresentation X C word Y₂ κ d).pointAt j.val x =
        (stablePresentation X C word Y₂ 0 0).pointAt j.val x := rfl
    have hsh : ∀ t, ‖(stablePresentation X C word Y₂ κ d).shifted j.val t x‖ ≤
        Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le
        ((stableBaseExtension D).restrict (2 * stableChartRadius A) h2ρ) j.val (stableExponent A t) x
        (by linarith) (fun l hl => hre l hl))
        ((hK₁ _ hxY t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, (stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖(stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hpowN : (1 + d : ℝ) ^ (∑ t, β t) ≤ (1 + d : ℝ) ^ Nn :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (hNβ β hβ)
    have hρd : (‖((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
        ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖) ^ d ≤
          (2 / Λ₀) ^ d := pow_le_pow_left₀ (by positivity) hρb d
    have hcoefN : ‖smallTaylorCoeff (stablePresentation X C word Y₂ κ d).value
        ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) β‖ ≤
        Cβ β * (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d := by
      refine hcoef.trans ?_
      have hC := hCβ0 β
      have hG : (0 : ℝ) ≤ Gg ^ (d + 1) := pow_nonneg hGg.le _
      have hF : (0 : ℝ) ≤ (d.factorial : ℝ) := by positivity
      have hQ : (0 : ℝ) ≤ (1 + d : ℝ) ^ Nn := by positivity
      have hR : (0 : ℝ) ≤ (‖((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
          ‖1 + stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖) ^ d :=
        pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) d
      have hS : (0 : ℝ) ≤ (2 / Λ₀) ^ d := pow_nonneg (div_nonneg (by norm_num) hΛ₀pos.le) d
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowN hC) hG) hF) hρd hR
        (mul_nonneg (mul_nonneg (mul_nonneg hC hQ) hG) hF)
    rw [norm_mul, hpt]
    calc ‖smallTaylorCoeff (stablePresentation X C word Y₂ κ d).value
          ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) β‖ *
          ‖∏ t, (stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
        ≤ (Cβ β * (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d) *
            (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoefN hprod (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCβ0 β) (by positivity))
              (pow_nonneg hGg.le _)) (by positivity))
              (pow_nonneg (div_nonneg (by norm_num) hΛ₀pos.le) d))
      _ = Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) * T d := by
          rw [hTdef]; ring
  -- the diagonal series is holomorphic on the bidisk of radius `r`
  have hanal : AnalyticOnNhd ℂ (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
      ∑' d : ℕ, Ψ d pr * ext d pr.1) (Metric.ball (x₀, star x₀) r) := by
    refine analyticOnNhd_tsum_of_bound Metric.isOpen_ball (u := fun d => Ct * (T d * wgt d))
      (fun d pr hpr => ?_) (hsumT'.mul_left Ct) (fun d pr hpr => ?_)
    · obtain ⟨h1, h2⟩ := hbi pr hpr
      obtain ⟨hxY, -, -, -, hxU, -, -, -, -⟩ := hmotion pr.1 h1
      obtain ⟨hyY, -, -, -, -, -, -, -, -⟩ := hmotion (star pr.2) h2
      have hextA : AnalyticAt ℂ (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
          ext d pr.1) pr :=
        ((stableWidePresentation X C word Y₂ κ d).analyticOnNhd_extract j.val hj α pr.1 hxU).comp
          analyticAt_fst
      have hZiA : AnalyticAt ℂ Zi pr.1 :=
        analyticOnNhd_flagScales (stableBaseExtension D) i pr.1 hxY.1.1.1
      have hstarA : AnalyticAt ℂ (fun y => star (Zi (star y))) pr.2 :=
        analyticOnNhd_star_comp_star (analyticOnNhd_flagScales (stableBaseExtension D) i) pr.2
          hyY.1.1.1
      have hbase : AnalyticAt ℂ
          (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
            Zi pr.1 * star (Zi (star pr.2))) pr :=
        (hZiA.comp analyticAt_fst).mul (hstarA.comp analyticAt_snd)
      have hslit : Zi pr.1 * star (Zi (star pr.2)) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have h := hw pr hpr
        have h3 : |(Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2).re| ≤
            3 * δ_lead * Z₀ := (Complex.abs_re_le_norm _).trans h
        have h4 : ((Z₀ : ℂ) ^ 2).re = Z₀ ^ 2 := by norm_cast
        rw [Complex.sub_re, h4] at h3
        nlinarith only [abs_le.mp h3, hδZ, hZ₀pos]
      have hsqA : AnalyticAt ℂ sq pr := hbase.cpow analyticAt_const hslit
      have hvA : AnalyticAt ℂ (fun pr => (p : ℂ) * ((A₀ : ℂ) * sq pr) - d) pr :=
        (analyticAt_const.mul (analyticAt_const.mul hsqA)).sub analyticAt_const
      have hΨA : AnalyticAt ℂ (Ψ d) pr := by
        have him : |((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).im| ≤ Real.pi / 4 := hvIm pr hpr d
        have hstep : AnalyticAt ℂ analyticStepC ((p : ℂ) * ((A₀ : ℂ) * sq pr) - d) :=
          analyticOnNhd_analyticStepC _ (lt_of_le_of_lt him (by linarith [Real.pi_pos]))
        exact AnalyticAt.comp (g := analyticStepC)
          (f := fun pr => (p : ℂ) * ((A₀ : ℂ) * sq pr) - d) hstep hvA
      exact hΨA.mul hextA
    · obtain ⟨h1, -⟩ := hbi pr hpr
      rw [norm_mul]
      calc ‖Ψ d pr‖ * ‖ext d pr.1‖ ≤ wgt d * (Ct * T d) :=
            mul_le_mul (hΨb pr hpr d) (hextb _ h1 d) (norm_nonneg _) (hwgt02 d).1
        _ = Ct * (T d * wgt d) := by ring
  -- the diagonal series agrees with the polarized prefix function on the bidisk
  have hpol : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      stablePolarizedPrefix X C word A j.val j.isLt.le α pr = ∑' d : ℕ, Ψ d pr * ext d pr.1 := by
    intro pr _
    unfold stablePolarizedPrefix
    exact tsum_congr fun d => rfl
  -- the bound of the diagonal series on the bidisk
  have hbound : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      ‖∑' d : ℕ, Ψ d pr * ext d pr.1‖ ≤ M * Real.exp (c * s) := by
    intro pr hpr
    have hsum : Summable fun d => ‖Ψ d pr * ext d pr.1‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (hsumT'.mul_left Ct)
      obtain ⟨h1, -⟩ := hbi pr hpr
      rw [norm_mul]
      calc ‖Ψ d pr‖ * ‖ext d pr.1‖ ≤ wgt d * (Ct * T d) :=
            mul_le_mul (hΨb pr hpr d) (hextb _ h1 d) (norm_nonneg _) (hwgt02 d).1
        _ = Ct * (T d * wgt d) := by ring
    calc ‖∑' d, Ψ d pr * ext d pr.1‖ ≤ ∑' d, ‖Ψ d pr * ext d pr.1‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' d, Ct * (T d * wgt d) := by
          refine hsum.tsum_le_tsum (fun d => ?_) (hsumT'.mul_left Ct)
          obtain ⟨h1, -⟩ := hbi pr hpr
          rw [norm_mul]
          calc ‖Ψ d pr‖ * ‖ext d pr.1‖ ≤ wgt d * (Ct * T d) :=
                mul_le_mul (hΨb pr hpr d) (hextb _ h1 d) (norm_nonneg _) (hwgt02 d).1
            _ = Ct * (T d * wgt d) := by ring
      _ = Ct * ∑' d, T d * wgt d := tsum_mul_left
      _ ≤ Ct * max Sg 0 := by
          refine mul_le_mul_of_nonneg_left ?_ hCt0
          exact hSbound' |>.trans (le_max_left _ _)
      _ ≤ M * Real.exp (c * s) := hCtM
  refine ⟨?_, ?_, ?_⟩
  · exact AnalyticOnNhd.congr Metric.isOpen_ball hanal (fun pr hpr => (hpol pr hpr).symm)
  · intro x _hx
    have hval : stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α =
        stablePrefixValue X C word Y₂ j.val hj α := rfl
    rw [hval]
    show (∑' d : ℕ, stableBandWeight X C word A ((stableBaseExtension D).restrict (2 * stableChartRadius A) h2ρ) j.val κ d x * ext d x) =
      ∑' d, Ψ d (x, star x) * ext d x
    refine tsum_congr fun d => ?_
    congr 1
    have hsqx : sq (x, star x) = (‖Zi x‖ : ℂ) := by
      simp only [hsqdef, star_star]
      exact cpow_half_mul_star (Zi x)
    simp only [stableBandWeight, if_pos hσ, stableTruncationWeight, stableLeadModulus, hΨdef, hsqx]
    rw [← analyticStepC_ofReal]
    congr 1
    push_cast
    rfl
  · intro pr hpr
    rw [hpol pr hpr]
    exact hbound pr hpr


end Hilbert16.OneRateLayers
