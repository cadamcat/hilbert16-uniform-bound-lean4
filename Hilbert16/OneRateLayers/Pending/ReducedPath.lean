import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.Pending.DriftFieldRegular
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The holomorphic solution of the reduced drift
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem isOpen_reducedPolydisc (ρ r : ℝ) (J : ℕ) :
    IsOpen (reducedPolydisc ρ r J) := by
  have h1 : Continuous fun x : ℂ × ℂ × ℂ => ‖x.1‖ :=
    continuous_norm.comp continuous_fst
  have h2 : Continuous fun x : ℂ × ℂ × ℂ => ‖x.2.1‖ :=
    continuous_norm.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun x : ℂ × ℂ × ℂ => ‖x.2.2‖ :=
    continuous_norm.comp (continuous_snd.comp continuous_snd)
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const))

/- Proof sketch. From `chargeDrift_bounds N K` take `δ_D, M, L`; put `δ = min δ_D 1`, `ρ = min 1 (min (N.stateRadius / (2 * (|M| + 1))) (1 / (2 * (|L| + 1))))`. Apply `exists_analytic_volterra` with `P = (ℂ × ℂ × ℂ) × LayerBoundedPoint S`, `U = reducedPolydisc ρ' δ' J ×ˢ box` (open), `Ω = ball c (2 N.stateRadius)`, `y₀ = u`, `G x σ y = x.1.2.1 * chargeDrift N K J x.2 ((σ : ℂ), y, x.2.2.2.2) x.1.1 x.1.2.2` (analytic and continuous: `reducedDriftField_regular`), radius `N.stateRadius / 2` (`closedBall (u x) (N.stateRadius / 2) ⊆ Ω` since `‖u x - c‖ ≤ N.stateRadius / 4`), `M x σ = ‖x.1.2.1‖ * |M|`, `L x σ = ‖x.1.2.1‖ * |L|` (constants in `σ`; on `U`: `‖ζ‖ < 1`, `‖h‖ (J + 1) < δ' ≤ δ_D`, amplitudes `< 2 B.amplitude < N.fastRadius`, parameters `< 2 N.parameterRadius`), with `∫ M ≤ ρ |M| ≤ N.stateRadius / 2` and `∫ L ≤ 1/2`. -/
/-- For small clock-weighted layer exponential and inverse clock of size proportional to the inverse slow order, the balanced drift has a solution on the slow interval, holomorphic in the reduced variables and the bounded arguments, within half the state radius of its input. -/
theorem exists_reducedPath {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) (K : ℕ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (J : ℕ) (ρ' δ' : ℝ), ρ' ≤ ρ → δ' ≤ δ →
      ∀ u : (ℂ × ℂ × ℂ) × LayerBoundedPoint S → ℂ,
        AnalyticOnNhd ℂ u (reducedPolydisc ρ' δ' J ×ˢ
          layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) →
        (∀ x ∈ reducedPolydisc ρ' δ' J ×ˢ
          layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
          ‖u x - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius / 4) →
        ∃ y : (ℂ × ℂ × ℂ) × LayerBoundedPoint S → ℝ → ℂ,
          (∀ s ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun x => y x s) (reducedPolydisc ρ' δ' J ×ˢ
            layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))) ∧
          ContinuousOn (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℝ => y x.1 x.2)
            ((reducedPolydisc ρ' δ' J ×ˢ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
              (2 * B.parameterRadius)) ×ˢ Icc 0 1) ∧
          ∀ x ∈ reducedPolydisc ρ' δ' J ×ˢ
            layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
            ∀ s ∈ Icc (0 : ℝ) 1, ‖y x s - u x‖ ≤ N.stateRadius / 2 ∧
              y x s = u x + ∫ σ in (0 : ℝ)..s,
                x.1.2.1 * chargeDrift N K J x.2 ((σ : ℂ), y x σ, x.2.2.2.2) x.1.1 x.1.2.2 := by
  obtain ⟨δD, MD, LD, hδD, hD⟩ := chargeDrift_bounds (N := N) (K := K)
  set ρ : ℝ := min 1 (min (N.stateRadius / (2 * (|MD| + 1))) (1 / (2 * (|LD| + 1))))
    with hρdef
  set δ : ℝ := min δD 1 with hδdef
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min one_pos (lt_min (div_pos N.state_positive (by positivity))
      (div_pos one_pos (by positivity)))
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min hδD one_pos
  refine ⟨ρ, δ, hρ, hδ, ?_⟩
  intro J ρ' δ' hρ' hδ' u hu hdist
  have hρA : ρ ≤ N.stateRadius / (2 * (|MD| + 1)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hρB : ρ ≤ 1 / (2 * (|LD| + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ'1 : ρ' ≤ 1 := le_trans hρ' hρ1
  have hδD' : δ' ≤ δD := le_trans hδ' (min_le_left _ _)
  have hfast : 2 * B.amplitude ≤ N.fastRadius := by
    have h := B.amplitude_room
    have hle : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have ha := B.amplitude_positive
    linarith
  have hparam : 2 * B.parameterRadius ≤ 2 * N.parameterRadius := by
    have h := B.parameter_room
    have hle : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
        N.parameterRadius := le_trans (min_le_right _ _) (min_le_right _ _)
    have hp := B.parameter_positive
    have hn := N.parameter_positive
    linarith
  let G : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) → ℝ → ℂ → ℂ :=
    fun p σ y => p.1.2.1 * chargeDrift N K J p.2 ((σ : ℂ), y, p.2.2.2.2) p.1.1 p.1.2.2
  have hreg := reducedDriftField_regular (N := N) K J
  have hex := exists_analytic_volterra
    (P := (ℂ × ℂ × ℂ) × LayerBoundedPoint S)
    (U := reducedPolydisc ρ' δ' J ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
    (Ω := Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius))
    (y₀ := u) (G := G)
    ((isOpen_reducedPolydisc ρ' δ' J).prod (isOpen_layerBoundedBox S _ _ _))
    Metric.isOpen_ball hu
    (by
      -- analyticity in the parameters and the state
      intro σ hσ
      refine (hreg.1 σ hσ).mono ?_
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hp, hw⟩ := hx1
      obtain ⟨hζ, hQ, hh⟩ := hp
      obtain ⟨hwl, hwr, hwin, hwpar⟩ := hw
      refine ⟨lt_of_lt_of_le hwpar hparam, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx2
      exact hx2)
    (by
      -- joint continuity
      refine hreg.2.mono ?_
      intro x hx
      obtain ⟨hx1, hσ, hx2⟩ := hx
      obtain ⟨hp, hw⟩ := hx1
      obtain ⟨hζ, hQ, hh⟩ := hp
      obtain ⟨hwl, hwr, hwin, hwpar⟩ := hw
      refine ⟨lt_of_lt_of_le hwpar hparam, hσ, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx2
      exact hx2)
    (by linarith [N.state_positive] : (0 : ℝ) < N.stateRadius / 2)
    (by
      -- the closed ball of radius half the state radius stays in the state disk
      intro p hp z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_eq_norm]
      have h := hdist p hp
      calc ‖z - (S.base.stateCenter : ℂ)‖ ≤
          ‖z - u p‖ + ‖u p - (S.base.stateCenter : ℂ)‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub z (u p) (S.base.stateCenter : ℂ)
        _ ≤ N.stateRadius / 2 + N.stateRadius / 4 := by linarith
        _ < 2 * N.stateRadius := by linarith [N.state_positive])
    (M := fun p σ => ‖p.1.2.1‖ * |MD|)
    (L := fun p σ => ‖p.1.2.1‖ * |LD|)
    (by
      -- uniform bound
      intro p hp σ hσ y hy
      obtain ⟨hp, hw⟩ := hp
      obtain ⟨hζ, hQ, hh⟩ := hp
      obtain ⟨hwl, hwr, hwin, hwpar⟩ := hw
      have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have hhin : ‖p.1.2.2‖ * ((J : ℝ) + 1) < δ' := (lt_div_iff₀ hJpos).1 hh
      have hroom : ((σ : ℂ) ∈ layerTimeRoom (2 * N.timeRadius)) :=
        ⟨σ, hσ, by
          have : (0 : ℝ) < 2 * N.timeRadius := by linarith [N.time_positive]
          simpa using this⟩
      have hb := hD J p.2 p.1.1 p.1.2.2 p.2.2.2.2
        (lt_of_lt_of_le hwl hfast) (lt_of_lt_of_le hwr hfast)
        (le_of_lt (lt_of_lt_of_le hζ hρ'1))
        (le_of_lt (lt_of_lt_of_le hhin hδD')) (lt_of_lt_of_le hwpar hparam)
      change ‖p.1.2.1 * chargeDrift N K J p.2 ((σ : ℂ), y, p.2.2.2.2) p.1.1 p.1.2.2‖ ≤
        ‖p.1.2.1‖ * |MD|
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (hb.2.1 (σ : ℂ) hroom y hy) (le_abs_self MD)) (norm_nonneg _))
    (by
      -- state Lipschitz bound
      intro p hp σ hσ y hy y' hy'
      obtain ⟨hp, hw⟩ := hp
      obtain ⟨hζ, hQ, hh⟩ := hp
      obtain ⟨hwl, hwr, hwin, hwpar⟩ := hw
      have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have hhin : ‖p.1.2.2‖ * ((J : ℝ) + 1) < δ' := (lt_div_iff₀ hJpos).1 hh
      have hroom : ((σ : ℂ) ∈ layerTimeRoom (2 * N.timeRadius)) :=
        ⟨σ, hσ, by
          have : (0 : ℝ) < 2 * N.timeRadius := by linarith [N.time_positive]
          simpa using this⟩
      have hb := hD J p.2 p.1.1 p.1.2.2 p.2.2.2.2
        (lt_of_lt_of_le hwl hfast) (lt_of_lt_of_le hwr hfast)
        (le_of_lt (lt_of_lt_of_le hζ hρ'1))
        (le_of_lt (lt_of_lt_of_le hhin hδD')) (lt_of_lt_of_le hwpar hparam)
      change ‖p.1.2.1 * chargeDrift N K J p.2 ((σ : ℂ), y, p.2.2.2.2) p.1.1 p.1.2.2 -
          p.1.2.1 * chargeDrift N K J p.2 ((σ : ℂ), y', p.2.2.2.2) p.1.1 p.1.2.2‖ ≤
        (‖p.1.2.1‖ * |LD|) * ‖y - y'‖
      rw [← mul_sub, norm_mul]
      calc ‖p.1.2.1‖ * ‖chargeDrift N K J p.2 ((σ : ℂ), y, p.2.2.2.2) p.1.1 p.1.2.2 -
            chargeDrift N K J p.2 ((σ : ℂ), y', p.2.2.2.2) p.1.1 p.1.2.2‖ ≤
          ‖p.1.2.1‖ * (LD * ‖y - y'‖) :=
            mul_le_mul_of_nonneg_left (hb.2.2 (σ : ℂ) hroom y hy y' hy') (norm_nonneg _)
        _ ≤ ‖p.1.2.1‖ * (|LD| * ‖y - y'‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (le_abs_self LD) (norm_nonneg _)
        _ = (‖p.1.2.1‖ * |LD|) * ‖y - y'‖ := by ring)
    (by
      -- integrability and mass of the supremum bound
      intro p hp
      obtain ⟨hζ, hQ, hh⟩ := hp.1
      have hQle : ‖p.1.2.1‖ ≤ ρ := (le_of_lt hQ).trans hρ'
      have hfac : |MD| / (|MD| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [abs_nonneg MD]
      refine ⟨intervalIntegrable_const, ?_⟩
      have hInt : ∫ σ in (0 : ℝ)..1, ‖p.1.2.1‖ * |MD| = ‖p.1.2.1‖ * |MD| := by
        rw [intervalIntegral.integral_const]
        simp
      rw [hInt]
      calc ‖p.1.2.1‖ * |MD| ≤ (N.stateRadius / (2 * (|MD| + 1))) * |MD| :=
            mul_le_mul_of_nonneg_right (hQle.trans hρA) (abs_nonneg MD)
        _ = (N.stateRadius / 2) * (|MD| / (|MD| + 1)) := by
            field_simp
        _ ≤ (N.stateRadius / 2) * 1 :=
            mul_le_mul_of_nonneg_left hfac
              (by linarith [N.state_positive] : (0 : ℝ) ≤ N.stateRadius / 2)
        _ = N.stateRadius / 2 := by ring)
    (by
      -- integrability and mass of the Lipschitz bound
      intro p hp
      obtain ⟨hζ, hQ, hh⟩ := hp.1
      have hQle : ‖p.1.2.1‖ ≤ ρ := (le_of_lt hQ).trans hρ'
      have hfac : |LD| / (|LD| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [abs_nonneg LD]
      refine ⟨intervalIntegrable_const, ?_⟩
      have hInt : ∫ σ in (0 : ℝ)..1, ‖p.1.2.1‖ * |LD| = ‖p.1.2.1‖ * |LD| := by
        rw [intervalIntegral.integral_const]
        simp
      rw [hInt]
      calc ‖p.1.2.1‖ * |LD| ≤ (1 / (2 * (|LD| + 1))) * |LD| :=
            mul_le_mul_of_nonneg_right (hQle.trans hρB) (abs_nonneg LD)
        _ = (1 / 2) * (|LD| / (|LD| + 1)) := by
            field_simp
        _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hfac (by norm_num)
        _ = 1 / 2 := by ring)
  obtain ⟨v, hvana, hvcont, hveq, _⟩ := hex
  exact ⟨v, hvana, hvcont, fun x hx s hs =>
    ⟨(hveq x hx s hs).1, by simpa only [G] using (hveq x hx s hs).2⟩⟩

end Hilbert16.OneRateLayers
