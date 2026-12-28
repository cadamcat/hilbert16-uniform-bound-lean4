import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeStripLeft
import Hilbert16.OneRateLayers.Pending.ChargeStripRight
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.Pending.DriftStrip
import Hilbert16.OneRateLayers.Pending.EndpointTransformBounds
import Hilbert16.OneRateLayers.Pending.FlowLipschitz
import Hilbert16.OneRateLayers.Pending.GronwallApprox
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Stability of the reduced output under raising the charge budget
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A real slow time in the unit interval lies in the complex slow-time room of any positive radius. -/
private theorem ofReal_mem_layerTimeRoom {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) ∈ layerTimeRoom r :=
  ⟨s, hs, by simpa using hr⟩

/-- The initial slow time lies in the complex slow-time room of any positive radius. -/
private theorem zero_mem_layerTimeRoom {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ layerTimeRoom r :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hr⟩

/-- The final slow time lies in the complex slow-time room of any positive radius. -/
private theorem one_mem_layerTimeRoom {r : ℝ} (hr : 0 < r) : (1 : ℂ) ∈ layerTimeRoom r :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hr⟩

/-- Arguments in the four-fold enlarged room of the normalization are admissible for its majorants. -/
private theorem mem_majorant_box {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {s y : ℂ} {η : ComplexSpace S.ordinaryDimension}
    (hs : s ∈ layerTimeRoom (4 * N.timeRadius))
    (hy : ‖y - (S.base.stateCenter : ℂ)‖ < 4 * N.stateRadius)
    (hη : ‖η - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius) :
    (s, y, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) :=
  ⟨hs, hy, hη⟩

/-- Along a continuous path in the state ball, the balanced drift is continuous in slow time. -/
private theorem continuousOn_chargeDrift_path {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {K J : ℕ} (w : LayerBoundedPoint S) (ζ h : ℂ)
    (η : ComplexSpace S.ordinaryDimension) {y : ℝ → ℂ}
    (hA : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => chargeDrift N K J w (x.1, x.2, η) ζ h)
      (layerTimeRoom (2 * N.timeRadius) ×ˢ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)))
    (hy : ContinuousOn y (Icc 0 1))
    (hyb : ∀ s ∈ Icc (0 : ℝ) 1, ‖y s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius) :
    ContinuousOn (fun σ : ℝ => chargeDrift N K J w ((σ : ℂ), y σ, η) ζ h) (Icc 0 1) := by
  have hc : ContinuousOn (fun σ : ℝ => ((σ : ℂ), y σ)) (Icc 0 1) :=
    (Complex.continuous_ofReal.continuousOn).prodMk hy
  have hmaps : MapsTo (fun σ : ℝ => ((σ : ℂ), y σ)) (Icc 0 1)
      (layerTimeRoom (2 * N.timeRadius) ×ˢ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) := by
    intro σ hσ
    show (σ : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) ∧
      y σ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)
    refine ⟨ofReal_mem_layerTimeRoom (by linarith [N.time_positive]) hσ, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hyb σ hσ, N.state_positive]
  have hcomp := ContinuousOn.comp
    (g := fun x : ℂ × ℂ => chargeDrift N K J w (x.1, x.2, η) ζ h) hA.continuousOn hc hmaps
  exact hcomp

/-- Integral Grönwall inequality on the unit interval for a nonnegative continuous function. -/
private theorem integral_gronwall_unit {φ : ℝ → ℝ} {A B : ℝ} (hφ0 : ∀ s, 0 ≤ φ s)
    (hφc : ContinuousOn φ (Icc 0 1)) (hB : 0 ≤ B)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ A + B * ∫ σ in (0 : ℝ)..s, φ σ) :
    φ 1 ≤ A * Real.exp B := by
  have hint : ∀ x ∈ Icc (0 : ℝ) 1, IntervalIntegrable φ MeasureTheory.volume 0 x := fun x hx =>
    (hφc.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
  have hder : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ => ∫ σ in (0 : ℝ)..u, φ σ) (φ x)
      (Icc 0 1) x := by
    intro x hx
    have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (hint x hx)
      (hφc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hφc x hx)
  have hG0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ σ in (0 : ℝ)..x, φ σ := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun σ _ => hφ0 σ
  have hder' : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ => ∫ σ in (0 : ℝ)..u, φ σ) (φ x)
      (Ici x) x := by
    intro x hx
    have hst : Icc (0 : ℝ) 1 ∈ nhdsWithin x (Ici x) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl)
    exact (hder x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin hst
  have hgc : ContinuousOn (fun u : ℝ => ∫ σ in (0 : ℝ)..u, φ σ) (Icc 0 1) :=
    fun x hx => (hder x hx).continuousWithinAt
  have key := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun u : ℝ => ∫ σ in (0 : ℝ)..u, φ σ) (f' := φ) (δ := 0) (K := B) (ε := A) (a := 0)
    (b := 1) hgc hder' (by simp) (fun x hx => by
      have hφx : ‖φ x‖ = φ x := Real.norm_of_nonneg (hφ0 x)
      have hGx : ‖∫ σ in (0 : ℝ)..x, φ σ‖ = ∫ σ in (0 : ℝ)..x, φ σ :=
        Real.norm_of_nonneg (hG0 x ⟨hx.1, hx.2.le⟩)
      show ‖φ x‖ ≤ B * ‖∫ σ in (0 : ℝ)..x, φ σ‖ + A
      rw [hφx, hGx]
      linarith [hφ x ⟨hx.1, hx.2.le⟩])
  have hG1 : ∫ σ in (0 : ℝ)..1, φ σ ≤ gronwallBound 0 B A 1 := by
    have h1 : ‖∫ σ in (0 : ℝ)..1, φ σ‖ ≤ gronwallBound 0 B A (1 - 0) :=
      key 1 ⟨zero_le_one, le_rfl⟩
    rw [Real.norm_of_nonneg (hG0 1 ⟨zero_le_one, le_rfl⟩), sub_zero] at h1
    exact h1
  have hφ1 := hφ 1 ⟨zero_le_one, le_rfl⟩
  have hBG : B * ∫ σ in (0 : ℝ)..1, φ σ ≤ B * gronwallBound 0 B A 1 :=
    mul_le_mul_of_nonneg_left hG1 hB
  rcases hB.eq_or_lt with h0 | hpos
  · rw [← h0] at hφ1 ⊢
    simpa using hφ1
  · have hBne : B ≠ 0 := hpos.ne'
    have hgb : gronwallBound 0 B A 1 = A / B * (Real.exp B - 1) := by
      rw [gronwallBound_of_K_ne_0 hBne]
      simp
    have hBA : B * (A / B) = A := by
      field_simp
    have hcancel : B * (A / B * (Real.exp B - 1)) = A * (Real.exp B - 1) := by
      rw [← mul_assoc, hBA]
    rw [hgb, hcancel] at hBG
    linarith

/- Proof sketch. Take `ρ, δ` from `reducedTransform_endpoint_bounds` and `chargeDrift_bounds` for both `K` and `K'` (shrunk: `ρ ≤ 1`, `ρ L ≤ 1/2`). Indices retained for `K'` but not for `K` have both charges `> K`; at `layerEndpointRight S w ζ` such a monomial is `e ^ m d ^ n ζ ^ B` with `B ≥ K + 1`, at `layerEndpointLeft` it carries `ζ ^ A` with `A ≥ K + 1`; finitely many fixed-side tails and the Gevrey bounds give `‖T_K - T_{K'}‖ ≤ C₀ ‖ζ‖ ^ (K + 1)` uniformly in the slow order for `‖h‖ (J + 1) ≤ δ`. The drifts differ by the balanced charges `k ∈ (K, K']`, carrying `ζ ^ (k - 1)`, so `‖Q (chargeDrift K' - chargeDrift K)‖ ≤ C₀ ‖Q‖ ‖ζ‖ ^ K ≤ C₀ (max ‖ζ‖ ‖Q‖) ^ (K + 1)`. Then as in `reduced_order_stability`: inputs by half-Lipschitz, paths by the integral inequality, output by `rectFlow_lipschitz`. -/
/-- For small layer exponentials and inverse clocks of size proportional to the inverse slow order, any two reduced inputs and drift solutions of charge budgets `K ≤ K'` in the state room give endpoint outputs differing by the next charge of the layer exponentials. -/
theorem reduced_charge_stability {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) {K K' : ℕ} (hK : K ≤ K') :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ J : ℕ,
      ∀ w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
      ∃ C : ℝ, ∀ p : ℂ × ℂ × ℂ, ‖p.1‖ < ρ → ‖p.2.1‖ < ρ → ‖p.2.2‖ * (J + 1) < δ →
      ∀ (u₁ u₂ : ℂ) (y₁ y₂ : ℝ → ℂ),
        w.2.2.1 = u₁ + chargeTransform N K J ((0 : ℂ), u₁, w.2.2.2) (layerEndpointRight S w p.1) p.2.2 →
        w.2.2.1 = u₂ + chargeTransform N K' J ((0 : ℂ), u₂, w.2.2.2) (layerEndpointRight S w p.1) p.2.2 →
        ContinuousOn y₁ (Icc 0 1) → ContinuousOn y₂ (Icc 0 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, y₁ s = u₁ +
          ∫ σ in (0 : ℝ)..s, p.2.1 * chargeDrift N K J w ((σ : ℂ), y₁ σ, w.2.2.2) p.1 p.2.2) →
        (∀ s ∈ Icc (0 : ℝ) 1, y₂ s = u₂ +
          ∫ σ in (0 : ℝ)..s, p.2.1 * chargeDrift N K' J w ((σ : ℂ), y₂ σ, w.2.2.2) p.1 p.2.2) →
        (∀ s ∈ Icc (0 : ℝ) 1, ‖y₁ s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius) →
        (∀ s ∈ Icc (0 : ℝ) 1, ‖y₂ s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius) →
        ‖R.flow ((1 : ℂ), y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, w.2.2.2)
            (layerEndpointLeft S w p.1) p.2.2, w.2.2.2) -
          R.flow ((1 : ℂ), y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, w.2.2.2)
            (layerEndpointLeft S w p.1) p.2.2, w.2.2.2)‖ ≤
          C * (max ‖p.1‖ ‖p.2.1‖) ^ (K + 1) := by
  obtain ⟨ρT, δT, hρT, hδT, hTK⟩ := reducedTransform_endpoint_bounds B hB K
  obtain ⟨ρT', δT', hρT', hδT', hTK'⟩ := reducedTransform_endpoint_bounds B hB K'
  obtain ⟨δD, _, LD, hδD, hDK⟩ := chargeDrift_bounds N K
  obtain ⟨δD', _, _, hδD', hDK'⟩ := chargeDrift_bounds N K'
  obtain ⟨LR, hLR0, hLR⟩ := rectFlow_lipschitz R
  obtain ⟨Lc, hLc0, hLcD⟩ : ∃ Lc : ℝ, 0 ≤ Lc ∧ LD ≤ Lc :=
    ⟨max LD 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min (min ρT ρT') 1) (1 / (Lc + 1)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min (min (min δT δT') δD) δD') 1 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρ]
    exact lt_min (lt_min (lt_min hρT hρT') one_pos) (div_pos one_pos (by linarith))
  have hδpos : 0 < δ := by
    rw [hδ]
    exact lt_min (lt_min (lt_min (lt_min hδT hδT') hδD) hδD') one_pos
  have hρT1 : ρ ≤ ρT := by
    rw [hρ]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρT1' : ρ ≤ ρT' := by
    rw [hρ]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρL : ρ * (Lc + 1) ≤ 1 := by
    have h1 : ρ ≤ 1 / (Lc + 1) := by rw [hρ]; exact min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h1
  have hδT1 : δ ≤ δT := by
    rw [hδ]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδT1' : δ ≤ δT' := by
    rw [hδ]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδD1 : δ ≤ δD := by
    rw [hδ]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδD1' : δ ≤ δD' := by
    rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; exact min_le_right _ _
  refine ⟨ρ, δ, hρpos, hδpos, ?_⟩
  intro J w hw
  have hwB := hw
  obtain ⟨CR, hCR0, hCR⟩ := chargeTransform_strip_right B hK J w hw
  obtain ⟨CL, hCL0, hCL⟩ := chargeTransform_strip_left B hK J w hw
  obtain ⟨CD, hCD0, hCD⟩ := chargeDrift_strip B hK J w hw
  obtain ⟨hw1, hw2, -, hw4⟩ := hw
  have hamp : 2 * B.amplitude < N.fastRadius := by
    have h1 := B.amplitude_room
    have h2 : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith [B.amplitude_positive]
  have hpar1 : 2 * B.parameterRadius ≤ 2 * N.parameterRadius := by
    have h1 := B.parameter_room
    have h2 : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
        N.parameterRadius := (min_le_right _ _).trans (min_le_right _ _)
    linarith [B.parameter_positive]
  have hpar2 : 2 * B.parameterRadius ≤ R.parameterRadius / 2 := by
    have h1 := B.parameter_room
    have h2 : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
        R.parameterRadius := (min_le_right _ _).trans (min_le_left _ _)
    linarith [B.parameter_positive, R.parameter_positive]
  have hwN1 : ‖w.1‖ < N.fastRadius := lt_trans hw1 hamp
  have hwN2 : ‖w.2.1‖ < N.fastRadius := lt_trans hw2 hamp
  refine ⟨LR * (3 / 2 * Real.exp 1 * (2 * CR + CD) + CL), ?_⟩
  intro p hp1 hp2 hp3 u₁ u₂ y₁ y₂ hu₁ hu₂ hc₁ hc₂ hy₁ hy₂ hb₁ hb₂
  set ζ := p.1 with hζdef
  set Q := p.2.1 with hQdef
  set h := p.2.2 with hhdef
  set η := w.2.2.2 with hηdef
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by
    have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    linarith
  have hζ1 : ‖ζ‖ ≤ 1 := (hp1.trans_le hρ1).le
  have hζT : ‖ζ‖ < ρT := hp1.trans_le hρT1
  have hζT' : ‖ζ‖ < ρT' := hp1.trans_le hρT1'
  have hh1 : ‖h‖ ≤ 1 := by
    have := le_mul_of_one_le_right (norm_nonneg h) hJ1
    linarith
  have hhT : ‖h‖ * ((J : ℝ) + 1) ≤ δT := hp3.le.trans hδT1
  have hhT' : ‖h‖ * ((J : ℝ) + 1) ≤ δT' := hp3.le.trans hδT1'
  have hhD : ‖h‖ * ((J : ℝ) + 1) ≤ δD := hp3.le.trans hδD1
  have hhD' : ‖h‖ * ((J : ℝ) + 1) ≤ δD' := hp3.le.trans hδD1'
  have hQL : ‖Q‖ * Lc ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hp2.le hLc0, hρL, hρpos]
  have hz4 : (0 : ℂ) ∈ layerTimeRoom (4 * N.timeRadius) :=
    zero_mem_layerTimeRoom (by linarith [N.time_positive])
  have hz2 : (0 : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) :=
    zero_mem_layerTimeRoom (by linarith [N.time_positive])
  have ho4 : (1 : ℂ) ∈ layerTimeRoom (4 * N.timeRadius) :=
    one_mem_layerTimeRoom (by linarith [N.time_positive])
  have ho2 : (1 : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) :=
    one_mem_layerTimeRoom (by linarith [N.time_positive])
  have hηN : ‖η - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius :=
    lt_of_lt_of_le hw4 hpar1
  have hηR : ‖η - complexify S.base.parameterCenter‖ ≤ R.parameterRadius / 2 :=
    (lt_of_lt_of_le hw4 hpar2).le
  have hη4 : ‖η - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius := by
    linarith [N.parameter_positive]
  -- Inputs: the slow-time-zero states lie in the state ball.
  have hy₁0 : y₁ 0 = u₁ := by
    rw [hy₁ 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, add_zero]
  have hy₂0 : y₂ 0 = u₂ := by
    rw [hy₂ 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, add_zero]
  have hu₁b : ‖u₁ - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
    have := hb₁ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hy₁0] at this
  have hu₂b : ‖u₂ - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
    have := hb₂ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hy₂0] at this
  have hu₁m : u₁ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [N.state_positive]
  have hu₂m : u₂ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [N.state_positive]
  -- Inputs: the difference of the inputs is controlled by the right-endpoint strip.
  have hu12 : ‖u₁ - u₂‖ ≤ 2 * (CR * ‖ζ‖ ^ (K + 1)) := by
    have hsplit : u₁ - u₂ =
        (chargeTransform N K' J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h -
          chargeTransform N K J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h) +
        (chargeTransform N K J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h -
          chargeTransform N K J ((0 : ℂ), u₁, η) (layerEndpointRight S w ζ) h) := by
      linear_combination hu₂ - hu₁
    have hstrip := hCR ((0 : ℂ), u₂, η) ζ h
      (mem_majorant_box N hz4 (by linarith [N.state_positive]) hη4) hζ1 hh1
    have hhalf := (hTK J w ζ h 0 u₂ u₁ hwB hζT hhT hz2 hu₂m hu₁m (layerEndpointRight S w ζ)
      (Set.mem_insert _ _)).2
    have htri := norm_add_le
      (chargeTransform N K' J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h -
        chargeTransform N K J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h)
      (chargeTransform N K J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h -
        chargeTransform N K J ((0 : ℂ), u₁, η) (layerEndpointRight S w ζ) h)
    rw [← hsplit] at htri
    rw [norm_sub_rev u₂ u₁] at hhalf
    linarith
  -- Paths: the difference of the two solutions obeys an integral Grönwall inequality.
  obtain ⟨hAn, -, hLip⟩ := hDK J w ζ h η hwN1 hwN2 hζ1 hhD hηN
  obtain ⟨hAn', -, -⟩ := hDK' J w ζ h η hwN1 hwN2 hζ1 hhD' hηN
  have hcont₁ := continuousOn_chargeDrift_path w ζ h η hAn hc₁ hb₁
  have hcont₂ := continuousOn_chargeDrift_path w ζ h η hAn' hc₂ hb₂
  have hg₁ : ContinuousOn (fun σ : ℝ => Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h)
      (Icc 0 1) := continuousOn_const.mul hcont₁
  have hg₂ : ContinuousOn (fun σ : ℝ => Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h)
      (Icc 0 1) := continuousOn_const.mul hcont₂
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, uIcc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := fun s hs =>
    uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, y₁ s - y₂ s = (u₁ - u₂) +
      ∫ σ in (0 : ℝ)..s, (Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
        Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h) := by
    intro s hs
    rw [hy₁ s hs, hy₂ s hs, intervalIntegral.integral_sub
      (hg₁.mono (hIcc s hs)).intervalIntegrable (hg₂.mono (hIcc s hs)).intervalIntegrable]
    ring
  have hpt : ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
        Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h‖ ≤
        ‖Q‖ * Lc * ‖y₁ σ - y₂ σ‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K) := by
    intro σ hσ
    have hσt : (σ : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) :=
      ofReal_mem_layerTimeRoom (by linarith [N.time_positive]) hσ
    have hσt4 : (σ : ℂ) ∈ layerTimeRoom (4 * N.timeRadius) :=
      ofReal_mem_layerTimeRoom (by linarith [N.time_positive]) hσ
    have hy1σ : y₁ σ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hb₁ σ hσ, N.state_positive]
    have hy2σ : y₂ σ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hb₂ σ hσ, N.state_positive]
    have hL := hLip σ hσt (y₁ σ) hy1σ (y₂ σ) hy2σ
    have hD := hCD ((σ : ℂ), y₂ σ, η) ζ h
      (mem_majorant_box N hσt4 (by linarith [hb₂ σ hσ, N.state_positive]) hη4) hζ1 hh1
    set F₁a := chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h with hF₁a
    set F₁b := chargeDrift N K J w ((σ : ℂ), y₂ σ, η) ζ h with hF₁b
    set F₂b := chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h with hF₂b
    have hdec : Q * F₁a - Q * F₂b = Q * (F₁a - F₁b) + Q * (F₁b - F₂b) := by ring
    have h1 : ‖Q * (F₁a - F₁b)‖ ≤ ‖Q‖ * Lc * ‖y₁ σ - y₂ σ‖ := by
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact hL.trans (mul_le_mul_of_nonneg_right hLcD (norm_nonneg _))
    have h2 : ‖Q * (F₁b - F₂b)‖ ≤ ‖Q‖ * (CD * ‖ζ‖ ^ K) := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_sub_rev]
      exact hD
    rw [hdec]
    linarith [norm_add_le (Q * (F₁a - F₁b)) (Q * (F₁b - F₂b))]
  have hφc : ContinuousOn (fun σ : ℝ => ‖y₁ σ - y₂ σ‖) (Icc 0 1) := (hc₁.sub hc₂).norm
  have hgron : ∀ s ∈ Icc (0 : ℝ) 1, ‖y₁ s - y₂ s‖ ≤
      (‖u₁ - u₂‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K)) + ‖Q‖ * Lc * ∫ σ in (0 : ℝ)..s, ‖y₁ σ - y₂ σ‖ := by
    intro s hs
    have hcontD : ContinuousOn (fun σ : ℝ => Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
        Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h) (Icc 0 1) := hg₁.sub hg₂
    have hI1 : IntervalIntegrable (fun σ : ℝ => ‖Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
        Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h‖) MeasureTheory.volume 0 s :=
      ((hcontD.norm).mono (hIcc s hs)).intervalIntegrable
    have hI2 : IntervalIntegrable (fun σ : ℝ => ‖Q‖ * Lc * ‖y₁ σ - y₂ σ‖ +
        ‖Q‖ * (CD * ‖ζ‖ ^ K)) MeasureTheory.volume 0 s :=
      (((continuousOn_const.mul hφc).add continuousOn_const).mono (hIcc s hs)).intervalIntegrable
    have hint1 : IntervalIntegrable (fun σ : ℝ => ‖Q‖ * Lc * ‖y₁ σ - y₂ σ‖)
        MeasureTheory.volume 0 s :=
      ((continuousOn_const.mul hφc).mono (hIcc s hs)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hs.1 hI1 hI2
      (fun σ hσ => hpt σ ⟨hσ.1, hσ.2.trans hs.2⟩)
    have hnorm : ‖∫ σ in (0 : ℝ)..s, (Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
        Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h)‖ ≤
        ∫ σ in (0 : ℝ)..s, ‖Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
          Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs.1
    have hsplit : ∫ σ in (0 : ℝ)..s, (‖Q‖ * Lc * ‖y₁ σ - y₂ σ‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K)) =
        ‖Q‖ * Lc * (∫ σ in (0 : ℝ)..s, ‖y₁ σ - y₂ σ‖) + (s - 0) * (‖Q‖ * (CD * ‖ζ‖ ^ K)) := by
      have hint2 : IntervalIntegrable (fun _ : ℝ => ‖Q‖ * (CD * ‖ζ‖ ^ K)) MeasureTheory.volume 0 s :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    have hc0 : 0 ≤ ‖Q‖ * (CD * ‖ζ‖ ^ K) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg hCD0 (pow_nonneg (norm_nonneg _) _))
    have hsc : (s - 0) * (‖Q‖ * (CD * ‖ζ‖ ^ K)) ≤ 1 * (‖Q‖ * (CD * ‖ζ‖ ^ K)) :=
      mul_le_mul_of_nonneg_right (by linarith [hs.2]) hc0
    have hdiff' := hdiff s hs
    have hn1 : ‖y₁ s - y₂ s‖ ≤ ‖u₁ - u₂‖ + ‖∫ σ in (0 : ℝ)..s, (Q * chargeDrift N K J w ((σ : ℂ), y₁ σ, η) ζ h -
        Q * chargeDrift N K' J w ((σ : ℂ), y₂ σ, η) ζ h)‖ := by
      rw [hdiff' ]
      exact norm_add_le _ _
    linarith
  -- Gronwall for the path difference, then the bound at slow time one.
  have hGron := integral_gronwall_unit (φ := fun σ : ℝ => ‖y₁ σ - y₂ σ‖)
    (A := ‖u₁ - u₂‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K)) (B := ‖Q‖ * Lc)
    (fun σ => norm_nonneg _) hφc (mul_nonneg (norm_nonneg _) hLc0) hgron
  have hA0 : 0 ≤ ‖u₁ - u₂‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K) :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hCD0 (pow_nonneg (norm_nonneg _) _)))
  have hGron1 : ‖y₁ 1 - y₂ 1‖ ≤ (‖u₁ - u₂‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K)) * Real.exp 1 :=
    hGron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hQL) hA0)
  have hy1m : y₁ 1 ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    have := hb₁ 1 ⟨zero_le_one, le_rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [N.state_positive]
  have hy2m : y₂ 1 ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    have := hb₂ 1 ⟨zero_le_one, le_rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [N.state_positive]
  have hmemL : layerEndpointLeft S w ζ ∈
      ({layerEndpointRight S w ζ, layerEndpointLeft S w ζ} :
        Set (ComplexSpace (layerFastDimension S))) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hTL := hTK J w ζ h 1 (y₁ 1) (y₂ 1) hwB hζT hhT ho2 hy1m hy2m (layerEndpointLeft S w ζ) hmemL
  have hTL' := hTK' J w ζ h 1 (y₂ 1) (y₂ 1) hwB hζT' hhT' ho2 hy2m hy2m (layerEndpointLeft S w ζ) hmemL
  have hstripL := hCL ((1 : ℂ), y₂ 1, η) ζ h
    (mem_majorant_box N ho4 (by linarith [hb₂ 1 ⟨zero_le_one, le_rfl⟩, N.state_positive]) hη4)
    hζ1 hh1
  have hab : ‖(y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h) -
      (y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)‖ ≤
      3 / 2 * ‖y₁ 1 - y₂ 1‖ + CL * ‖ζ‖ ^ (K + 1) := by
    have hsplit2 : (y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h) -
        (y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) =
        (y₁ 1 - y₂ 1) + (chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
          chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) -
        (chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h -
          chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) := by
      ring
    rw [hsplit2]
    have htriA := norm_sub_le ((y₁ 1 - y₂ 1) + (chargeTransform N K J ((1 : ℂ), y₁ 1, η)
        (layerEndpointLeft S w ζ) h - chargeTransform N K J ((1 : ℂ), y₂ 1, η)
          (layerEndpointLeft S w ζ) h))
      (chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h -
        chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)
    have htriB := norm_add_le (y₁ 1 - y₂ 1) (chargeTransform N K J ((1 : ℂ), y₁ 1, η)
        (layerEndpointLeft S w ζ) h - chargeTransform N K J ((1 : ℂ), y₂ 1, η)
          (layerEndpointLeft S w ζ) h)
    linarith [hTL.2, hstripL]
  -- Outputs: both endpoint outputs lie in the half state disk, where the flow is Lipschitz.
  have hac : ‖(y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h) -
      (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 := by
    have h1 := norm_add_le (y₁ 1 - (S.base.stateCenter : ℂ))
      (chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h)
    have e : (y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h) -
        (S.base.stateCenter : ℂ) = (y₁ 1 - (S.base.stateCenter : ℂ)) +
          chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h := by
      ring
    rw [e]
    linarith [hb₁ 1 ⟨zero_le_one, le_rfl⟩, hTL.1, N.state_inside, R.state_positive,
      N.state_positive]
  have hbc : ‖(y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) -
      (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 := by
    have h1 := norm_add_le (y₂ 1 - (S.base.stateCenter : ℂ))
      (chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)
    have e : (y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) -
        (S.base.stateCenter : ℂ) = (y₂ 1 - (S.base.stateCenter : ℂ)) +
          chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h := by
      ring
    rw [e]
    linarith [hb₂ 1 ⟨zero_le_one, le_rfl⟩, hTL'.1, N.state_inside, R.state_positive,
      N.state_positive]
  have hout := hLR η hηR _ _ hac hbc
  -- Assemble the constants: `‖ζ‖ ^ (K + 1)` and `‖Q‖ * ‖ζ‖ ^ K` are both bounded by the
  -- `(K + 1)`-st power of the larger of `‖ζ‖` and `‖Q‖`.
  have hX : ‖ζ‖ ^ (K + 1) ≤ (max ‖ζ‖ ‖Q‖) ^ (K + 1) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have hY : ‖Q‖ * ‖ζ‖ ^ K ≤ (max ‖ζ‖ ‖Q‖) ^ (K + 1) := by
    rw [pow_succ']
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (le_max_left _ _))
  have hA_le : ‖u₁ - u₂‖ + ‖Q‖ * (CD * ‖ζ‖ ^ K) ≤
      2 * (CR * ‖ζ‖ ^ (K + 1)) + CD * (max ‖ζ‖ ‖Q‖) ^ (K + 1) := by
    have e : ‖Q‖ * (CD * ‖ζ‖ ^ K) = CD * (‖Q‖ * ‖ζ‖ ^ K) := by ring
    rw [e]
    linarith [hu12, mul_le_mul_of_nonneg_left hY hCD0]
  have hE : ‖y₁ 1 - y₂ 1‖ ≤
      (2 * (CR * ‖ζ‖ ^ (K + 1)) + CD * (max ‖ζ‖ ‖Q‖) ^ (K + 1)) * Real.exp 1 :=
    hGron1.trans (mul_le_mul_of_nonneg_right hA_le (Real.exp_nonneg 1))
  have hX1 : CR * Real.exp 1 * ‖ζ‖ ^ (K + 1) ≤ CR * Real.exp 1 * (max ‖ζ‖ ‖Q‖) ^ (K + 1) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg hCR0 (Real.exp_nonneg 1))
  have hX2 : CL * ‖ζ‖ ^ (K + 1) ≤ CL * (max ‖ζ‖ ‖Q‖) ^ (K + 1) :=
    mul_le_mul_of_nonneg_left hX hCL0
  have hfin : ‖(y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h) -
      (y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)‖ ≤
      (3 / 2 * Real.exp 1 * (2 * CR + CD) + CL) * (max ‖ζ‖ ‖Q‖) ^ (K + 1) := by
    linarith [hab, hE, hX1, hX2]
  calc _ ≤ LR * ‖(y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h) -
        (y₂ 1 + chargeTransform N K' J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)‖ := hout
    _ ≤ LR * ((3 / 2 * Real.exp 1 * (2 * CR + CD) + CL) * (max ‖ζ‖ ‖Q‖) ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left hfin hLR0
    _ = _ := by ring

end Hilbert16.OneRateLayers
