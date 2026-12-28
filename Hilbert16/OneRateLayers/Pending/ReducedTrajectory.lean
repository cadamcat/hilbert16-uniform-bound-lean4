import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ComplexTrajectory
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.Pending.VolterraUnique
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The reduced drift solution in complex slow time
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/- Proof sketch. `chargeDrift_bounds N K` gives `δ₁ M L`. Put `r = N.timeRadius`, `R₀ = 2 * N.stateRadius`, `ρ₀ = N.stateRadius`, and `δ = min δ₁ (min (N.stateRadius / (2 * (1 + r) * (|M| + 1))) (1 / (2 * (1 + r) * (|L| + 1))))`. For `w` in the doubled box, `‖w.1‖, ‖w.2.1‖ < 2 * B.amplitude < N.fastRadius` and `‖η - c‖ < 2 * B.parameterRadius < 2 * N.parameterRadius` (`B.amplitude_room`, `B.parameter_room`). `G s y = p.2.1 * chargeDrift N K J w (s, y, η) p.1 p.2.2` is analytic on `layerTimeRoom r ×ˢ ball` (restrict the room `2 r`), `‖G‖ ≤ ‖p.2.1‖ * M`, Lipschitz `‖p.2.1‖ * L`. `u₀ = Y.input K J p w = Y.path K J p w 0` (`Y.path_equation` at `0`, `intervalIntegral.integral_same`), `‖u₀ - c‖ ≤ N.stateRadius` (`Y.path_states`). `exists_complex_trajectory` gives `U` (`0 ≤ ‖p.2.1‖ * M`: the drift bound holds at a point of the nonempty room and ball, so `0 ≤ M`). Agreement: `volterra_unique` with `Ω = ball c R₀`, `G' σ y = G σ y`, `u = Y.path K J p w` (`Y.path_continuous`, `Y.path_states`, `Y.path_equation`) and `v t = U t` (continuous: `HasDerivAt` at real points of the room; Volterra form from `HasDerivAt.comp_ofReal` and `intervalIntegral.integral_eq_sub_of_hasDerivAt`, integrand continuous). -/
/-- For small clock-weighted layer exponential and inverse clock of size proportional to `1 / J`, the reduced drift solution extends holomorphically to complex slow time on the slow-time room, stays in the doubled state ball, and agrees with the reduced path on the slow interval. -/
theorem LayerReducedSystem.exists_trajectory (Y : LayerReducedSystem Φ) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : ℕ) (p : ℂ × ℂ × ℂ) (w : LayerBoundedPoint S),
      p ∈ reducedPolydisc (Y.radius K) (Y.dummy K) J →
      w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
      ‖p.1‖ ≤ 1 → ‖p.2.1‖ < δ → ‖p.2.2‖ * (J + 1) ≤ δ →
      ∃ U : ℂ → ℂ, (∀ s ∈ layerTimeRoom N.timeRadius,
          HasDerivAt U (p.2.1 * chargeDrift N K J w (s, U s, w.2.2.2) p.1 p.2.2) s ∧
          ‖U s - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, U t = Y.path K J p w t := by
  obtain ⟨δ₁, M, L, hδ₁, hbounds⟩ := chargeDrift_bounds N K
  let δ := min δ₁ (min (N.stateRadius / (2 * (1 + N.timeRadius) * (|M| + 1)))
    (1 / (2 * (1 + N.timeRadius) * (|L| + 1))))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity [N.state_positive, N.time_positive, hδ₁]
  have hδ₁' : δ ≤ δ₁ := by
    dsimp [δ]
    exact min_le_left _ _
  have hδM : δ ≤ N.stateRadius /
      (2 * (1 + N.timeRadius) * (|M| + 1)) := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδL : δ ≤ 1 /
      (2 * (1 + N.timeRadius) * (|L| + 1)) := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hr : 0 < N.timeRadius := N.time_positive
  have htimeRoom : layerTimeRoom N.timeRadius ⊆ layerTimeRoom (2 * N.timeRadius) := by
    intro s hs
    rcases hs with ⟨t, ht, hdist⟩
    exact ⟨t, ht, lt_of_lt_of_le hdist (by linarith)⟩
  have hrealRoom : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ layerTimeRoom N.timeRadius := by
    intro t ht
    exact ⟨t, ht, by simpa using hr⟩
  have hamp : 2 * B.amplitude < N.fastRadius := by
    have hroom : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h16 : 16 * B.amplitude < N.fastRadius := lt_of_lt_of_le B.amplitude_room hroom
    linarith [B.amplitude_positive]
  have hparam : 2 * B.parameterRadius < 2 * N.parameterRadius := by
    have hroom : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
        N.parameterRadius := (min_le_right _ _).trans (min_le_right _ _)
    have h16 : 16 * B.parameterRadius < N.parameterRadius :=
      lt_of_lt_of_le B.parameter_room hroom
    nlinarith [B.parameter_positive, N.parameter_positive]
  refine ⟨δ, hδ, ?_⟩
  intro J p w hp hw hpNorm hpSmall hstep
  have hwbox := hw
  rcases hwbox with ⟨hw₁, hw₂, hw₃, hw₄⟩
  have hη : ‖w.2.2.2 - complexify S.base.parameterCenter‖ <
      2 * N.parameterRadius := lt_of_lt_of_le hw₄ (le_of_lt hparam)
  rcases hbounds J w p.1 p.2.2 (w.2.2.2) (lt_trans hw₁ hamp) (lt_trans hw₂ hamp) hpNorm
      (le_trans hstep hδ₁') hη with
    ⟨hDriftAnalytic, hDriftBound, hDriftLip⟩
  let Ω : Set ℂ := Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)
  let G : ℂ → ℂ → ℂ := fun s y =>
    p.2.1 * chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2
  let g : ℝ → ℂ → ℂ := fun s y => G (s : ℂ) y
  have hGanalytic : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => G x.1 x.2)
      (layerTimeRoom N.timeRadius ×ˢ Ω) := by
    have hsub : layerTimeRoom N.timeRadius ×ˢ Ω ⊆
        layerTimeRoom (2 * N.timeRadius) ×ˢ Ω := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨htimeRoom hs, hy⟩
    have hbase := hDriftAnalytic.mono hsub
    have hconst : AnalyticOnNhd ℂ (fun _ : ℂ × ℂ => p.2.1)
        (layerTimeRoom N.timeRadius ×ˢ Ω) := analyticOnNhd_const
    simpa [G] using hconst.mul hbase
  have hGM : ∀ s ∈ layerTimeRoom N.timeRadius, ∀ y ∈ Ω,
      ‖G s y‖ ≤ δ * |M| := by
    intro s hs y hy
    change ‖p.2.1 * chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2‖ ≤ _
    rw [norm_mul]
    calc
      ‖p.2.1‖ * ‖chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2‖ ≤
          δ * ‖chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt hpSmall) (norm_nonneg _)
      _ ≤ δ * |M| := by
        apply mul_le_mul_of_nonneg_left _ hδ.le
        exact (hDriftBound s (htimeRoom hs) y hy).trans (le_abs_self M)
  have hGL : ∀ s ∈ layerTimeRoom N.timeRadius, ∀ y ∈ Ω, ∀ y' ∈ Ω,
      ‖G s y - G s y'‖ ≤ δ * |L| * ‖y - y'‖ := by
    intro s hs y hy y' hy'
    change ‖p.2.1 * chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2 -
        p.2.1 * chargeDrift N K J w (s, y', w.2.2.2) p.1 p.2.2‖ ≤ _
    rw [← mul_sub, norm_mul]
    calc
      ‖p.2.1‖ * ‖chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2 -
          chargeDrift N K J w (s, y', w.2.2.2) p.1 p.2.2‖ ≤
          δ * ‖chargeDrift N K J w (s, y, w.2.2.2) p.1 p.2.2 -
            chargeDrift N K J w (s, y', w.2.2.2) p.1 p.2.2‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt hpSmall) (norm_nonneg _)
      _ ≤ δ * (L * ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left (hDriftLip s (htimeRoom hs) y hy y' hy') hδ.le
      _ ≤ δ * (|L| * ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)) hδ.le
      _ = δ * |L| * ‖y - y'‖ := by ring
  have hApos : 0 < 1 + N.timeRadius := by linarith
  have hMratio : |M| / (|M| + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith [abs_nonneg M]
  have hLratio : |L| / (|L| + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith [abs_nonneg L]
  have hMcoeff : 0 ≤ N.stateRadius / (2 * (1 + N.timeRadius)) :=
    div_nonneg N.state_positive.le (by positivity)
  have hLcoeff : 0 ≤ 1 / (2 * (1 + N.timeRadius)) :=
    div_nonneg (by norm_num) (by positivity)
  have hMplus : 0 < |M| + 1 := by positivity
  have hLplus : 0 < |L| + 1 := by positivity
  have hMsmall : (1 + N.timeRadius) * (δ * |M|) ≤ N.stateRadius / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hδM (abs_nonneg M)
    have hinner : δ * |M| ≤ N.stateRadius / (2 * (1 + N.timeRadius)) := by
      calc
        δ * |M| ≤ (N.stateRadius /
            (2 * (1 + N.timeRadius) * (|M| + 1))) * |M| := hmul
        _ = (N.stateRadius / (2 * (1 + N.timeRadius))) *
            (|M| / (|M| + 1)) := by field_simp [ne_of_gt hApos, ne_of_gt hMplus]
        _ ≤ N.stateRadius / (2 * (1 + N.timeRadius)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hMratio hMcoeff
    calc
      (1 + N.timeRadius) * (δ * |M|) ≤
          (1 + N.timeRadius) * (N.stateRadius / (2 * (1 + N.timeRadius))) :=
        mul_le_mul_of_nonneg_left hinner (le_of_lt hApos)
      _ = N.stateRadius / 2 := by field_simp [ne_of_gt hApos]
  have hLsmall : (1 + N.timeRadius) * (δ * |L|) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hδL (abs_nonneg L)
    have hinner : δ * |L| ≤ 1 / (2 * (1 + N.timeRadius)) := by
      calc
        δ * |L| ≤ (1 /
            (2 * (1 + N.timeRadius) * (|L| + 1))) * |L| := hmul
        _ = (1 / (2 * (1 + N.timeRadius))) * (|L| / (|L| + 1)) := by
          field_simp [ne_of_gt hApos, ne_of_gt hLplus]
        _ ≤ 1 / (2 * (1 + N.timeRadius)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hLratio hLcoeff
    calc
      (1 + N.timeRadius) * (δ * |L|) ≤
          (1 + N.timeRadius) * (1 / (2 * (1 + N.timeRadius))) :=
        mul_le_mul_of_nonneg_left hinner (le_of_lt hApos)
      _ = 1 / 2 := by field_simp [ne_of_gt hApos]
  have hMr : N.stateRadius + (1 + N.timeRadius) * (δ * |M|) <
      2 * N.stateRadius := by
    linarith [N.state_positive]
  have hLr : (1 + N.timeRadius) * (δ * |L|) ≤ 1 / 2 := hLsmall
  let u₀ : ℂ := Y.input K J p w
  have hpath0 : Y.path K J p w 0 = u₀ := by
    have h := Y.path_equation K J p w hp hw 0 (by simp)
    simpa [u₀] using h
  have hu₀ : ‖u₀ - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
    simpa [u₀, hpath0] using Y.path_states K J p w hp hw 0 (by simp)
  obtain ⟨U, hU₀, hU⟩ := exists_complex_trajectory hr hGanalytic hGM hGL
    (mul_nonneg hδ.le (abs_nonneg M)) hu₀ hMr hLr
  let v : ℝ → ℂ := fun t => U (t : ℂ)
  have hvcont : ContinuousOn v (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((hU (t : ℂ) (hrealRoom t ht)).1.comp_ofReal).continuousAt.continuousWithinAt
  have hYcont : ContinuousOn (Y.path K J p w) (Icc (0 : ℝ) 1) :=
    Y.path_continuous K J p w hp hw
  have hYΩ : ∀ t ∈ Icc (0 : ℝ) 1, Y.path K J p w t ∈ Ω := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hstate := Y.path_states K J p w hp hw t ht
    linarith [N.state_positive]
  have hvΩ : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Ω := by
    intro t ht
    simpa [Ω, Metric.mem_ball, dist_eq_norm] using
      (hU (t : ℂ) (hrealRoom t ht)).2
  have hGc : ContinuousOn (fun x : ℝ × ℂ => g x.1 x.2)
      (Icc (0 : ℝ) 1 ×ˢ Ω) := by
    have hmap : Continuous fun x : ℝ × ℂ => ((x.1 : ℂ), x.2) :=
      Complex.continuous_ofReal.prodMap continuous_id
    have hmaps : MapsTo (fun x : ℝ × ℂ => ((x.1 : ℂ), x.2))
        (Icc (0 : ℝ) 1 ×ˢ Ω) (layerTimeRoom N.timeRadius ×ˢ Ω) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      exact ⟨hrealRoom t ht, hy⟩
    have hc := hGanalytic.continuousOn.comp hmap.continuousOn hmaps
    simpa [g, G, Function.comp_def] using hc
  have hFcont : ContinuousOn (fun t : ℝ => g t (v t)) (Icc (0 : ℝ) 1) := by
    apply hGc.comp (continuousOn_id.prodMk hvcont)
    intro t ht
    exact ⟨ht, hvΩ t ht⟩
  have hYeq : ∀ t ∈ Icc (0 : ℝ) 1,
      Y.path K J p w t = u₀ + ∫ σ in (0 : ℝ)..t, g σ (Y.path K J p w σ) := by
    intro t ht
    simpa [u₀, g, G] using Y.path_equation K J p w hp hw t ht
  have hUeq : ∀ t ∈ Icc (0 : ℝ) 1,
      v t = u₀ + ∫ σ in (0 : ℝ)..t, g σ (v σ) := by
    intro t ht
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt v (g s (v s)) s := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hsroom := hrealRoom s hs01
      simpa [v, g, G] using (hU (s : ℂ) hsroom).1.comp_ofReal
    have hFcont' : ContinuousOn (fun s : ℝ => g s (v s)) (Icc (0 : ℝ) t) :=
      hFcont.mono (by
        intro s hs
        exact ⟨hs.1, le_trans hs.2 ht.2⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := v) hderiv (hFcont'.intervalIntegrable_of_Icc ht.1)
    have hv0 : v 0 = u₀ := by simpa [v] using hU₀
    calc
      v t = v 0 + ∫ σ in (0 : ℝ)..t, g σ (v σ) := by
        rw [hftc]
        simp [v]
      _ = u₀ + ∫ σ in (0 : ℝ)..t, g σ (v σ) := by
        rw [hv0]
  have hglreal : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω,
      ‖g σ y - g σ y'‖ ≤ δ * |L| * ‖y - y'‖ := by
    intro σ hσ y hy y' hy'
    exact hGL (σ : ℂ) (hrealRoom σ hσ) y hy y' hy'
  have hpaths := volterra_unique (Ω := Ω) (G := g) (L := δ * |L|) (y₀ := u₀)
    (u := Y.path K J p w) (v := v) hGc hglreal hYcont hvcont hYΩ hvΩ hYeq hUeq
  refine ⟨U, ?_, ?_⟩
  · intro s hs
    exact hU s hs
  · intro t ht
    exact (hpaths t ht).symm

end Hilbert16.OneRateLayers
