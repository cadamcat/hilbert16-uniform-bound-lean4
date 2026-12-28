import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AnalyticFixedPoint
import Hilbert16.OneRateLayers.Pending.EndpointTransformAnalytic
import Hilbert16.OneRateLayers.Pending.EndpointTransformBounds
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The holomorphic input inverse of the reduced system
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The reduced polydisc is open: it is cut out by three strict norm
inequalities. -/
private theorem isOpen_reducedPolydisc (ρ r : ℝ) (J : ℕ) : IsOpen (reducedPolydisc ρ r J) := by
  have h1 : Continuous fun x : ℂ × ℂ × ℂ => ‖x.1‖ := continuous_norm.comp continuous_fst
  have h2 : Continuous fun x : ℂ × ℂ × ℂ => ‖x.2.1‖ :=
    continuous_norm.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun x : ℂ × ℂ × ℂ => ‖x.2.2‖ :=
    continuous_norm.comp (continuous_snd.comp continuous_snd)
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const))

/- Proof sketch. Take `ρ = min ρ₂ (1/2)`, `δ = δ₂` from `reducedTransform_endpoint_bounds B hB K`. The domain `reducedPolydisc ρ' δ' J ×ˢ box` is open (strict norm inequalities; `isOpen_layerBoundedBox`). Apply `exists_analytic_fixedPoint` with `c = S.base.stateCenter`, `R₀ = 2 * N.stateRadius`, `R₁ = N.stateRadius / 4` and `F x y = x.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y, x.2.2.2.2) (layerEndpointRight S x.2 x.1.1) x.1.2.2`: analytic by `analyticOnNhd_endpointTransform` at `s = 0` (`0 ∈ layerTimeRoom`; on the domain `‖ζ‖ < 1`, amplitudes `< 2 B.amplitude < N.fastRadius / 2`, parameters `< 2 B.parameterRadius < 2 N.parameterRadius` by `B.amplitude_room`, `B.parameter_room`) minus a projection; `‖F x y - c‖ ≤ ‖x.2.2.2.1 - c‖ + ‖T‖ < 2 B.inputRadius + N.stateRadius / 16 ≤ N.stateRadius / 4` (`B.input_room`); half-Lipschitz from the bounds (`‖h‖ (J + 1) < δ' ≤ δ` on the polydisc). The fixed point equation rearranges to the stated input equation. -/
/-- For small layer exponential and inverse clock of size proportional to the inverse slow order, the input transform at slow time zero has a holomorphic inverse in the state room. -/
theorem exists_reducedInput {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (J : ℕ) (ρ' δ' : ℝ), ρ' ≤ ρ → δ' ≤ δ →
      ∃ u : (ℂ × ℂ × ℂ) × LayerBoundedPoint S → ℂ,
        AnalyticOnNhd ℂ u (reducedPolydisc ρ' δ' J ×ˢ
          layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ∧
        ∀ x ∈ reducedPolydisc ρ' δ' J ×ˢ
          layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
          x.2.2.2.1 = u x + chargeTransform N K J ((0 : ℂ), u x, x.2.2.2.2)
            (layerEndpointRight S x.2 x.1.1) x.1.2.2 ∧
          ‖u x - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius / 4 := by
  obtain ⟨ρ₂, δ₂, hρ₂, hδ₂, hbounds⟩ := reducedTransform_endpoint_bounds B hB K
  refine ⟨min ρ₂ (1 / 2), δ₂, lt_min hρ₂ (by norm_num), hδ₂, ?_⟩
  intro J ρ' δ' hρ' hδ'
  -- the room inequalities of the library size
  have hamp : 2 * B.amplitude < N.fastRadius / 2 := by
    have hle : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := B.amplitude_room
    linarith [N.fast_positive]
  have hpar : 2 * B.parameterRadius < 2 * N.parameterRadius := by
    have hle : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
        N.parameterRadius := (min_le_right _ _).trans (min_le_right _ _)
    have h := B.parameter_room
    linarith [N.parameter_positive]
  have hinput : 2 * B.inputRadius < N.stateRadius / 8 := by
    have hle : min S.base.stateRadius (min R.stateRadius N.stateRadius) ≤ N.stateRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := B.input_room
    linarith [N.state_positive]
  -- the fixed point domain
  have hUopen : IsOpen (reducedPolydisc ρ' δ' J ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :=
    (isOpen_reducedPolydisc ρ' δ' J).prod (isOpen_layerBoundedBox S _ _ _)
  have hR0 : (0 : ℝ) ≤ N.stateRadius / 4 := by linarith [N.state_positive]
  have hR1 : N.stateRadius / 4 < 2 * N.stateRadius := by linarith [N.state_positive]
  have h0mem : (0 : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) :=
    ⟨0, ⟨le_rfl, zero_le_one⟩,
      by simpa using (by linarith [N.time_positive] : (0 : ℝ) < 2 * N.timeRadius)⟩
  -- the transform is holomorphic on the larger set
  have hT₀ := (analyticOnNhd_endpointTransform (S := S) (R := R) N K J (s := 0) h0mem).1
  have hsub : ((reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ
        Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) ⊆
      {x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ |
        ‖x.1.1.1‖ < 1 ∧ ‖x.1.2.1‖ < N.fastRadius / 2 ∧
        ‖x.1.2.2.1‖ < N.fastRadius / 2 ∧
        ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius} := by
    rintro ⟨⟨p, w⟩, y⟩ ⟨⟨hp, hw⟩, hy⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := hp.1
      have hle : min ρ₂ (1 / 2) ≤ 1 := by norm_num
      linarith
    · have h := hw.1
      linarith
    · have h := hw.2.1
      linarith
    · have h := hw.2.2.2
      linarith
    · simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hT : AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
      chargeTransform N K J ((0 : ℂ), x.2, x.1.2.2.2.2)
        (layerEndpointRight S x.1.2 x.1.1.1) x.1.1.2.2)
      ((reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ
        Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) := hT₀.mono hsub
  -- the state projection is holomorphic
  have hproj : AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
      x.1.2.2.2.1)
      ((reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ
        Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) := by
    let A0 : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ →L[ℂ] ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) :=
      ContinuousLinearMap.fst ℂ _ _
    let A2 : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ →L[ℂ] LayerBoundedPoint S :=
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ) (LayerBoundedPoint S)).comp A0
    let A3 : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ →L[ℂ]
        ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension) :=
      (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))).comp A2
    let A4 : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ →L[ℂ]
        ℂ × ComplexSpace S.ordinaryDimension :=
      (ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
        (ℂ × ComplexSpace S.ordinaryDimension)).comp A3
    let A5 : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp A4
    have h := A5.analyticOnNhd (((reducedPolydisc ρ' δ' J ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ
      Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)))
    have hfun : (⇑A5 : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ → ℂ) =
        (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => x.1.2.2.2.1) := by
      funext x
      simp [A5, A4, A3, A2, A0]
    simpa only [hfun] using h
  have hF : AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
      x.1.2.2.2.1 - chargeTransform N K J ((0 : ℂ), x.2, x.1.2.2.2.2)
        (layerEndpointRight S x.1.2 x.1.1.1) x.1.1.2.2)
      ((reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ
        Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) := hproj.sub hT
  -- mapping and Lipschitz bounds
  have hmaps : ∀ p ∈ (reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)),
      ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
      ‖(p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
        (layerEndpointRight S p.2 p.1.1) p.1.2.2) - (S.base.stateCenter : ℂ)‖ ≤
        N.stateRadius / 4 := by
    intro p hp y hy
    have hw : p.2 ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
        (2 * B.parameterRadius) := hp.2
    have hζ : ‖p.1.1‖ < ρ₂ :=
      lt_of_lt_of_le hp.1.1 (hρ'.trans (min_le_left _ _))
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hh : ‖p.1.2.2‖ * ((J : ℝ) + 1) ≤ δ₂ := by
      have hlt : ‖p.1.2.2‖ * ((J : ℝ) + 1) < δ' := (lt_div_iff₀ hJ1).mp hp.1.2.2
      linarith
    have hTbound : ‖chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
        (layerEndpointRight S p.2 p.1.1) p.1.2.2‖ ≤ N.stateRadius / 16 :=
      (hbounds J p.2 p.1.1 p.1.2.2 0 y y hw hζ hh h0mem hy hy
        (layerEndpointRight S p.2 p.1.1) (by simp)).1
    have hstate : ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ < 2 * B.inputRadius := hw.2.2.1
    calc ‖(p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
          (layerEndpointRight S p.2 p.1.1) p.1.2.2) - (S.base.stateCenter : ℂ)‖
        = ‖(p.2.2.2.1 - (S.base.stateCenter : ℂ)) -
            chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
              (layerEndpointRight S p.2 p.1.1) p.1.2.2‖ := by ring_nf
      _ ≤ ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ +
            ‖chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
              (layerEndpointRight S p.2 p.1.1) p.1.2.2‖ := norm_sub_le _ _
      _ ≤ N.stateRadius / 4 := by linarith
  have hlip : ∀ p ∈ (reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)),
      ∀ y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
      ∀ y' ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius),
      ‖(p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
          (layerEndpointRight S p.2 p.1.1) p.1.2.2) -
        (p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y', p.2.2.2.2)
          (layerEndpointRight S p.2 p.1.1) p.1.2.2)‖ ≤ ‖y - y'‖ / 2 := by
    intro p hp y hy y' hy'
    have hw : p.2 ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
        (2 * B.parameterRadius) := hp.2
    have hζ : ‖p.1.1‖ < ρ₂ :=
      lt_of_lt_of_le hp.1.1 (hρ'.trans (min_le_left _ _))
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hh : ‖p.1.2.2‖ * ((J : ℝ) + 1) ≤ δ₂ := by
      have hlt : ‖p.1.2.2‖ * ((J : ℝ) + 1) < δ' := (lt_div_iff₀ hJ1).mp hp.1.2.2
      linarith
    have hb := (hbounds J p.2 p.1.1 p.1.2.2 0 y y' hw hζ hh h0mem hy hy'
      (layerEndpointRight S p.2 p.1.1) (by simp)).2
    calc ‖(p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
          (layerEndpointRight S p.2 p.1.1) p.1.2.2) -
        (p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y', p.2.2.2.2)
          (layerEndpointRight S p.2 p.1.1) p.1.2.2)‖
        = ‖chargeTransform N K J ((0 : ℂ), y', p.2.2.2.2)
            (layerEndpointRight S p.2 p.1.1) p.1.2.2 -
          chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
            (layerEndpointRight S p.2 p.1.1) p.1.2.2‖ := by ring_nf
      _ = ‖chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
            (layerEndpointRight S p.2 p.1.1) p.1.2.2 -
          chargeTransform N K J ((0 : ℂ), y', p.2.2.2.2)
            (layerEndpointRight S p.2 p.1.1) p.1.2.2‖ := norm_sub_rev _ _
      _ ≤ ‖y - y'‖ / 2 := hb
  obtain ⟨u, hu_an, hu_fix⟩ :=
    exists_analytic_fixedPoint (P := (ℂ × ℂ × ℂ) × LayerBoundedPoint S)
      (U := reducedPolydisc ρ' δ' J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
      (c := (S.base.stateCenter : ℂ)) (R₀ := 2 * N.stateRadius) (R₁ := N.stateRadius / 4)
      hUopen hR0 hR1
      (F := fun p y => p.2.2.2.1 - chargeTransform N K J ((0 : ℂ), y, p.2.2.2.2)
        (layerEndpointRight S p.2 p.1.1) p.1.2.2) hF hmaps hlip
  refine ⟨u, hu_an, ?_⟩
  intro x hx
  obtain ⟨hfix, hbound⟩ := hu_fix x hx
  refine ⟨?_, hbound⟩
  nth_rewrite 1 [hfix]
  ring

end Hilbert16.OneRateLayers
