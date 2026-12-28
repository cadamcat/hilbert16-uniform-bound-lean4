import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Analyticity of the reduced endpoint output
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/- Proof sketch. Unfold `LayerReducedSystem.value`. On the product domain: `(p, w) ↦ Y.path K J p w 1` is analytic (`Y.path_analytic K J 1`), `(p, w) ↦ layerEndpointLeft S w p.1` is analytic (coordinates times powers of `p.1`, `Fin.append` of analytic families), `p.2.2` and `w.2.2.2` are continuous linear. Membership: `((1 : ℂ), Y.path K J p w 1, w.2.2.2)` lies in the normalization box (`Y.path_states`: `≤ N.stateRadius < 4 * N.stateRadius`; `‖w.2.2.2 - complexify c‖ < 2 * B.parameterRadius < 4 * N.parameterRadius` by `B.parameter_room`; time `1 ∈ Icc 0 1`); `‖layerEndpointLeft S w p.1‖ < N.fastRadius` since `‖p.1‖ < Y.radius K ≤ 1` (`Y.radius_le_one`), `‖w.1‖, ‖w.2.1‖ < 2 * B.amplitude` and `32 * B.amplitude < N.fastRadius` (`B.amplitude_room`). So `analyticOnNhd_chargeTransform` composes. Finally `((1 : ℂ), y₁, w.2.2.2) ∈ rectBox R` by `Y.output_states` (`≤ R.stateRadius / 2`) and `B.parameter_room`, and `R.flow_analytic` composes. -/
/-- The reduced endpoint output is holomorphic on the reduced polydisc and the doubled box. Source: `07-regular.tex:398–416`. -/
theorem LayerReducedSystem.value_analytic (Y : LayerReducedSystem Φ) (K J : ℕ) :
    AnalyticOnNhd ℂ (Function.uncurry (Y.value K J))
      (reducedPolydisc (Y.radius K) (Y.dummy K) J ×ˢ
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  intro x hx
  change x.1 ∈ reducedPolydisc (Y.radius K) (Y.dummy K) J ∧
    x.2 ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius) at hx
  rcases hx with ⟨hp, hw⟩
  have hpath : AnalyticAt ℂ (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
      Y.path K J z.1 z.2 1) x := by
    have hpathOn := Y.path_analytic K J 1 (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    exact hpathOn x ⟨hp, hw⟩
  have hζ : AnalyticAt ℂ (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => z.1.1) x :=
    analyticAt_fst.comp analyticAt_fst
  have hclock : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => z.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hparameter : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => z.2.2.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  have hleftVector : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => z.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  have hrightVector : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => z.2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hendpoint : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
        layerEndpointLeft S z.2 z.1.1) x := by
    apply AnalyticAt.pi
    intro i
    unfold layerEndpointLeft
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      have hcoord : AnalyticAt ℂ (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => z.2.1 i) x :=
        analyticAt_pi_iff.mp hleftVector i
      exact hcoord.mul (hζ.pow (S.left.weight i))
    · simp only [Fin.append_right]
      exact analyticAt_pi_iff.mp hrightVector i
  have hchargeArg : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
        (((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2),
          (layerEndpointLeft S z.2 z.1.1, z.1.2.2))) x := by
    exact (analyticAt_const.prod (hpath.prod hparameter)).prod (hendpoint.prod hclock)
  have hNfast : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le B.amplitude_room
      ((min_le_right _ _).trans (min_le_right _ _))
  have hNparameter : 16 * B.parameterRadius < N.parameterRadius :=
    lt_of_lt_of_le B.parameter_room
      ((min_le_right _ _).trans (min_le_right _ _))
  have hRparameter : 16 * B.parameterRadius < R.parameterRadius :=
    lt_of_lt_of_le B.parameter_room
      ((min_le_right _ _).trans (min_le_left _ _))
  have hpathState := Y.path_states K J x.1 x.2 hp hw 1
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hchargeState :
      ‖Y.path K J x.1 x.2 1 - (S.base.stateCenter : ℂ)‖ < 4 * N.stateRadius := by
    have hroom := N.state_positive
    linarith
  have hchargeParameter :
      ‖x.2.2.2.2 - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius := by
    calc
      ‖x.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * B.parameterRadius := hw.2.2.2
      _ < 4 * N.parameterRadius := by nlinarith [hNparameter, B.parameter_positive]
  have hchargeBox :
      ((1 : ℂ), Y.path K J x.1 x.2 1, x.2.2.2.2) ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
          (4 * N.stateRadius) (4 * N.parameterRadius) := by
    change (∃ t ∈ Icc (0 : ℝ) 1,
        ‖(1 : ℂ) - (t : ℂ)‖ < 4 * N.timeRadius) ∧
      ‖Y.path K J x.1 x.2 1 - (S.base.stateCenter : ℂ)‖ < 4 * N.stateRadius ∧
      ‖x.2.2.2.2 - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius
    exact ⟨⟨1, by norm_num, by simp [N.time_positive]⟩,
      hchargeState, hchargeParameter⟩
  have hζnorm : ‖x.1.1‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hp.1 (Y.radius_le_one K))
  have hendpointNorm : ‖layerEndpointLeft S x.2 x.1.1‖ ≤ 2 * B.amplitude := by
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (by norm_num) (le_of_lt B.amplitude_positive))).mpr
    intro i
    unfold layerEndpointLeft
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      calc
        ‖x.2.1 i * x.1.1 ^ S.left.weight i‖ =
            ‖x.2.1 i‖ * ‖x.1.1 ^ S.left.weight i‖ := norm_mul _ _
        _ ≤ ‖x.2.1 i‖ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hζnorm
        _ ≤ ‖x.2.1‖ := by simpa using norm_le_pi_norm x.2.1 i
        _ ≤ 2 * B.amplitude := le_of_lt hw.1
    · simp only [Fin.append_right]
      exact (norm_le_pi_norm x.2.2.1 i).trans (le_of_lt hw.2.1)
  have hfast : ‖layerEndpointLeft S x.2 x.1.1‖ < N.fastRadius := by
    have hpos := B.amplitude_positive
    linarith [hendpointNorm, hNfast]
  have hchargeMem :
      (((1 : ℂ), Y.path K J x.1 x.2 1, x.2.2.2.2),
        (layerEndpointLeft S x.2 x.1.1, x.1.2.2)) ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
          (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ
          (Metric.ball (0 : ComplexSpace (layerFastDimension S)) N.fastRadius ×ˢ Set.univ) := by
    simp only [mem_prod, Metric.mem_ball, dist_zero_right, mem_univ]
    exact ⟨hchargeBox, hfast, trivial⟩
  have hchargeAt : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
        chargeTransform N K J ((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2)
          (layerEndpointLeft S z.2 z.1.1) z.1.2.2) x := by
    exact AnalyticAt.comp
      (g := fun q : OneRatePoint S.ordinaryDimension ×
        (ComplexSpace (layerFastDimension S) × ℂ) =>
          chargeTransform N K J q.1 q.2.1 q.2.2)
      (f := fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
        (((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2),
          (layerEndpointLeft S z.2 z.1.1, z.1.2.2)))
      (analyticOnNhd_chargeTransform N K J _ hchargeMem) hchargeArg
  have hout : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
        Y.path K J z.1 z.2 1 +
          chargeTransform N K J ((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2)
            (layerEndpointLeft S z.2 z.1.1) z.1.2.2) x := hpath.add hchargeAt
  have houtputState := Y.output_states K J x.1 x.2 hp hw
  have hflowState :
      ‖Y.path K J x.1 x.2 1 +
          chargeTransform N K J ((1 : ℂ), Y.path K J x.1 x.2 1, x.2.2.2.2)
            (layerEndpointLeft S x.2 x.1.1) x.1.2.2 -
          (S.base.stateCenter : ℂ)‖ < R.stateRadius := by
    have hpos := R.state_positive
    linarith
  have hflowParameter :
      ‖x.2.2.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius := by
    calc
      ‖x.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * B.parameterRadius := hw.2.2.2
      _ < R.parameterRadius := by nlinarith [hRparameter, B.parameter_positive]
  have hflowBox :
      ((1 : ℂ),
        Y.path K J x.1 x.2 1 +
          chargeTransform N K J ((1 : ℂ), Y.path K J x.1 x.2 1, x.2.2.2.2)
            (layerEndpointLeft S x.2 x.1.1) x.1.2.2,
        x.2.2.2.2) ∈ rectBox R := by
    change (∃ t ∈ Icc (0 : ℝ) 1,
        ‖(1 : ℂ) - (t : ℂ)‖ < R.timeRadius) ∧
      ‖Y.path K J x.1 x.2 1 +
          chargeTransform N K J ((1 : ℂ), Y.path K J x.1 x.2 1, x.2.2.2.2)
            (layerEndpointLeft S x.2 x.1.1) x.1.2.2 -
          (S.base.stateCenter : ℂ)‖ < R.stateRadius ∧
      ‖x.2.2.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius
    exact ⟨⟨1, by norm_num, by simp [R.time_positive]⟩,
      hflowState, hflowParameter⟩
  have hflowArg : AnalyticAt ℂ
      (fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
        ((1 : ℂ),
          Y.path K J z.1 z.2 1 +
            chargeTransform N K J ((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2)
              (layerEndpointLeft S z.2 z.1.1) z.1.2.2,
          z.2.2.2.2)) x :=
    analyticAt_const.prod (hout.prod hparameter)
  have hvalueAt := AnalyticAt.comp (g := R.flow)
    (f := fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
      ((1 : ℂ),
        Y.path K J z.1 z.2 1 +
          chargeTransform N K J ((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2)
            (layerEndpointLeft S z.2 z.1.1) z.1.2.2,
        z.2.2.2.2))
    (R.flow_analytic _ hflowBox) hflowArg
  change AnalyticAt ℂ
    (R.flow ∘ fun z : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
      ((1 : ℂ),
        Y.path K J z.1 z.2 1 +
          chargeTransform N K J ((1 : ℂ), Y.path K J z.1 z.2 1, z.2.2.2.2)
            (layerEndpointLeft S z.2 z.1.1) z.1.2.2,
        z.2.2.2.2)) x
  exact hvalueAt

end Hilbert16.OneRateLayers
