import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Analyticity of the reduced transform at the endpoint layers
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Compose `analyticOnNhd_chargeTransform N K J` with the analytic map `x ↦ ((s, x.2, x.1.2.2.2.2), layerEndpointRight S x.1.2 x.1.1.1, x.1.1.2.2)` (resp. `layerEndpointLeft`): coordinates are projections, products and powers (`Fin.append` of analytic families is analytic: `AnalyticAt` into a pi type coordinatewise, `Fin.addCases`). It maps the set into the domain: `s ∈ layerTimeRoom (2 N.timeRadius)` gives the time condition of the 4-box, the state and parameter bounds are given, and `‖layerEndpointRight S w ζ‖ ≤ max ‖w.1‖ ‖w.2.1‖ < N.fastRadius / 2 < N.fastRadius` for `‖ζ‖ < 1` (`‖ζ ^ b‖ ≤ 1`). The set is open, so `AnalyticAt.comp` at each point suffices. -/
private lemma analyticAt_lendpoint (S : LayerSpec)
    (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ) :
    AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
      layerEndpointLeft S y.1.2 y.1.1.1) x := by
  simp only [layerEndpointLeft]
  refine AnalyticAt.pi (fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    have hw : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2.1) x :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    have hzeta : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.1.1) x :=
      analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
    exact ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _ |>.comp hw).mul (hzeta.pow _)
  · simp only [Fin.append_right]
    have hw : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2.2.1) x :=
      analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
    exact (ContinuousLinearMap.proj (R := ℂ) i).analyticAt _ |>.comp hw

private lemma analyticAt_rendpoint (S : LayerSpec)
    (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ) :
    AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
      layerEndpointRight S y.1.2 y.1.1.1) x := by
  simp only [layerEndpointRight]
  refine AnalyticAt.pi (fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    have hw : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2.1) x :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    exact (ContinuousLinearMap.proj (R := ℂ) i).analyticAt _ |>.comp hw
  · simp only [Fin.append_right]
    have hw : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2.2.1) x :=
      analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
    have hzeta : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.1.1) x :=
      analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
    exact ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _ |>.comp hw).mul (hzeta.pow _)

private lemma norm_finAppend_lt {m n : ℕ} {a : Fin m → ℂ} {b : Fin n → ℂ} {r : ℝ}
    (ha : ∀ i, ‖a i‖ < r) (hb : ∀ i, ‖b i‖ < r) (hr : 0 < r) :
    ‖Fin.append a b‖ < r := by
  have h : ‖(Fin.append a b : Fin (m+n) → ℂ)‖ < r := by
    rw [pi_norm_lt_iff hr]
    intro i
    exact Fin.addCases (fun i => by simpa [Fin.append_left] using ha i)
      (fun i => by simpa [Fin.append_right] using hb i) i
  simpa using h

private lemma norm_rendpoint_lt {S : LayerSpec} {w : LayerBoundedPoint S} {ζ : ℂ} {r : ℝ}
    (h1 : ‖w.1‖ < r) (h2 : ‖w.2.1‖ < r) (hζ : ‖ζ‖ < 1) (hr : 0 < r) :
    ‖layerEndpointRight S w ζ‖ < r := by
  apply norm_finAppend_lt (r := r) ?_ ?_ hr
  · intro i; exact lt_of_le_of_lt (norm_le_pi_norm w.1 i) h1
  · intro i
    rw [norm_mul, norm_pow]
    have hb : ‖ζ‖ ^ S.right.weight i ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ.le
    calc ‖w.2.1 i‖ * ‖ζ‖ ^ S.right.weight i ≤ ‖w.2.1‖ * 1 :=
          mul_le_mul (norm_le_pi_norm w.2.1 i) hb (by positivity) (norm_nonneg _)
      _ = ‖w.2.1‖ := mul_one _
      _ < r := h2

private lemma norm_lendpoint_lt {S : LayerSpec} {w : LayerBoundedPoint S} {ζ : ℂ} {r : ℝ}
    (h1 : ‖w.1‖ < r) (h2 : ‖w.2.1‖ < r) (hζ : ‖ζ‖ < 1) (hr : 0 < r) :
    ‖layerEndpointLeft S w ζ‖ < r := by
  apply norm_finAppend_lt (r := r) ?_ ?_ hr
  · intro i
    rw [norm_mul, norm_pow]
    have hb : ‖ζ‖ ^ S.left.weight i ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ.le
    calc ‖w.1 i‖ * ‖ζ‖ ^ S.left.weight i ≤ ‖w.1‖ * 1 :=
          mul_le_mul (norm_le_pi_norm w.1 i) hb (by positivity) (norm_nonneg _)
      _ = ‖w.1‖ := mul_one _
      _ < r := h1
  · intro i; exact lt_of_le_of_lt (norm_le_pi_norm w.2.1 i) h2

/-- The reduced transform at the right and left endpoint layers is holomorphic in the reduced variables, the bounded arguments and the state. -/
theorem analyticOnNhd_endpointTransform {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {s : ℂ} (hs : s ∈ layerTimeRoom (2 * N.timeRadius)) :
    AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        chargeTransform N K J (s, x.2, x.1.2.2.2.2) (layerEndpointRight S x.1.2 x.1.1.1) x.1.1.2.2)
      {x | ‖x.1.1.1‖ < 1 ∧ ‖x.1.2.1‖ < N.fastRadius / 2 ∧ ‖x.1.2.2.1‖ < N.fastRadius / 2 ∧
        ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius} ∧
    AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        chargeTransform N K J (s, x.2, x.1.2.2.2.2) (layerEndpointLeft S x.1.2 x.1.1.1) x.1.1.2.2)
      {x | ‖x.1.1.1‖ < 1 ∧ ‖x.1.2.1‖ < N.fastRadius / 2 ∧ ‖x.1.2.2.1‖ < N.fastRadius / 2 ∧
        ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius} := by
  obtain ⟨t, ht, hst⟩ := hs
  have htbox : ‖s - (t : ℂ)‖ < 4 * N.timeRadius := by
    have := N.time_positive
    linarith
  have hstate : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ),
      ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius →
      ‖x.2 - (S.base.stateCenter : ℂ)‖ < 4 * N.stateRadius := by
    intro x hx
    have := N.state_positive
    linarith
  have hparam : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ),
      ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius →
      ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 4 * N.parameterRadius := by
    intro x hx
    have := N.parameter_positive
    linarith
  have hbox : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ)
      (E : ComplexSpace (layerFastDimension S)),
      ‖E‖ < N.fastRadius →
      ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius →
      ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius →
      ((s, x.2, x.1.2.2.2.2), E, x.1.1.2.2) ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
          (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ
          (Metric.ball (0 : ComplexSpace (layerFastDimension S)) N.fastRadius ×ˢ Set.univ) := by
    intro x E hE hsx hpx
    rw [Set.mem_prod]
    refine ⟨?_, ?_⟩
    · exact ⟨⟨t, ht, htbox⟩, hstate x hsx, hparam x hpx⟩
    · rw [Set.mem_prod]
      exact ⟨by simpa [Metric.mem_ball] using hE, trivial⟩
  have hparamAnalytic : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ),
      AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2.2.2.2) x := by
    intro x
    exact analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_fst)))
  have hhAnalytic : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ),
      AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.1.2.2) x := by
    intro x
    exact analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))
  have hcompose : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ),
      x ∈ {x | ‖x.1.1.1‖ < 1 ∧ ‖x.1.2.1‖ < N.fastRadius / 2 ∧ ‖x.1.2.2.1‖ < N.fastRadius / 2 ∧
        ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius} →
      AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        chargeTransform N K J (s, y.2, y.1.2.2.2.2) (layerEndpointRight S y.1.2 y.1.1.1) y.1.1.2.2) x := by
    intro x hx
    have hζ := hx.1
    have h1 := hx.2.1
    have h2 := hx.2.2.1
    have hhalf : 0 < N.fastRadius / 2 := by linarith [N.fast_positive]
    have hfast : ‖layerEndpointRight S x.1.2 x.1.1.1‖ < N.fastRadius := by
      have := norm_rendpoint_lt h1 h2 hζ hhalf
      linarith
    have hbase := (analyticOnNhd_chargeTransform N K J) _
      (hbox x _ hfast hx.2.2.2.2 hx.2.2.2.1)
    have hmap : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        ((s, y.2, y.1.2.2.2.2), layerEndpointRight S y.1.2 y.1.1.1, y.1.1.2.2)) x := by
      refine AnalyticAt.prod ?_ (AnalyticAt.prod (analyticAt_rendpoint S x) (hhAnalytic x))
      exact AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_snd (hparamAnalytic x))
    exact AnalyticAt.comp (f := fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        ((s, y.2, y.1.2.2.2.2), layerEndpointRight S y.1.2 y.1.1.1, y.1.1.2.2))
      (g := fun z => chargeTransform N K J z.1 z.2.1 z.2.2) hbase hmap
  have hcomposeL : ∀ (x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ),
      x ∈ {x | ‖x.1.1.1‖ < 1 ∧ ‖x.1.2.1‖ < N.fastRadius / 2 ∧ ‖x.1.2.2.1‖ < N.fastRadius / 2 ∧
        ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius} →
      AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        chargeTransform N K J (s, y.2, y.1.2.2.2.2) (layerEndpointLeft S y.1.2 y.1.1.1) y.1.1.2.2) x := by
    intro x hx
    have hζ := hx.1
    have h1 := hx.2.1
    have h2 := hx.2.2.1
    have hhalf : 0 < N.fastRadius / 2 := by linarith [N.fast_positive]
    have hfast : ‖layerEndpointLeft S x.1.2 x.1.1.1‖ < N.fastRadius := by
      have := norm_lendpoint_lt h1 h2 hζ hhalf
      linarith
    have hbase := (analyticOnNhd_chargeTransform N K J) _
      (hbox x _ hfast hx.2.2.2.2 hx.2.2.2.1)
    have hmap : AnalyticAt ℂ (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        ((s, y.2, y.1.2.2.2.2), layerEndpointLeft S y.1.2 y.1.1.1, y.1.1.2.2)) x := by
      refine AnalyticAt.prod ?_ (AnalyticAt.prod (analyticAt_lendpoint S x) (hhAnalytic x))
      exact AnalyticAt.prod analyticAt_const (AnalyticAt.prod analyticAt_snd (hparamAnalytic x))
    exact AnalyticAt.comp (f := fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        ((s, y.2, y.1.2.2.2.2), layerEndpointLeft S y.1.2 y.1.1.1, y.1.1.2.2))
      (g := fun z => chargeTransform N K J z.1 z.2.1 z.2.2) hbase hmap
  constructor
  · intro x hx
    exact hcompose x hx
  · intro x hx
    exact hcomposeL x hx

end Hilbert16.OneRateLayers
