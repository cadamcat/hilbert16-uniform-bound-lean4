import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
import Hilbert16.OneRateLayers.Pending.BaseFlowLayerDeriv
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
import Hilbert16.OneRateLayers.Pending.FlowStateBound
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
import Hilbert16.OneRateLayers.Pending.LayerSegmentState
import Hilbert16.OneRateLayers.Pending.PolygonArgsAnalytic
import Hilbert16.OneRateLayers.Pending.PolygonArgsContinuous
import Hilbert16.OneRateLayers.Pending.PolygonProfileBound
import Hilbert16.OneRateLayers.Pending.PolygonProfileIntegral
import Hilbert16.OneRateLayers.Pending.PolygonTime
import Hilbert16.OneRateLayers.Pending.RealClockSector
import Hilbert16.OneRateLayers.Pending.RealClockSectorInner
import Hilbert16.OneRateLayers.Pending.RealFieldAnalytic
import Hilbert16.OneRateLayers.Pending.RealFieldDomainMem
import Hilbert16.OneRateLayers.Pending.RectFieldLipschitz
import Hilbert16.OneRateLayers.Pending.RectFieldReal
import Hilbert16.OneRateLayers.Pending.RectFieldSchwarz
import Hilbert16.OneRateLayers.Pending.SectorMargin
/-!
# Holomorphic continuation of the actual layer passage

After rectification of the base flow the state obeys `y_D = W̃` in the fast
time `D = q s`. Along the polygon `0, S, q - S, q` with `S = log q` the
endpoint layers have integrable size proportional to their amplitudes, so the
Volterra equation on each segment is a contraction on a fixed state disk. Its
solution is holomorphic in the clock and the bounded arguments. For real
arguments the polygon is the real segment and the solution is the actual
passage. Source: `07-regular.tex:62–136`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

theorem norm_complexify_layer {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

section Rooms

variable {S : LayerSpec} {R : LayerRectification S}

/-- The amplitude room of the continuation alone. -/
def passageAmplitudeBase (N : LayerFormalNormalization R) : ℝ :=
  min (min S.profileRadius (min R.fastRadius N.fastRadius) / 32)
    (R.stateRadius * R.fastRadius / (192 * R.bound))

/-- The amplitude room of the continued passage. -/
def passageAmplitude (N : LayerFormalNormalization R) : ℝ :=
  min (passageAmplitudeBase N) (layerChargeAmplitude N)

theorem passageAmplitude_le_base (N : LayerFormalNormalization R) :
    passageAmplitude N ≤ passageAmplitudeBase N := min_le_left _ _

theorem passageAmplitude_le_charge (N : LayerFormalNormalization R) :
    passageAmplitude N ≤ layerChargeAmplitude N := min_le_right _ _

/-- The input room of the continued passage. -/
def passageInput (N : LayerFormalNormalization R) : ℝ :=
  min S.base.stateRadius (min R.stateRadius N.stateRadius) / 32

/-- The parameter room of the continued passage. -/
def passageParameter (N : LayerFormalNormalization R) : ℝ :=
  min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) / 32

theorem passageAmplitudeBase_pos (N : LayerFormalNormalization R) : 0 < passageAmplitudeBase N :=
  lt_min (div_pos (lt_min S.profileRadius_positive (lt_min R.fast_positive N.fast_positive))
    (by norm_num)) (div_pos (mul_pos R.state_positive R.fast_positive)
      (mul_pos (by norm_num) R.bound_positive))

theorem passageAmplitude_pos (N : LayerFormalNormalization R) : 0 < passageAmplitude N :=
  lt_min (passageAmplitudeBase_pos N) (layerChargeAmplitude_pos N)

theorem passageInput_pos (N : LayerFormalNormalization R) : 0 < passageInput N :=
  div_pos (lt_min S.base.stateRadius_positive (lt_min R.state_positive N.state_positive))
    (by norm_num)

theorem passageParameter_pos (N : LayerFormalNormalization R) : 0 < passageParameter N :=
  div_pos (lt_min S.base.parameterRadius_positive
    (lt_min R.parameter_positive N.parameter_positive)) (by norm_num)

/-- The rooms of the continued passage, with clock threshold `T`. -/
def passageSize (N : LayerFormalNormalization R) (T : ℝ) (hT : 5 ≤ T) : LayerLibrarySize N where
  threshold := T
  threshold_large := by linarith
  amplitude := passageAmplitude N
  amplitude_positive := passageAmplitude_pos N
  amplitude_room := by
    have h := min_le_left (min S.profileRadius (min R.fastRadius N.fastRadius) / 32)
      (R.stateRadius * R.fastRadius / (192 * R.bound))
    have hp : 0 < min S.profileRadius (min R.fastRadius N.fastRadius) :=
      lt_min S.profileRadius_positive (lt_min R.fast_positive N.fast_positive)
    have hb := passageAmplitude_le_base N
    unfold passageAmplitudeBase at hb
    linarith
  inputRadius := passageInput N
  input_positive := passageInput_pos N
  input_room := by
    have hp : 0 < min S.base.stateRadius (min R.stateRadius N.stateRadius) :=
      lt_min S.base.stateRadius_positive (lt_min R.state_positive N.state_positive)
    unfold passageInput
    linarith
  parameterRadius := passageParameter N
  parameter_positive := passageParameter_pos N
  parameter_room := by
    have hp : 0 < min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) :=
      lt_min S.base.parameterRadius_positive (lt_min R.parameter_positive N.parameter_positive)
    unfold passageParameter
    linarith

theorem passageAmplitude_le_fast (N : LayerFormalNormalization R) :
    32 * passageAmplitude N ≤ R.fastRadius := by
  have h := min_le_left (min S.profileRadius (min R.fastRadius N.fastRadius) / 32)
    (R.stateRadius * R.fastRadius / (192 * R.bound))
  have h2 : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ R.fastRadius :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hb := passageAmplitude_le_base N
  unfold passageAmplitudeBase at hb
  linarith

theorem passageAmplitude_le_profile (N : LayerFormalNormalization R) :
    32 * passageAmplitude N ≤ S.profileRadius := by
  have h := min_le_left (min S.profileRadius (min R.fastRadius N.fastRadius) / 32)
    (R.stateRadius * R.fastRadius / (192 * R.bound))
  have h2 : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ S.profileRadius :=
    min_le_left _ _
  have hb := passageAmplitude_le_base N
  unfold passageAmplitudeBase at hb
  linarith

theorem passageAmplitude_le_contraction (N : LayerFormalNormalization R) :
    passageAmplitude N ≤ R.stateRadius * R.fastRadius / (192 * R.bound) :=
  (passageAmplitude_le_base N).trans (min_le_right _ _)

theorem passageInput_le_state (N : LayerFormalNormalization R) :
    32 * passageInput N ≤ R.stateRadius := by
  have h2 : min S.base.stateRadius (min R.stateRadius N.stateRadius) ≤ R.stateRadius :=
    (min_le_right _ _).trans (min_le_left _ _)
  unfold passageInput
  linarith

theorem passageParameter_le_rect (N : LayerFormalNormalization R) :
    32 * passageParameter N ≤ R.parameterRadius := by
  have h2 : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
      R.parameterRadius := (min_le_right _ _).trans (min_le_left _ _)
  unfold passageParameter
  linarith

theorem passageParameter_le_base (N : LayerFormalNormalization R) :
    32 * passageParameter N ≤ S.base.parameterRadius := by
  have h2 : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
      S.base.parameterRadius := min_le_left _ _
  unfold passageParameter
  linarith

end Rooms


section Segments

variable {S : LayerSpec} {R : LayerRectification S}

/-- The parameter domain of the continued passage: clocks in the logarithmic
sector and bounded arguments in the doubled box. -/
def passageDomain (N : LayerFormalNormalization R) (T : ℝ) : Set (ℂ × LayerBoundedPoint S) :=
  clockSector T 3 ×ˢ
    layerBoundedBox S (2 * passageAmplitude N) (2 * passageInput N) (2 * passageParameter N)

/-- The state disk of the continued passage. -/
abbrev passageStates (R : LayerRectification S) : Set ℂ :=
  Metric.ball (S.base.stateCenter : ℂ) (R.stateRadius / 2)

theorem isOpen_passageDomain (N : LayerFormalNormalization R) {T : ℝ} (hT : 0 ≤ T) :
    IsOpen (passageDomain N T) :=
  (isOpen_clockSector hT).prod (isOpen_layerBoundedBox S _ _ _)

theorem passageDomain_re_pos (N : LayerFormalNormalization R) {T : ℝ} (hT : 0 ≤ T)
    {p : ℂ × LayerBoundedPoint S} (hp : p ∈ passageDomain N T) : 0 < p.1.re :=
  lt_of_le_of_lt hT hp.1.1

theorem passageDomain_amplitude (N : LayerFormalNormalization R) {T : ℝ}
    {p : ℂ × LayerBoundedPoint S} (hp : p ∈ passageDomain N T) :
    max ‖p.2.1‖ ‖p.2.2.1‖ < 2 * passageAmplitude N :=
  max_lt hp.2.1 hp.2.2.1

theorem passageDomain_parameter (N : LayerFormalNormalization R) {T : ℝ}
    {p : ℂ × LayerBoundedPoint S} (hp : p ∈ passageDomain N T) :
    ‖p.2.2.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius := by
  have h := hp.2.2.2.2
  have h2 := passageParameter_le_rect N
  have h3 := passageParameter_pos N
  linarith

/-- On the passage domain the polygon arguments lie in the domain of the
rectified field. -/
theorem passage_polygon_mem (N : LayerFormalNormalization R) {T : ℝ} (hT : 5 ≤ T)
    (hTt : ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    (j : Fin 3) {p : ℂ × LayerBoundedPoint S} (hp : p ∈ passageDomain N T)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {y : ℂ} (hy : y ∈ passageStates R) :
    (polygonPoint p.1 j σ / p.1, y, p.2.2.2.2) ∈ rectBox R ∧
      ‖layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2‖ < R.fastRadius := by
  refine ⟨⟨hTt p.1 hp.1 j σ hσ, ?_, passageDomain_parameter N hp⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith [R.state_positive]
  · have h1 := layerFastProfile_norm_le S hT hp.1 j hσ p.2
    have h2 := passageDomain_amplitude N hp
    have h3 := passageAmplitude_le_fast N
    have h4 := passageAmplitude_pos N
    linarith

/-- The Volterra equation of one polygon segment has a solution that is
holomorphic in the clock and the bounded arguments and stays within a fixed
margin of its initial state. Source: `07-regular.tex:96–125`. -/
theorem layerSegment_volterra (N : LayerFormalNormalization R) {T : ℝ} (hT : 5 ≤ T)
    (hTt : ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    (j : Fin 3) {y₀ : ℂ × LayerBoundedPoint S → ℂ} (hy₀ : AnalyticOnNhd ℂ y₀ (passageDomain N T))
    (hy₀b : ∀ p ∈ passageDomain N T, ‖y₀ p - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4) :
    ∃ u : ℂ × LayerBoundedPoint S → ℝ → ℂ,
      (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p τ) (passageDomain N T)) ∧
      ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => u x.1 x.2)
        (passageDomain N T ×ˢ Icc 0 1) ∧
      (∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ - y₀ p‖ ≤ R.stateRadius / 16 ∧
        u p τ = y₀ p + ∫ σ in (0 : ℝ)..τ, layerPolygonField R j p σ (u p σ)) ∧
      (∀ p ∈ passageDomain N T, (y₀ p).im = 0 →
        (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ passageStates R, y.im = 0 →
          (layerPolygonField R j p σ y).im = 0) →
        ∀ τ ∈ Icc (0 : ℝ) 1, (u p τ).im = 0) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hU := isOpen_passageDomain N hT0
  have hΩ : IsOpen (passageStates R) := Metric.isOpen_ball
  -- the polygon arguments
  let Φ : ℝ → ℂ × LayerBoundedPoint S → ℂ × ℂ × ComplexSpace (layerFastDimension S) :=
    fun σ p => (polygonVelocity p.1 j, polygonPoint p.1 j σ / p.1,
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)
  have hΦ : ∀ σ, ∀ p ∈ passageDomain N T, AnalyticAt ℂ (Φ σ) p := fun σ p hp =>
    analyticOnNhd_polygonArguments S j σ p (passageDomain_re_pos N hT0 hp)
  have hΦc : ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => Φ x.2 x.1)
      {x | 0 < x.1.1.re} := continuousOn_polygonArguments S j
  have hcontΦ : ∀ p ∈ passageDomain N T,
      ContinuousOn (fun σ : ℝ => ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖) (Icc 0 1) := by
    intro p hp
    have h : ContinuousOn (fun σ : ℝ => Φ σ p) (Icc 0 1) :=
      hΦc.comp (s := Icc (0 : ℝ) 1) (f := fun σ : ℝ => (p, σ))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun σ _ => (passageDomain_re_pos N hT0 hp : 0 < ((p, σ) : (ℂ × LayerBoundedPoint S) × ℝ).1.1.re))
    exact (continuous_norm.comp_continuousOn (continuous_snd.comp_continuousOn
      (continuous_snd.comp_continuousOn h))).mul
      (continuous_norm.comp_continuousOn (continuous_fst.comp_continuousOn h))
  have hG : ∀ x : (ℂ × LayerBoundedPoint S) × ℂ, ∀ σ : ℝ,
      layerPolygonField R j x.1 σ x.2 =
        (Φ σ x.1).1 * R.field (((Φ σ x.1).2.1, x.2, x.1.2.2.2.2), (Φ σ x.1).2.2) :=
    fun _ _ => rfl
  have hfield := R.field_analytic
  refine exists_analytic_volterra hU hΩ hy₀ (G := layerPolygonField R j) ?_ ?_
    (by linarith [R.state_positive] : (0 : ℝ) < R.stateRadius / 16) ?_
    (M := fun p σ => 2 * R.bound / R.fastRadius * (‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖))
    (L := fun p σ => 8 * R.bound / (R.fastRadius * R.stateRadius) * (‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖))
    ?_ ?_ ?_ ?_
  · -- analyticity in parameters and state
    intro σ hσ x hx
    obtain ⟨hp, hy⟩ := hx
    have hmem := passage_polygon_mem N hT hTt j hp hσ hy
    have h1 : AnalyticAt ℂ (fun x : (ℂ × LayerBoundedPoint S) × ℂ => Φ σ x.1) x :=
      (hΦ σ x.1 hp).comp analyticAt_fst
    have hη : AnalyticAt ℂ (fun x : (ℂ × LayerBoundedPoint S) × ℂ => x.1.2.2.2.2) x :=
      ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) (ℂ × ComplexSpace S.ordinaryDimension)).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) (ComplexSpace S.right.count × ℂ ×
          ComplexSpace S.ordinaryDimension)).comp
        ((ContinuousLinearMap.snd ℂ ℂ (LayerBoundedPoint S)).comp
          (ContinuousLinearMap.fst ℂ (ℂ × LayerBoundedPoint S) ℂ))))).analyticAt x
    have harg : AnalyticAt ℂ (fun x : (ℂ × LayerBoundedPoint S) × ℂ =>
        (((Φ σ x.1).2.1, x.2, x.1.2.2.2.2), (Φ σ x.1).2.2)) x :=
      (((analyticAt_fst.comp (analyticAt_snd.comp h1))).prod
        (analyticAt_snd.prod hη)).prod (analyticAt_snd.comp (analyticAt_snd.comp h1))
    have hF : AnalyticAt ℂ R.field (((Φ σ x.1).2.1, x.2, x.1.2.2.2.2), (Φ σ x.1).2.2) :=
      hfield _ ⟨hmem.1, hmem.2⟩
    exact (analyticAt_fst.comp h1).mul (AnalyticAt.comp (g := R.field) hF harg)
  · -- joint continuity
    intro x hx
    obtain ⟨hp, hσ, hy⟩ := hx
    have hmem := passage_polygon_mem N hT hTt j hp hσ hy
    have hre : 0 < x.1.1.re := passageDomain_re_pos N hT0 hp
    have h1 : ContinuousWithinAt (fun x : (ℂ × LayerBoundedPoint S) × ℝ × ℂ => Φ x.2.1 x.1)
        (passageDomain N T ×ˢ (Icc 0 1 ×ˢ passageStates R)) x := by
      have hc : ContinuousAt (fun x : (ℂ × LayerBoundedPoint S) × ℝ => Φ x.2 x.1) (x.1, x.2.1) :=
        (hΦc (x.1, x.2.1) hre).continuousAt
          ((Complex.continuous_re.comp (continuous_fst.comp continuous_fst)).isOpen_preimage _
            isOpen_Ioi |>.mem_nhds hre)
      have hpr : Continuous fun x : (ℂ × LayerBoundedPoint S) × ℝ × ℂ => (x.1, x.2.1) := by
        fun_prop
      exact (ContinuousAt.comp (g := fun x : (ℂ × LayerBoundedPoint S) × ℝ => Φ x.2 x.1)
        (f := fun x : (ℂ × LayerBoundedPoint S) × ℝ × ℂ => (x.1, x.2.1)) hc
        hpr.continuousAt).continuousWithinAt
    have hη : ContinuousWithinAt (fun x : (ℂ × LayerBoundedPoint S) × ℝ × ℂ => x.1.2.2.2.2)
        (passageDomain N T ×ˢ (Icc 0 1 ×ˢ passageStates R)) x := by
      exact Continuous.continuousWithinAt (by fun_prop)
    have hy' : ContinuousWithinAt (fun x : (ℂ × LayerBoundedPoint S) × ℝ × ℂ => x.2.2)
        (passageDomain N T ×ˢ (Icc 0 1 ×ˢ passageStates R)) x :=
      Continuous.continuousWithinAt (by fun_prop)
    have harg : ContinuousWithinAt (fun x : (ℂ × LayerBoundedPoint S) × ℝ × ℂ =>
        (((Φ x.2.1 x.1).2.1, x.2.2, x.1.2.2.2.2), (Φ x.2.1 x.1).2.2))
        (passageDomain N T ×ˢ (Icc 0 1 ×ˢ passageStates R)) x :=
      ((((continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt h1).prodMk
        (hy'.prodMk hη))).prodMk
        ((continuous_snd.comp continuous_snd).continuousAt.comp_continuousWithinAt h1)
    have hmem' : (((Φ x.2.1 x.1).2.1, x.2.2, x.1.2.2.2.2), (Φ x.2.1 x.1).2.2) ∈
        {y : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) |
          y.1 ∈ rectBox R ∧ ‖y.2‖ < R.fastRadius} := ⟨hmem.1, hmem.2⟩
    have hF : ContinuousAt R.field (((Φ x.2.1 x.1).2.1, x.2.2, x.1.2.2.2.2), (Φ x.2.1 x.1).2.2) :=
      (hfield _ hmem').continuousAt
    exact (continuous_fst.continuousAt.comp_continuousWithinAt h1).mul
      (ContinuousAt.comp_continuousWithinAt (g := R.field) hF harg)
  · -- the closed ball stays in the state disk
    intro p hp z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have h := hy₀b p hp
    calc ‖z - (S.base.stateCenter : ℂ)‖ ≤ ‖z - y₀ p‖ + ‖y₀ p - (S.base.stateCenter : ℂ)‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub z (y₀ p) (S.base.stateCenter : ℂ)
      _ < R.stateRadius / 2 := by linarith [R.state_positive]
  · -- sup bound
    intro p hp σ hσ y hy
    have hmem := passage_polygon_mem N hT hTt j hp hσ hy
    rw [hG (p, y) σ, norm_mul]
    have h := rectField_norm_le R hmem.1 hmem.2
    calc ‖(Φ σ p).1‖ * ‖R.field ((polygonPoint p.1 j σ / p.1, y, p.2.2.2.2),
          layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)‖ ≤
        ‖(Φ σ p).1‖ * (2 * R.bound / R.fastRadius * ‖(Φ σ p).2.2‖) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  · -- Lipschitz bound
    intro p hp σ hσ y hy y' hy'
    have hmem := passage_polygon_mem N hT hTt j hp hσ hy
    rw [hG (p, y) σ, hG (p, y') σ, ← mul_sub, norm_mul]
    rw [Metric.mem_ball, dist_eq_norm] at hy hy'
    have h := rectField_lipschitz R hmem.1.1 (passageDomain_parameter N hp) hy hy' hmem.2
    calc ‖(Φ σ p).1‖ * ‖R.field ((polygonPoint p.1 j σ / p.1, y, p.2.2.2.2),
          layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2) -
          R.field ((polygonPoint p.1 j σ / p.1, y', p.2.2.2.2),
          layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)‖ ≤
        ‖(Φ σ p).1‖ * (8 * R.bound / (R.fastRadius * R.stateRadius) * ‖(Φ σ p).2.2‖ * ‖y - y'‖) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  · intro p hp
    have hI := layerFastProfile_integral_le S hT hp.1 j p.2
    have hA := passageDomain_amplitude N hp
    have ha := passageAmplitude_le_contraction N
    have hb := R.bound_positive
    have hf := R.fast_positive
    have hs := R.state_positive
    refine ⟨(hcontΦ p hp).intervalIntegrable_of_Icc zero_le_one |>.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul]
    have hJ : ∫ σ in (0 : ℝ)..1, ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖ ≤
        3 * (2 * (R.stateRadius * R.fastRadius / (192 * R.bound))) := by
      have : ∫ σ in (0 : ℝ)..1, ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖ ≤
          3 * max ‖p.2.1‖ ‖p.2.2.1‖ := hI
      linarith
    calc 2 * R.bound / R.fastRadius * ∫ σ in (0 : ℝ)..1, ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖ ≤
        2 * R.bound / R.fastRadius * (3 * (2 * (R.stateRadius * R.fastRadius / (192 * R.bound)))) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = R.stateRadius / 16 := by field_simp; ring
  · intro p hp
    have hI := layerFastProfile_integral_le S hT hp.1 j p.2
    have hA := passageDomain_amplitude N hp
    have ha := passageAmplitude_le_contraction N
    have hb := R.bound_positive
    have hf := R.fast_positive
    have hs := R.state_positive
    refine ⟨(hcontΦ p hp).intervalIntegrable_of_Icc zero_le_one |>.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul]
    have hJ : ∫ σ in (0 : ℝ)..1, ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖ ≤
        3 * (2 * (R.stateRadius * R.fastRadius / (192 * R.bound))) := by
      have : ∫ σ in (0 : ℝ)..1, ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖ ≤
          3 * max ‖p.2.1‖ ‖p.2.2.1‖ := hI
      linarith
    calc 8 * R.bound / (R.fastRadius * R.stateRadius) *
          ∫ σ in (0 : ℝ)..1, ‖(Φ σ p).2.2‖ * ‖(Φ σ p).1‖ ≤
        8 * R.bound / (R.fastRadius * R.stateRadius) *
          (3 * (2 * (R.stateRadius * R.fastRadius / (192 * R.bound)))) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = 1 / 4 := by field_simp; ring
      _ ≤ 1 / 2 := by norm_num

end Segments

section RealPassage

variable {S : LayerSpec} {R : LayerRectification S}

theorem complexify_sub_layer {n : ℕ} (x y : Space n) :
    complexify x - complexify y = complexify (x - y) := by
  funext i
  simp [complexify]

theorem layerFastProfile_ofReal (S : LayerSpec) (q D : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (z : ℂ) (η : ComplexSpace S.ordinaryDimension) :
    layerFastProfile S (q : ℂ) (D : ℂ) (complexify e, complexify d, z, η) =
      complexify (a := layerFastDimension S)
        (Fin.append (fun i => e i * Real.exp (-(S.left.weight i : ℝ) * D))
          (fun i => d i * Real.exp (-(S.right.weight i : ℝ) * (q - D)))) := by
  funext i
  unfold layerFastProfile complexify
  unfold layerFastDimension at i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    push_cast
    ring_nf
  · simp only [Fin.append_right]
    push_cast
    ring_nf

/-- Along a polygon segment, the segment field is continuous in the segment
parameter for every continuous state path in the state disk. -/
theorem continuousOn_layerPolygonField_comp (N : LayerFormalNormalization R) {T : ℝ} (hT : 5 ≤ T)
    (hTt : ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    (j : Fin 3) {p : ℂ × LayerBoundedPoint S} (hp : p ∈ passageDomain N T) {u : ℝ → ℂ}
    (huc : ContinuousOn u (Icc 0 1)) (huΩ : ∀ τ ∈ Icc (0 : ℝ) 1, u τ ∈ passageStates R) :
    ContinuousOn (fun σ => layerPolygonField R j p σ (u σ)) (Icc 0 1) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  intro σ hσ
  have hmem := passage_polygon_mem N hT hTt j hp hσ (huΩ σ hσ)
  have hΦ : ContinuousWithinAt (fun σ : ℝ => (polygonVelocity p.1 j, polygonPoint p.1 j σ / p.1,
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)) (Icc 0 1) σ := by
    have h := (continuousOn_polygonArguments S j).comp (s := Icc (0 : ℝ) 1)
      (f := fun σ : ℝ => (p, σ)) (continuous_const.prodMk continuous_id).continuousOn
      (fun σ _ => (passageDomain_re_pos N hT0 hp :
        0 < ((p, σ) : (ℂ × LayerBoundedPoint S) × ℝ).1.1.re))
    exact h σ hσ
  have hmem' : ((polygonPoint p.1 j σ / p.1, u σ, p.2.2.2.2),
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2) ∈
      {y : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) |
        y.1 ∈ rectBox R ∧ ‖y.2‖ < R.fastRadius} := ⟨hmem.1, hmem.2⟩
  have hF := (R.field_analytic _ hmem').continuousAt
  have harg : ContinuousWithinAt (fun σ : ℝ => ((polygonPoint p.1 j σ / p.1, u σ, p.2.2.2.2),
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)) (Icc 0 1) σ :=
    ((continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt hΦ |>.prodMk
      ((huc σ hσ).prodMk continuousWithinAt_const)).prodMk
      ((continuous_snd.comp continuous_snd).continuousAt.comp_continuousWithinAt hΦ)
  exact (continuous_fst.continuousAt.comp_continuousWithinAt hΦ).mul
    (ContinuousAt.comp_continuousWithinAt (g := R.field) hF harg)

theorem polygonPoint_ofReal {q : ℝ} {j : Fin 3} {D₀ v : ℝ} (hS : polygonStart (q : ℂ) j = D₀)
    (hV : polygonVelocity (q : ℂ) j = v) (σ : ℝ) :
    polygonPoint (q : ℂ) j σ = ((D₀ + σ * v : ℝ) : ℂ) := by
  simp [polygonPoint, hS, hV]

/-- For real clocks and real bounded arguments, the segment field is real on
real states. -/
theorem layerPolygonField_real (N : LayerFormalNormalization R) {T : ℝ} (hT : 5 ≤ T)
    (hTt : ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    (j : Fin 3) {q : ℝ} (hq : 0 < q) {e : Space S.left.count} {d : Space S.right.count} {z : ℝ}
    {η : Space S.ordinaryDimension}
    (hp : ((q : ℂ), complexify e, complexify d, (z : ℂ), complexify η) ∈ passageDomain N T)
    {D₀ v : ℝ} (hS : polygonStart (q : ℂ) j = D₀) (hV : polygonVelocity (q : ℂ) j = v)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {y : ℂ} (hy : y ∈ passageStates R) (hyr : y.im = 0) :
    (layerPolygonField R j ((q : ℂ), complexify e, complexify d, (z : ℂ), complexify η) σ y).im = 0 := by
  have hmem := passage_polygon_mem N hT hTt j hp hσ hy
  have hpt := polygonPoint_ofReal hS hV σ
  have hy' : y = ((y.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hyr])
  have hdiv : polygonPoint (q : ℂ) j σ / (q : ℂ) = (((D₀ + σ * v) / q : ℝ) : ℂ) := by
    rw [hpt, Complex.ofReal_div]
  dsimp only at hmem
  rw [hdiv, hpt, layerFastProfile_ofReal] at hmem
  rw [hy'] at hmem
  unfold layerPolygonField
  dsimp only
  rw [hV, hdiv, hpt, layerFastProfile_ofReal, hy']
  have hF := rectField_real R hmem.1 hmem.2
  rw [Complex.mul_im, hF]
  simp

/-- On one real polygon segment the actual passage is the base flow of the
real segment solution: both solve the original layer equation in the slow
time with the same initial value. Source: `07-regular.tex:117–125`. -/
theorem layerSegment_agree (N : LayerFormalNormalization R) {T : ℝ} (hT : 5 ≤ T)
    (hTt : ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    (j : Fin 3) {q : ℝ} (hq : 0 < q) {e : Space S.left.count} {d : Space S.right.count} {z : ℝ}
    {η : Space S.ordinaryDimension}
    (hp : ((q : ℂ), complexify e, complexify d, (z : ℂ), complexify η) ∈ passageDomain N T)
    {D₀ v : ℝ} (hv : 0 < v) (hS : polygonStart (q : ℂ) j = D₀)
    (hV : polygonVelocity (q : ℂ) j = v) (ha : 0 ≤ D₀ / q) (hb : (D₀ + v) / q ≤ 1)
    {u : ℝ → ℂ}
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, u τ = u 0 + ∫ σ in (0 : ℝ)..τ,
      layerPolygonField R j ((q : ℂ), complexify e, complexify d, (z : ℂ), complexify η) σ (u σ))
    (huc : ContinuousOn u (Icc 0 1)) (hur : ∀ τ ∈ Icc (0 : ℝ) 1, (u τ).im = 0)
    (hub : ∀ τ ∈ Icc (0 : ℝ) 1, ‖u τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4)
    {δ : ℝ → ℝ} (hδc : ContinuousOn δ (Icc (D₀ / q) ((D₀ + v) / q)))
    (hδ : ∀ t ∈ Ico (D₀ / q) ((D₀ + v) / q),
      HasDerivWithinAt δ (layerRealField S q e d η t (δ t)) (Ici t) t)
    (h0 : δ (D₀ / q) = S.base.flow (η, D₀ / q, (u 0).re)) :
    ∀ s ∈ Icc (D₀ / q) ((D₀ + v) / q),
      δ s = S.base.flow (η, s, (u ((q * s - D₀) / v)).re) := by
  have hRs := R.state_positive
  have hR16 := R.state_inside
  let τ : ℝ → ℝ := fun s => (q * s - D₀) / v
  have hτ : ∀ s ∈ Icc (D₀ / q) ((D₀ + v) / q), τ s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have h1 := (div_le_iff₀ hq).mp hs.1
    have h2 := (le_div_iff₀ hq).mp hs.2
    constructor
    · exact div_nonneg (by linarith) hv.le
    · rw [div_le_one hv]; linarith
  have hs01 : ∀ s ∈ Icc (D₀ / q) ((D₀ + v) / q), s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩
  have huΩ : ∀ τ ∈ Icc (0 : ℝ) 1, u τ ∈ passageStates R := by
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hub τ hτ]
  let y : ℝ → ℝ := fun s => (u (τ s)).re
  have hyb : ∀ s ∈ Icc (D₀ / q) ((D₀ + v) / q),
      |y s - S.base.stateCenter| < R.stateRadius / 4 := by
    intro s hs
    have h := hub (τ s) (hτ s hs)
    calc |y s - S.base.stateCenter| = |(u (τ s) - (S.base.stateCenter : ℂ)).re| := by simp [y]
      _ ≤ ‖u (τ s) - (S.base.stateCenter : ℂ)‖ := Complex.abs_re_le_norm _
      _ < R.stateRadius / 4 := h
  have hAp := passageAmplitude_le_profile N
  have hA0 := passageAmplitude_pos N
  have he : ‖e‖ < S.profileRadius := by
    have h1 := hp.2.1
    dsimp only at h1
    rw [norm_complexify_layer] at h1
    linarith
  have hd : ‖d‖ < S.profileRadius := by
    have h1 := hp.2.2.1
    dsimp only at h1
    rw [norm_complexify_layer] at h1
    linarith
  have hη : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius := by
    have h1 := hp.2.2.2.2
    dsimp only at h1
    rw [complexify_sub_layer, norm_complexify_layer] at h1
    have := passageParameter_le_base N
    have := passageParameter_pos N
    linarith
  have hdom : MapsTo (fun s => (η, s, y s)) (Icc (D₀ / q) ((D₀ + v) / q)) S.base.largerDomain :=
    fun s hs => S.base.room η (y s) s hη (by linarith [hyb s hs]) (hs01 s hs)
  let γ : ℝ → ℝ := fun s => S.base.flow (η, s, y s)
  have hγO : ∀ s ∈ Icc (D₀ / q) ((D₀ + v) / q), (s, γ s) ∈ layerRealFieldDomain S q e d η :=
    fun s hs => baseFlow_mem_layerRealFieldDomain S hq.le he hd hη (hs01 s hs)
      (by linarith [hyb s hs])
  have hτc : Continuous τ := by fun_prop
  have hyc : ContinuousOn y (Icc (D₀ / q) ((D₀ + v) / q)) :=
    Complex.continuous_re.comp_continuousOn (huc.comp hτc.continuousOn hτ)
  have hγc : ContinuousOn γ (Icc (D₀ / q) ((D₀ + v) / q)) :=
    S.base.flow_analytic.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk hyc)) hdom
  have hγ' : ∀ s ∈ Ico (D₀ / q) ((D₀ + v) / q),
      HasDerivWithinAt γ (layerRealField S q e d η s (γ s)) (Ici s) s := by
    intro s hs
    have hsI : s ∈ Icc (D₀ / q) ((D₀ + v) / q) := Ico_subset_Icc_self hs
    have hτs : (q * s - D₀) / v ∈ Icc (0 : ℝ) 1 := hτ s hsI
    have hstate := layerSegment_state_hasDerivWithinAt hu
      (continuousOn_layerPolygonField_comp N hT hTt j hp huc huΩ) hq hv hs
    have hpt : polygonPoint (q : ℂ) j ((q * s - D₀) / v) = ((q * s : ℝ) : ℂ) := by
      rw [polygonPoint_ofReal hS hV]
      congr 1
      field_simp
      ring
    have hus : u ((q * s - D₀) / v) = (((u ((q * s - D₀) / v)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hur _ hτs])
    have htime : ((q * s : ℝ) : ℂ) / (q : ℂ) = (s : ℂ) := by
      have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      field_simp
    set F : ℂ := R.field (((s : ℂ), (((u ((q * s - D₀) / v)).re : ℝ) : ℂ), complexify η),
          layerFastProfile S (q : ℂ) ((q * s : ℝ) : ℂ)
            (complexify e, complexify d, (0 : ℂ), complexify η)) with hFdef
    have key : layerPolygonField R j ((q : ℂ), complexify e, complexify d, (z : ℂ), complexify η)
        ((q * s - D₀) / v) (u ((q * s - D₀) / v)) = (v : ℂ) * F := by
      unfold layerPolygonField
      dsimp only
      rw [hV, hpt, htime, hus]
      rfl
    have hfast := (passage_polygon_mem N hT hTt j hp hτs (huΩ _ hτs)).2
    dsimp only at hfast
    rw [hpt] at hfast
    have hpar := passageDomain_parameter N hp
    dsimp only at hpar
    have hbox : ((s : ℂ), (((u ((q * s - D₀) / v)).re : ℝ) : ℂ), complexify η) ∈ rectBox R := by
      refine ⟨⟨s, hs01 s hsI, by simp [R.time_positive]⟩, ?_, hpar⟩
      have h := hyb s hsI
      have : ‖(((u ((q * s - D₀) / v)).re : ℝ) : ℂ) - (S.base.stateCenter : ℂ)‖ =
          |(u ((q * s - D₀) / v)).re - S.base.stateCenter| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [this]
      exact lt_trans h (by linarith)
    have hval : q / v * ((v : ℂ) * F).re = q * F.re := by
      rw [Complex.re_ofReal_mul]
      field_simp
    rw [key, hval] at hstate
    exact baseFlow_layer_hasDerivWithinAt R (y := y) (hs01 s hsI) hbox hfast hstate
  have hstart : γ (D₀ / q) = δ (D₀ / q) := by
    rw [h0]
    have : τ (D₀ / q) = 0 := by
      simp only [τ]
      field_simp
      ring
    simp only [γ, y, this]
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (F := fun x : ℝ × ℝ => layerRealField S q e d η x.1 x.2)
    (analyticOnNhd_layerRealField S q e d η) hγc hγO hγ' hδc hδ hstart
  intro s hs
  exact (heq hs).symm

end RealPassage

/-- For a compatible certificate the continued passage, evaluated at the real
clock and the complexified real arguments, is the actual transfer.
Source: `07-regular.tex:117–125`. -/
theorem layerPassage_real_identity {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {T : ℝ} (hT5 : 5 ≤ T)
    (hTt : ∀ q ∈ clockSector T 3, ∀ j : Fin 3, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    {u₀ u₁ u₂ : ℂ × LayerBoundedPoint S → ℝ → ℂ}
    (hu₀c : ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => u₀ x.1 x.2)
      (passageDomain N T ×ˢ Icc 0 1))
    (hu₁c : ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => u₁ x.1 x.2)
      (passageDomain N T ×ˢ Icc 0 1))
    (hu₂c : ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => u₂ x.1 x.2)
      (passageDomain N T ×ˢ Icc 0 1))
    (hu₀e : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u₀ p τ - p.2.2.2.1‖ ≤ R.stateRadius / 16 ∧
      u₀ p τ = p.2.2.2.1 + ∫ σ in (0 : ℝ)..τ, layerPolygonField R 0 p σ (u₀ p σ))
    (hu₁e : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u₁ p τ - u₀ p 1‖ ≤ R.stateRadius / 16 ∧
      u₁ p τ = u₀ p 1 + ∫ σ in (0 : ℝ)..τ, layerPolygonField R 1 p σ (u₁ p σ))
    (hu₂e : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u₂ p τ - u₁ p 1‖ ≤ R.stateRadius / 16 ∧
      u₂ p τ = u₁ p 1 + ∫ σ in (0 : ℝ)..τ, layerPolygonField R 2 p σ (u₂ p σ))
    (hu₀r : ∀ p ∈ passageDomain N T, (p.2.2.2.1).im = 0 →
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ passageStates R, y.im = 0 →
        (layerPolygonField R 0 p σ y).im = 0) → ∀ τ ∈ Icc (0 : ℝ) 1, (u₀ p τ).im = 0)
    (hu₁r : ∀ p ∈ passageDomain N T, (u₀ p 1).im = 0 →
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ passageStates R, y.im = 0 →
        (layerPolygonField R 1 p σ y).im = 0) → ∀ τ ∈ Icc (0 : ℝ) 1, (u₁ p τ).im = 0)
    (hu₂r : ∀ p ∈ passageDomain N T, (u₁ p 1).im = 0 →
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ passageStates R, y.im = 0 →
        (layerPolygonField R 2 p σ y).im = 0) → ∀ τ ∈ Icc (0 : ℝ) 1, (u₂ p τ).im = 0)
    (hb₀ : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u₀ p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 8)
    (hb₁ : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u₁ p τ - (S.base.stateCenter : ℂ)‖ < 3 * R.stateRadius / 16)
    (hb₂ : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u₂ p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4)
    {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : (passageSize N T hT5).Compatible C) (x : Space a) (hx : x ∈ K.domain) :
    (K.transfer x : ℂ) = R.flow ((1 : ℂ), u₂ ((layerClock C x : ℂ), layerBoundedArguments C x) 1,
      (layerBoundedArguments C x).2.2.2) := by
  rcases hL : C.layout x with ⟨q, e, d, z, η⟩
  have hadm := C.admitted x
  rw [hL] at hadm
  obtain ⟨hqC, heC, hdC, hzC, hηC⟩ := hadm.mp hx
  have hinput := C.input_identity x hx
  rw [hL] at hinput
  have hfield : ∀ t ∈ Icc (0 : ℝ) 1, K.field (x, t, K.solution x t) =
      layerRealField S q e d η t (K.solution x t) := by
    intro t ht
    have h := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
    rw [hL] at h
    exact h
  have hclock : layerClock C x = q := by simp [layerClock, hL]
  have hargs : layerBoundedArguments C x = (complexify e, complexify d, (z : ℂ), complexify η) := by
    simp [layerBoundedArguments, hL]
  rw [hclock, hargs]
  dsimp only
  set p : ℂ × LayerBoundedPoint S := ((q : ℂ), complexify e, complexify d, (z : ℂ), complexify η)
    with hpdef
  -- the real point lies in the passage domain
  have hTq : T < q := lt_of_le_of_lt hC.1 hqC
  have hq0 : 0 < q := by linarith
  have hA0 := passageAmplitude_pos N
  have hP0 := passageParameter_pos N
  have hI0 := passageInput_pos N
  have hRs := R.state_positive
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp : p ∈ passageDomain N T := by
    refine ⟨real_mem_clockSector hT5 hTq, ?_, ?_, ?_, ?_⟩
    · show ‖complexify e‖ < 2 * passageAmplitude N
      rw [norm_complexify_layer]
      have := hC.2.1
      change C.amplitude ≤ passageAmplitude N at this
      linarith
    · show ‖complexify d‖ < 2 * passageAmplitude N
      rw [norm_complexify_layer]
      have := hC.2.1
      change C.amplitude ≤ passageAmplitude N at this
      linarith
    · show ‖(z : ℂ) - (S.base.stateCenter : ℂ)‖ < 2 * passageInput N
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := hC.2.2.1
      change C.inputRadius ≤ passageInput N at this
      linarith
    · show ‖complexify η - complexify S.base.parameterCenter‖ < 2 * passageParameter N
      rw [complexify_sub_layer, norm_complexify_layer]
      have := hC.2.2.2
      change C.parameterSlack ≤ passageParameter N at this
      linarith
  have hlogpos : 0 < Real.log q := Real.log_pos (by linarith)
  have h3log : 3 * Real.log q < q := by
    have h := (real_mem_clockSector hT5 hTq).2
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using h
  have hclog : Complex.log (q : ℂ) = ((Real.log q : ℝ) : ℂ) := (Complex.ofReal_log hq0.le).symm
  have hS0 : polygonStart (q : ℂ) 0 = ((0 : ℝ) : ℂ) := by simp [polygonStart]
  have hV0 : polygonVelocity (q : ℂ) 0 = ((Real.log q : ℝ) : ℂ) := by
    simp [polygonVelocity, polygonOffset, hclog]
  have hS1 : polygonStart (q : ℂ) 1 = ((Real.log q : ℝ) : ℂ) := by
    simp [polygonStart, polygonOffset, hclog]
  have hV1 : polygonVelocity (q : ℂ) 1 = ((q - 2 * Real.log q : ℝ) : ℂ) := by
    simp [polygonVelocity, polygonOffset, hclog]
  have hS2 : polygonStart (q : ℂ) 2 = ((q - Real.log q : ℝ) : ℂ) := by
    simp [polygonStart, polygonOffset, hclog]
  have hV2 : polygonVelocity (q : ℂ) 2 = ((Real.log q : ℝ) : ℂ) := by
    simp [polygonVelocity, polygonOffset, hclog]
  -- reality of the segment solutions
  have hr₀ := hu₀r p hp (by simp [p]) (fun σ hσ y hy hyr =>
    layerPolygonField_real N hT5 hTt 0 hq0 hp hS0 hV0 hσ hy hyr)
  have hr₁ := hu₁r p hp (hr₀ 1 h1mem) (fun σ hσ y hy hyr =>
    layerPolygonField_real N hT5 hTt 1 hq0 hp hS1 hV1 hσ hy hyr)
  have hr₂ := hu₂r p hp (hr₁ 1 h1mem) (fun σ hσ y hy hyr =>
    layerPolygonField_real N hT5 hTt 2 hq0 hp hS2 hV2 hσ hy hyr)
  -- the actual solution
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (K.solution x) (layerRealField S q e d η t (K.solution x t)) t := by
    intro t ht
    rw [← hfield t ht]
    exact K.solution_derivative x hx t ht
  have hsolc : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ContinuousOn (K.solution x) (Icc a b) :=
    fun a b ha hb t ht => (hsol t ⟨ha.trans ht.1, ht.2.trans hb⟩).continuousAt.continuousWithinAt
  have hsol' : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ t ∈ Ico a b,
      HasDerivWithinAt (K.solution x) (layerRealField S q e d η t (K.solution x t)) (Ici t) t :=
    fun a b ha hb t ht => (hsol t ⟨ha.trans ht.1, ht.2.le.trans hb⟩).hasDerivWithinAt
  -- the segment solutions as paths
  have hpath : ∀ {u : ℂ × LayerBoundedPoint S → ℝ → ℂ},
      ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => u x.1 x.2)
        (passageDomain N T ×ˢ Icc 0 1) → ContinuousOn (u p) (Icc 0 1) :=
    fun hu => hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hτ => ⟨hp, hτ⟩)
  have h00 : u₀ p 0 = (z : ℂ) := by simpa using (hu₀e p hp 0 h0mem).2
  have h10 : u₁ p 0 = u₀ p 1 := by simpa using (hu₁e p hp 0 h0mem).2
  have h20 : u₂ p 0 = u₁ p 1 := by simpa using (hu₂e p hp 0 h0mem).2
  have he₀ : ∀ τ ∈ Icc (0 : ℝ) 1, u₀ p τ = u₀ p 0 + ∫ σ in (0 : ℝ)..τ,
      layerPolygonField R 0 p σ (u₀ p σ) := fun τ hτ => by rw [h00]; exact (hu₀e p hp τ hτ).2
  have he₁ : ∀ τ ∈ Icc (0 : ℝ) 1, u₁ p τ = u₁ p 0 + ∫ σ in (0 : ℝ)..τ,
      layerPolygonField R 1 p σ (u₁ p σ) := fun τ hτ => by rw [h10]; exact (hu₁e p hp τ hτ).2
  have he₂ : ∀ τ ∈ Icc (0 : ℝ) 1, u₂ p τ = u₂ p 0 + ∫ σ in (0 : ℝ)..τ,
      layerPolygonField R 2 p σ (u₂ p σ) := fun τ hτ => by rw [h20]; exact (hu₂e p hp τ hτ).2
  have hq' : q ≠ 0 := hq0.ne'
  have hl' : Real.log q ≠ 0 := hlogpos.ne'
  -- segment 0
  have hb0 : (0 + Real.log q) / q ≤ 1 := by rw [zero_add, div_le_one hq0]; linarith
  have hA₀ := layerSegment_agree N hT5 hTt 0 hq0 hp hlogpos hS0 hV0 (by simp) hb0 he₀ (hpath hu₀c)
    hr₀ (fun τ hτ => by linarith [hb₀ p hp τ hτ]) (hsolc _ _ (by simp) hb0)
    (hsol' _ _ (by simp) hb0) (by
      rw [zero_div, h00, Complex.ofReal_re, K.solution_initial x hx, hinput,
        S.base.initial η z (S.base.room η z 0 (hηC.trans C.parameterSlack_small)
          (hzC.trans C.inputRadius_small) h0mem)])
  -- segment 1
  have hv1 : 0 < q - 2 * Real.log q := by linarith
  have ha1 : 0 ≤ Real.log q / q := div_nonneg hlogpos.le hq0.le
  have hb1 : (Real.log q + (q - 2 * Real.log q)) / q ≤ 1 := by
    rw [div_le_one hq0]; linarith
  have hA₁ := layerSegment_agree N hT5 hTt 1 hq0 hp hv1 hS1 hV1 ha1 hb1 he₁ (hpath hu₁c)
    hr₁ (fun τ hτ => by linarith [hb₁ p hp τ hτ]) (hsolc _ _ ha1 hb1) (hsol' _ _ ha1 hb1) (by
      have h := hA₀ (Real.log q / q) ⟨by simp [ha1], by simp⟩
      have hτ : (q * (Real.log q / q) - 0) / Real.log q = 1 := by field_simp; ring
      rw [h, hτ, h10])
  -- segment 2
  have ha2 : 0 ≤ (q - Real.log q) / q := div_nonneg (by linarith) hq0.le
  have hb2 : (q - Real.log q + Real.log q) / q ≤ 1 := by
    rw [sub_add_cancel, div_self hq']
  have hA₂ := layerSegment_agree N hT5 hTt 2 hq0 hp hlogpos hS2 hV2 ha2 hb2 he₂ (hpath hu₂c)
    hr₂ (fun τ hτ => by linarith [hb₂ p hp τ hτ]) (hsolc _ _ ha2 hb2) (hsol' _ _ ha2 hb2) (by
      have hmem : (q - Real.log q) / q ∈
          Icc (Real.log q / q) ((Real.log q + (q - 2 * Real.log q)) / q) := by
        constructor
        · exact div_le_div_of_nonneg_right (by linarith) hq0.le
        · exact le_of_eq (by ring_nf)
      have h := hA₁ _ hmem
      have hτ : (q * ((q - Real.log q) / q) - Real.log q) / (q - 2 * Real.log q) = 1 := by
        rw [div_eq_one_iff_eq hv1.ne']
        field_simp
        ring
      rw [h, hτ, h20])
  have hfinal := hA₂ 1 ⟨by rw [div_le_one hq0]; linarith, by rw [sub_add_cancel, div_self hq']⟩
  have hτ1 : (q * 1 - (q - Real.log q)) / Real.log q = 1 := by
    rw [div_eq_one_iff_eq hl']; ring
  rw [hτ1] at hfinal
  -- the output at the real point
  have hu21 : u₂ p 1 = (((u₂ p 1).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hr₂ 1 h1mem])
  have hpar := passageDomain_parameter N hp
  have hbox : (((1 : ℝ) : ℂ), (((u₂ p 1).re : ℝ) : ℂ), complexify η) ∈ rectBox R := by
    refine ⟨⟨1, h1mem, by simp [R.time_positive]⟩, ?_, hpar⟩
    have h := hb₂ p hp 1 h1mem
    have h' : |(u₂ p 1).re - S.base.stateCenter| ≤ ‖u₂ p 1 - (S.base.stateCenter : ℂ)‖ := by
      have := Complex.abs_re_le_norm (u₂ p 1 - (S.base.stateCenter : ℂ))
      simpa using this
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  rw [hu21, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, R.flow_real 1 _ η hbox,
    K.transfer_identity x hx, hfinal]

/-- Choose fixed numerical rooms from the original field, its base-flow
rectification and its canonical normalization; on them the actual passage
extends holomorphically: base-flow inverse, the polygon
`0, S, q - S, q` with `S = log q`, the layer integral bound, the integral
equation with a fixed state margin, and agreement with the real passage.
Source: `07-regular.tex:3–8,62–136`. -/
theorem exists_layerComplexPassage {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) : ∃ B : LayerLibrarySize N, Nonempty (LayerComplexPassage B) := by
  obtain ⟨T, hT5, hTt⟩ := exists_polygonThreshold R.time_positive
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hRs := R.state_positive
  have hin := passageInput_le_state N
  have hin0 := passageInput_pos N
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- segment 0, from the input state
  have hz : AnalyticOnNhd ℂ (fun p : ℂ × LayerBoundedPoint S => p.2.2.2.1) (passageDomain N T) :=
    fun p _ => ((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) (ℂ × ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) (ComplexSpace S.right.count × ℂ ×
        ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ ℂ (LayerBoundedPoint S))))).analyticAt p
  have hzb : ∀ p ∈ passageDomain N T,
      ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 16 := fun p hp => by
    have := hp.2.2.2.1
    linarith
  obtain ⟨u₀, hu₀a, hu₀c, hu₀e, hu₀r⟩ :=
    layerSegment_volterra N hT5 hTt 0 hz (fun p hp => by linarith [hzb p hp])
  have hb₀ : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u₀ p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 8 := by
    intro p hp τ hτ
    have h1 := (hu₀e p hp τ hτ).1
    have h2 := hzb p hp
    calc ‖u₀ p τ - (S.base.stateCenter : ℂ)‖ ≤
        ‖u₀ p τ - p.2.2.2.1‖ + ‖p.2.2.2.1 - (S.base.stateCenter : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R.stateRadius / 8 := by linarith
  -- segment 1
  obtain ⟨u₁, hu₁a, hu₁c, hu₁e, hu₁r⟩ :=
    layerSegment_volterra N hT5 hTt 1 (hu₀a 1 h1mem) (fun p hp => by linarith [hb₀ p hp 1 h1mem])
  have hb₁ : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u₁ p τ - (S.base.stateCenter : ℂ)‖ < 3 * R.stateRadius / 16 := by
    intro p hp τ hτ
    have h1 := (hu₁e p hp τ hτ).1
    have h2 := hb₀ p hp 1 h1mem
    calc ‖u₁ p τ - (S.base.stateCenter : ℂ)‖ ≤
        ‖u₁ p τ - u₀ p 1‖ + ‖u₀ p 1 - (S.base.stateCenter : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 3 * R.stateRadius / 16 := by linarith
  -- segment 2
  obtain ⟨u₂, hu₂a, hu₂c, hu₂e, hu₂r⟩ :=
    layerSegment_volterra N hT5 hTt 2 (hu₁a 1 h1mem) (fun p hp => by linarith [hb₁ p hp 1 h1mem])
  have hb₂ : ∀ p ∈ passageDomain N T, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u₂ p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4 := by
    intro p hp τ hτ
    have h1 := (hu₂e p hp τ hτ).1
    have h2 := hb₁ p hp 1 h1mem
    calc ‖u₂ p τ - (S.base.stateCenter : ℂ)‖ ≤
        ‖u₂ p τ - u₁ p 1‖ + ‖u₁ p 1 - (S.base.stateCenter : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R.stateRadius / 4 := by linarith
  obtain ⟨M, hM⟩ := exists_flow_bound_at_one R (ρ := R.stateRadius / 4)
    (π := 2 * passageParameter N) (by linarith)
    (by linarith [passageParameter_le_rect N, passageParameter_pos N])
  have hT9 : (5 : ℝ) ≤ T + 9 := by linarith
  -- the passage sector `(T + 9, 4)` lies in the sector `(T, 3)` of the construction
  have hin : ∀ p : ℂ × LayerBoundedPoint S,
      p ∈ clockSector (T + 9) 4 ×ˢ layerBoundedBox S (2 * passageAmplitude N) (2 * passageInput N)
        (2 * passageParameter N) → p ∈ passageDomain N T :=
    fun p hp => ⟨clockSector_ball_subset hT5 hp.1 (Metric.mem_ball_self one_pos), hp.2⟩
  have hana : AnalyticOnNhd ℂ (fun p : ℂ × LayerBoundedPoint S => R.flow ((1 : ℂ), u₂ p 1, p.2.2.2.2))
      (passageDomain N T) := by
    intro p hp
    have hmem : ((1 : ℂ), u₂ p 1, p.2.2.2.2) ∈ rectBox R :=
      ⟨⟨1, h1mem, by simp [R.time_positive]⟩, by linarith [hb₂ p hp 1 h1mem],
        passageDomain_parameter N hp⟩
    have hη : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => p.2.2.2.2) p :=
      ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) (ℂ × ComplexSpace S.ordinaryDimension)).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) (ComplexSpace S.right.count × ℂ ×
          ComplexSpace S.ordinaryDimension)).comp
        (ContinuousLinearMap.snd ℂ ℂ (LayerBoundedPoint S))))).analyticAt p
    exact AnalyticAt.comp (g := R.flow) (R.flow_analytic _ hmem)
      (analyticAt_const.prod ((hu₂a 1 h1mem p hp).prod hη))
  refine ⟨passageSize N (T + 9) hT9, ⟨{
    output := fun q w => R.flow ((1 : ℂ), u₂ (q, w) 1, w.2.2.2)
    sectorThreshold := T + 9
    sectorSlope := 4
    sectorSlope_positive := by norm_num
    analytic := fun p hp => hana p (hin p hp)
    real_identity := ?_
    real_sector := fun _ hq => real_mem_clockSector_inner hT5 hq
    amplitude_small := passageAmplitude_le_charge N
    segment := ![u₀, u₁, u₂]
    segment_continuous := ?_
    segment_start := ?_
    segment_equation := ?_
    segment_states := ?_
    output_eq := fun _ _ => rfl
    outerThreshold := T
    outerSlope := 3
    outerThreshold_nonneg := hT0
    outer_analytic := hana
    sector_margin := fun _ hq => clockSector_ball_subset hT5 hq
    outputBound := M
    output_bounded := fun p hp => hM _ _ (hb₂ p hp 1 h1mem).le
      (le_of_lt (show ‖p.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * passageParameter N from
        hp.2.2.2.2)) }⟩⟩
  · intro a K C hC x hx
    exact layerPassage_real_identity N hT5 hTt hu₀c hu₁c hu₂c hu₀e hu₁e hu₂e hu₀r hu₁r hu₂r
      hb₀ hb₁ hb₂ C ⟨le_trans (by show T ≤ T + 9; linarith) hC.1, hC.2⟩ x hx
  · intro j
    fin_cases j
    · exact hu₀c.mono (Set.prod_mono (fun p hp => hin p hp) subset_rfl)
    · exact hu₁c.mono (Set.prod_mono (fun p hp => hin p hp) subset_rfl)
    · exact hu₂c.mono (Set.prod_mono (fun p hp => hin p hp) subset_rfl)
  · intro p hp'
    have hp := hin p hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using (hu₀e p hp 0 h0mem).2
    · simpa using (hu₁e p hp 0 h0mem).2
    · simpa using (hu₂e p hp 0 h0mem).2
  · intro j p hp' τ hτ
    have hp := hin p hp'
    fin_cases j
    · have h0 : u₀ p 0 = p.2.2.2.1 := by simpa using (hu₀e p hp 0 h0mem).2
      simpa [h0] using (hu₀e p hp τ hτ).2
    · have h0 : u₁ p 0 = u₀ p 1 := by simpa using (hu₁e p hp 0 h0mem).2
      simpa [h0] using (hu₁e p hp τ hτ).2
    · have h0 : u₂ p 0 = u₁ p 1 := by simpa using (hu₂e p hp 0 h0mem).2
      simpa [h0] using (hu₂e p hp τ hτ).2
  · intro j p hp' τ hτ
    have hp := hin p hp'
    have hRs4 : 0 < R.stateRadius := R.state_positive
    fin_cases j
    · have := hb₀ p hp τ hτ
      show ‖u₀ p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4
      linarith
    · have := hb₁ p hp τ hτ
      show ‖u₁ p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4
      linarith
    · have := hb₂ p hp τ hτ
      simpa using this

end Hilbert16.OneRateLayers
