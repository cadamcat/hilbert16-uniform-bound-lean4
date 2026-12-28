import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.Pending.CompositionCoefficient
import Hilbert16.OneRateLayers.Pending.EvalLastCongr
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.LayerTaylorZero
import Hilbert16.OneRateLayers.Pending.ParamDerivCoefficient
import Hilbert16.OneRateLayers.Pending.ScaleCoefficient
import Hilbert16.OneRateLayers.ReducedSystemDefs
import Hilbert16.OneRateLayers.ResidualSeries
/-!
# Taylor coefficients of the terms of the normalization residual

At a point of the doubled box the field at the transformed state has the
formal compositions of the canonical transform as Taylor coefficients, the
weighted slow derivative has the shifted slow derivatives, the state
derivative has the state derivatives, and the derivative along the layer flow
multiplies each coefficient by the imbalance of its fast index.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

variable {S : LayerSpec} {R : LayerRectification S}

/-- The doubled box of the normalization. -/
abbrev layerBox2 (N : LayerFormalNormalization R) : Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius) (2 * N.stateRadius)
    (2 * N.parameterRadius)

theorem layerBox2_subset (N : LayerFormalNormalization R) : layerBox2 N ⊆ layerBox4 N := by
  rintro x ⟨⟨s, hs, h1⟩, h2, h3⟩
  exact ⟨⟨s, hs, by linarith [N.time_positive]⟩, by linarith [N.state_positive],
    by linarith [N.parameter_positive]⟩

theorem norm_fastPart_le {n : ℕ} (Z : ComplexSpace (n + 1)) :
    ‖(fun i : Fin n => Z (Fin.castAdd 1 i))‖ ≤ ‖Z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).mpr fun i => norm_le_pi_norm Z _

theorem analyticAt_fastPart {n : ℕ} (Z : ComplexSpace (n + 1)) :
    AnalyticAt ℂ (fun Z : ComplexSpace (n + 1) => fun i : Fin n => Z (Fin.castAdd 1 i)) Z :=
  analyticAt_pi_iff.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) (Fin.castAdd 1 i)).analyticAt _

theorem analyticAt_coord {n : ℕ} (Z : ComplexSpace n) (i : Fin n) :
    AnalyticAt ℂ (fun Z : ComplexSpace n => Z i) Z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _

/-- The reduced transform along an analytic curve of slow points, jointly in the
curve parameter and the fast-and-slow variables. -/
theorem chargeTransform_curve_analytic (N : LayerFormalNormalization R) (K J : ℕ)
    {c : ℂ → OneRatePoint S.ordinaryDimension} {U : Set ℂ} (hc : AnalyticOnNhd ℂ c U)
    (hmem : ∀ s ∈ U, c s ∈ layerBox4 N) :
    AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace (layerFastDimension S + 1) =>
      layerSelectedSeries S N.transform (chargeRetained S K) J (c q.1) q.2)
      (U ×ˢ Metric.ball 0 N.fastRadius) := by
  intro q hq
  have hT := analyticOnNhd_chargeTransform N K J
    (c q.1, (fun i => q.2 (Fin.castAdd 1 i)), q.2 (Fin.last _))
    ⟨hmem q.1 hq.1, mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_fastPart_le q.2)
      (mem_ball_zero_iff.mp hq.2)), mem_univ _⟩
  have hmap : AnalyticAt ℂ (fun q : ℂ × ComplexSpace (layerFastDimension S + 1) =>
      (c q.1, (fun i => q.2 (Fin.castAdd 1 i)), q.2 (Fin.last _))) q :=
    ((hc q.1 hq.1).comp analyticAt_fst).prod
      (((analyticAt_fastPart q.2).comp analyticAt_snd).prod
        ((analyticAt_coord q.2 _).comp analyticAt_snd))
  exact hT.comp_of_eq hmap rfl

theorem layerBox2_time_curve (N : LayerFormalNormalization R) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ layerBox2 N) :
    ∀ s ∈ Metric.ball x.1 (2 * N.timeRadius), ((s, x.2.1, x.2.2) : OneRatePoint _) ∈ layerBox4 N := by
  obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
  intro s hs
  rw [Metric.mem_ball, dist_eq_norm] at hs
  refine ⟨⟨t, ht, ?_⟩, by linarith [N.state_positive], by linarith [N.parameter_positive]⟩
  calc ‖s - (t : ℂ)‖ ≤ ‖s - x.1‖ + ‖x.1 - (t : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 4 * N.timeRadius := by linarith

theorem layerBox2_state_curve (N : LayerFormalNormalization R) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ layerBox2 N) :
    ∀ y ∈ Metric.ball x.2.1 (2 * N.stateRadius), ((x.1, y, x.2.2) : OneRatePoint _) ∈ layerBox4 N := by
  obtain ⟨⟨t, ht, h1⟩, h2, h3⟩ := hx
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  refine ⟨⟨t, ht, by linarith [N.time_positive]⟩, ?_, by linarith [N.parameter_positive]⟩
  calc ‖y - (S.base.stateCenter : ℂ)‖ ≤ ‖y - x.2.1‖ + ‖x.2.1 - (S.base.stateCenter : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 4 * N.stateRadius := by linarith

/-- The weighted slow derivative of the reduced transform: its Taylor
coefficients are the slow derivatives of the canonical transform, shifted by
one slow degree. -/
theorem slowDerivTerm_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox2 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S + 1) => Z (Fin.last _) *
        deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) (fun i => Z (Fin.castAdd 1 i))
          (Z (Fin.last _))) x.1) (Metric.ball 0 N.fastRadius) ∧
      ∀ (ν : LayerFastIndex S) (j : ℕ),
        multiTaylorCoefficient (fun Z : ComplexSpace (layerFastDimension S + 1) => Z (Fin.last _) *
          deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) (fun i => Z (Fin.castAdd 1 i))
            (Z (Fin.last _))) x.1) (layerFormalIndex S j ν) =
        if j = 0 then 0 else if j - 1 < J ∧ chargeRetained S K ν then
          deriv (fun s => N.transform (j - 1) ν (s, x.2.1, x.2.2)) x.1 else 0 := by
  have hr : 0 < 2 * N.timeRadius := by linarith [N.time_positive]
  have hmem := layerBox2_time_curve N hx
  have hc : AnalyticOnNhd ℂ (fun s : ℂ => ((s, x.2.1, x.2.2) : OneRatePoint S.ordinaryDimension))
      (Metric.ball x.1 (2 * N.timeRadius)) := fun s _ =>
    analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  have hT := chargeTransform_curve_analytic N K J hc hmem
  have hG : AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace (layerFastDimension S + 1) =>
      q.2 (Fin.last _) * layerSelectedSeries S N.transform (chargeRetained S K) J
        (q.1, x.2.1, x.2.2) q.2) (Metric.ball x.1 (2 * N.timeRadius) ×ˢ Metric.ball 0 N.fastRadius) :=
    fun q hq => ((analyticAt_coord q.2 _).comp analyticAt_snd).mul (hT q hq)
  obtain ⟨han, hco⟩ := multiTaylorCoefficient_deriv_param hr N.fast_positive hG
  simp only [chargeTransform_apply_selected]
  have hfun : (fun Z : ComplexSpace (layerFastDimension S + 1) => Z (Fin.last _) *
        deriv (fun s => layerSelectedSeries S N.transform (chargeRetained S K) J (s, x.2.1, x.2.2) Z)
          x.1) = fun Z => deriv (fun s => Z (Fin.last _) *
        layerSelectedSeries S N.transform (chargeRetained S K) J (s, x.2.1, x.2.2) Z) x.1 := by
    funext Z
    exact (congrFun (deriv_const_mul_field' (Z (Fin.last _))) x.1).symm
  rw [hfun]
  refine ⟨han, fun ν j => (hco _).trans ?_⟩
  have hev : (fun s => multiTaylorCoefficient (fun Z : ComplexSpace (layerFastDimension S + 1) =>
      Z (Fin.last _) * layerSelectedSeries S N.transform (chargeRetained S K) J
        (s, x.2.1, x.2.2) Z) (layerFormalIndex S j ν)) =ᶠ[𝓝 x.1]
      fun s => if j = 0 then 0 else if j - 1 < J ∧ chargeRetained S K ν then
        N.transform (j - 1) ν (s, x.2.1, x.2.2) else 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hs
    exact layerSelectedSeries_mul_last_coefficients N K J (Or.inl rfl) (chargeRetained S K)
      (fun _ h => h) (hmem s hs) ν j
  exact (hev.deriv_eq).trans (by split_ifs <;> simp)

/-- The state derivative of the reduced transform: its Taylor coefficients are
the state derivatives of the canonical transform. -/
theorem stateDerivTerm_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox2 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) (fun i => Z (Fin.castAdd 1 i))
          (Z (Fin.last _))) x.2.1) (Metric.ball 0 N.fastRadius) ∧
      ∀ (ν : LayerFastIndex S) (j : ℕ),
        multiTaylorCoefficient (fun Z : ComplexSpace (layerFastDimension S + 1) =>
          deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) (fun i => Z (Fin.castAdd 1 i))
            (Z (Fin.last _))) x.2.1) (layerFormalIndex S j ν) =
        if j < J ∧ chargeRetained S K ν then
          deriv (fun y => N.transform j ν (x.1, y, x.2.2)) x.2.1 else 0 := by
  have hr : 0 < 2 * N.stateRadius := by linarith [N.state_positive]
  have hmem := layerBox2_state_curve N hx
  have hc : AnalyticOnNhd ℂ (fun y : ℂ => ((x.1, y, x.2.2) : OneRatePoint S.ordinaryDimension))
      (Metric.ball x.2.1 (2 * N.stateRadius)) := fun y _ =>
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  have hT := chargeTransform_curve_analytic N K J hc hmem
  have key := layerSelectedSeries_param_deriv N K J (a := N.transform) (Or.inl rfl)
    (chargeRetained S K) (fun _ h => h) (c := fun y => ((x.1, y, x.2.2) : OneRatePoint _))
    (s₀ := x.2.1) (r := 2 * N.stateRadius) hr hmem hT
  simp only [chargeTransform_apply_selected]
  exact key

theorem sum_layerFormalIndex (S : LayerSpec) (j : ℕ) (μ : LayerFastIndex S) :
    ∑ i, layerFormalIndex S j μ i = j + additiveFastDegree μ := by
  unfold layerFormalIndex additiveFastDegree
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right, add_comm]

theorem layerBox2_formalRoom (N : LayerFormalNormalization R) : layerBox2 N ⊆ layerFormalRoom R := by
  rintro x ⟨⟨s, hs, h1⟩, h2, h3⟩
  exact ⟨⟨s, hs, by linarith [N.time_inside, N.time_positive]⟩,
    by linarith [N.state_inside, N.state_positive],
    by linarith [N.parameter_inside, N.parameter_positive]⟩

theorem layerBox2_rect (N : LayerFormalNormalization R) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ layerBox2 N) {w : ℂ} (hw : ‖w‖ < N.stateRadius) :
    ((x.1, x.2.1 + w, x.2.2) : OneRatePoint _) ∈ oneRateBox S.base.stateCenter
      S.base.parameterCenter R.timeRadius R.stateRadius R.parameterRadius := by
  obtain ⟨⟨s, hs, h1⟩, h2, h3⟩ := hx
  refine ⟨⟨s, hs, by linarith [N.time_inside, N.time_positive]⟩, ?_,
    by linarith [N.parameter_inside, N.parameter_positive]⟩
  calc ‖x.2.1 + w - (S.base.stateCenter : ℂ)‖ ≤ ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖w‖ := by
        rw [add_sub_right_comm]; exact norm_add_le _ _
    _ < R.stateRadius := by linarith [N.state_inside, N.state_positive]

/-- The rectified field at the transformed state: its Taylor coefficients are
the formal compositions of the canonical transform. -/
theorem fieldTerm_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox2 N) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        R.field ((x.1, x.2.1 + chargeTransform N K J x (fun i => Z (Fin.castAdd 1 i))
          (Z (Fin.last _)), x.2.2), fun i => Z (Fin.castAdd 1 i))) (Metric.ball 0 ρ) ∧
      ∀ (μ : LayerFastIndex S) (j : ℕ), chargeRetained S K μ → j < J →
        multiTaylorCoefficient (fun Z : ComplexSpace (layerFastDimension S + 1) =>
          R.field ((x.1, x.2.1 + chargeTransform N K J x (fun i => Z (Fin.castAdd 1 i))
            (Z (Fin.last _)), x.2.2), fun i => Z (Fin.castAdd 1 i))) (layerFormalIndex S j μ) =
        layerComposition R N.transform j μ x := by
  have hx4 := layerBox2_subset N hx
  obtain ⟨hφan, hφco⟩ := layerSelectedSeries_coefficients N K J (a := N.transform) (Or.inl rfl)
    (chargeRetained S K) (fun _ h => h) hx4
  simp only [chargeTransform_apply_selected]
  set φ := layerSelectedSeries S N.transform (chargeRetained S K) J x with hφdef
  have hφ0 : φ 0 = 0 := layerSelectedSeries_transform_zero N K J _ (fun _ h => h) hx4
  have hcont : ContinuousAt φ 0 := (hφan 0 (Metric.mem_ball_self N.fast_positive)).continuousAt
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.mp hcont N.stateRadius N.state_positive
  set F : ComplexSpace (layerFastDimension S + 1) → ℂ := fun Y =>
    R.field ((x.1, x.2.1 + Y (Fin.last _), x.2.2), fun i => Y (Fin.castAdd 1 i)) with hFdef
  have hFan : AnalyticOnNhd ℂ F (Metric.ball 0 (min R.fastRadius N.stateRadius)) := by
    intro Y hY
    have hY' := mem_ball_zero_iff.mp hY
    have h1 : ‖Y (Fin.last _)‖ < N.stateRadius :=
      lt_of_le_of_lt (norm_le_pi_norm Y _) (lt_of_lt_of_le hY' (min_le_right _ _))
    have h2 : ‖(fun i => Y (Fin.castAdd 1 i))‖ < R.fastRadius :=
      lt_of_le_of_lt (norm_fastPart_le Y) (lt_of_lt_of_le hY' (min_le_left _ _))
    have hfield := R.field_analytic ((x.1, x.2.1 + Y (Fin.last _), x.2.2),
      fun i => Y (Fin.castAdd 1 i)) ⟨layerBox2_rect N hx h1, h2⟩
    have hmap : AnalyticAt ℂ (fun Y : ComplexSpace (layerFastDimension S + 1) =>
        (((x.1, x.2.1 + Y (Fin.last _), x.2.2) : OneRatePoint _), fun i => Y (Fin.castAdd 1 i))) Y :=
      (analyticAt_const.prod ((analyticAt_const.add (analyticAt_coord Y _)).prod
        analyticAt_const)).prod (analyticAt_fastPart Y)
    exact hfield.comp_of_eq hmap rfl
  have hρ : 0 < min δ (min R.fastRadius N.fastRadius) :=
    lt_min hδ (lt_min R.fast_positive N.fast_positive)
  refine ⟨min δ (min R.fastRadius N.fastRadius), hρ, ?_, ?_⟩
  · intro Z hZ
    have hZ' := mem_ball_zero_iff.mp hZ
    have hZδ : dist Z 0 < δ := by rw [dist_zero_right]; exact lt_of_lt_of_le hZ' (min_le_left _ _)
    have h1 : ‖φ Z‖ < N.stateRadius := by
      have := hδφ hZδ; rwa [hφ0, dist_zero_right] at this
    have h2 : ‖(fun i => Z (Fin.castAdd 1 i))‖ < R.fastRadius :=
      lt_of_le_of_lt (norm_fastPart_le Z)
        (lt_of_lt_of_le hZ' ((min_le_right _ _).trans (min_le_left _ _)))
    have hφZ : AnalyticAt ℂ φ Z := hφan Z (mem_ball_zero_iff.mpr
      (lt_of_lt_of_le hZ' ((min_le_right _ _).trans (min_le_right _ _))))
    have hfield := R.field_analytic ((x.1, x.2.1 + φ Z, x.2.2),
      fun i => Z (Fin.castAdd 1 i)) ⟨layerBox2_rect N hx h1, h2⟩
    have hmap : AnalyticAt ℂ (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        (((x.1, x.2.1 + φ Z, x.2.2) : OneRatePoint _), fun i => Z (Fin.castAdd 1 i))) Z :=
      (analyticAt_const.prod ((analyticAt_const.add hφZ).prod analyticAt_const)).prod
        (analyticAt_fastPart Z)
    exact hfield.comp_of_eq hmap rfl
  · intro μ j hμ hj
    have hρ' : 0 < min (min R.fastRadius N.stateRadius) N.fastRadius :=
      lt_min (lt_min R.fast_positive N.state_positive) N.fast_positive
    have hcomp := multiTaylorCoefficient_comp_last hρ'
      (hFan.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (hφan.mono (Metric.ball_subset_ball (min_le_right _ _))) hφ0 (j + additiveFastDegree μ)
      (layerFormalIndex S j μ) (le_of_eq (sum_layerFormalIndex S j μ))
    have hcs : ∀ i : Fin (layerFastDimension S), Fin.castAdd 1 i = Fin.castSucc i := fun _ => rfl
    have hfeq : (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        F (Fin.snoc (α := fun _ => ℂ) (fun i => Z (Fin.castSucc i)) (φ Z))) = fun Z =>
        R.field ((x.1, x.2.1 + φ Z, x.2.2), fun i => Z (Fin.castAdd 1 i)) := by
      funext Z
      simp only [hFdef, hcs, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hfeq, hcomp, ← layerFieldTaylor_eq R x, layerComposition_eq_lastSubst]
    have hm : ∀ i, (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) i =
        layerFormalIndex S j μ i := fun i => rfl
    refine eval₂_lastSubst_coeff_congr _ _ _ _ ?_ ?_
    · intro ν hν
      by_contra hcon
      push_neg at hcon
      rw [MvPolynomial.mem_support_iff, finiteFastPolynomial_coeff] at hν
      split_ifs at hν with hdeg
      · exact hν (layerFieldTaylor_zero_fast R (layerBox2_formalRoom N hx) _ fun i => hcon i)
      · exact hν rfl
    · intro a hle _
      unfold layerFormalPolynomial
      rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · have hlast : a (Fin.last _) ≤ j := by
          have := (Finsupp.le_def.mp hle) (Fin.last _)
          rwa [hm, layerFormalIndex_last] at this
        have hfast : (fun i => a (Fin.castAdd 1 i)) ≤ μ := fun i => by
          have := (Finsupp.le_def.mp hle) (Fin.castAdd 1 i)
          rwa [hm, layerFormalIndex_castAdd] at this
        have hself := layerFormalIndex_eq_self S (fun i => a i)
        rw [← hself, hφco, if_pos ⟨lt_of_le_of_lt hlast hj, chargeRetained_of_le S K hfast hμ⟩,
          layerFormalIndex_last]
        simp only [layerFormalIndex_castAdd]
      · rfl

/-- The factors by which the layer flow multiplies the fast arguments. -/
def layerFlowFactor (S : LayerSpec) (τ : ℂ) : Fin (layerFastDimension S) → ℂ :=
  Fin.append (fun i => Complex.exp (-(S.left.weight i : ℂ) * τ))
    (fun i => Complex.exp ((S.right.weight i : ℂ) * τ))

theorem layerFlowFast_eq_factor (S : LayerSpec) (τ : ℂ) (E : ComplexSpace (layerFastDimension S)) :
    layerFlowFast S τ E = fun k => layerFlowFactor S τ k * E k := by
  funext k
  unfold layerFlowFast layerFlowFactor
  revert k
  show ∀ k : Fin (S.left.count + S.right.count), _
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]; ring
  · simp only [Fin.append_right]; ring

theorem prod_layerFlowFactor_pow (S : LayerSpec) (τ : ℂ) (ν : LayerFastIndex S) :
    ∏ k, layerFlowFactor S τ k ^ ν k = Complex.exp ((layerImbalance S ν : ℂ) * τ) := by
  unfold layerFlowFactor
  show ∏ k : Fin (S.left.count + S.right.count), _ = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← Complex.exp_nat_mul, ← Complex.exp_sum,
    ← Complex.exp_add]
  congr 1
  unfold layerImbalance layerLeftCharge layerRightCharge
  push_cast
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_layerFlowFactor_le (S : LayerSpec) {τ : ℂ}
    (hτ : ‖τ‖ < Real.log 2 / (1 + ∑ i, (S.left.weight i : ℝ) + ∑ i, (S.right.weight i : ℝ)))
    (k : Fin (layerFastDimension S)) : ‖layerFlowFactor S τ k‖ ≤ 2 := by
  set W : ℝ := 1 + ∑ i, (S.left.weight i : ℝ) + ∑ i, (S.right.weight i : ℝ) with hW
  have hWpos : 0 < W := by
    have h1 : 0 ≤ ∑ i, (S.left.weight i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ ∑ i, (S.right.weight i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hτW : W * ‖τ‖ ≤ Real.log 2 := by
    rw [lt_div_iff₀ hWpos] at hτ; linarith
  have key : ∀ w : ℕ, (w : ℝ) ≤ W → ∀ σ : ℂ, ‖σ‖ = w * ‖τ‖ → ‖Complex.exp σ‖ ≤ 2 := by
    intro w hw σ hσ
    rw [Complex.norm_exp]
    calc Real.exp σ.re ≤ Real.exp ‖σ‖ := Real.exp_le_exp.mpr (Complex.re_le_norm σ)
      _ ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.mpr
          rw [hσ]
          exact le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg τ)) hτW
      _ = 2 := Real.exp_log (by norm_num)
  have hl : ∀ i, (S.left.weight i : ℝ) ≤ W := fun i => by
    have h1 : (S.left.weight i : ℝ) ≤ ∑ j, (S.left.weight j : ℝ) :=
      Finset.single_le_sum (f := fun j => (S.left.weight j : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, (S.right.weight i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hr : ∀ i, (S.right.weight i : ℝ) ≤ W := fun i => by
    have h1 : (S.right.weight i : ℝ) ≤ ∑ j, (S.right.weight j : ℝ) :=
      Finset.single_le_sum (f := fun j => (S.right.weight j : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, (S.left.weight i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  unfold layerFlowFactor
  revert k
  show ∀ k : Fin (S.left.count + S.right.count), _
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left]
    exact key _ (hl i) _ (by rw [norm_mul, norm_neg, Complex.norm_natCast])
  · rw [Fin.append_right]
    exact key _ (hr i) _ (by rw [norm_mul, Complex.norm_natCast])

theorem analyticAt_layerFlowFactor (S : LayerSpec) (τ : ℂ) (k : Fin (layerFastDimension S)) :
    AnalyticAt ℂ (fun τ => layerFlowFactor S τ k) τ := by
  unfold layerFlowFactor
  revert k
  show ∀ k : Fin (S.left.count + S.right.count), _
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    exact analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  · simp only [Fin.append_right]
    exact analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)

/-- The derivative of the reduced transform along the layer flow: its Taylor
coefficients are the imbalances times the canonical transform coefficients. -/
theorem flowTerm_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox2 N) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ (fun i => Z (Fin.castAdd 1 i)))
          (Z (Fin.last _))) 0) (Metric.ball 0 (N.fastRadius / 2)) ∧
      ∀ (ν : LayerFastIndex S) (j : ℕ),
        multiTaylorCoefficient (fun Z : ComplexSpace (layerFastDimension S + 1) =>
          deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ (fun i => Z (Fin.castAdd 1 i)))
            (Z (Fin.last _))) 0) (layerFormalIndex S j ν) =
        (layerImbalance S ν : ℂ) * if j < J ∧ chargeRetained S K ν then N.transform j ν x else 0 := by
  have hx4 := layerBox2_subset N hx
  obtain ⟨hφan, hφco⟩ := layerSelectedSeries_coefficients N K J (a := N.transform) (Or.inl rfl)
    (chargeRetained S K) (fun _ h => h) hx4
  set φ := layerSelectedSeries S N.transform (chargeRetained S K) J x with hφdef
  set W : ℝ := 1 + ∑ i, (S.left.weight i : ℝ) + ∑ i, (S.right.weight i : ℝ) with hW
  have hWpos : 0 < W := by
    have h1 : 0 ≤ ∑ i, (S.left.weight i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ ∑ i, (S.right.weight i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hr : 0 < Real.log 2 / W := div_pos (Real.log_pos (by norm_num)) hWpos
  have hρ : 0 < N.fastRadius / 2 := by linarith [N.fast_positive]
  set c : ℂ → Fin (layerFastDimension S + 1) → ℂ := fun τ =>
    Fin.append (layerFlowFactor S τ) (fun _ : Fin 1 => 1) with hcdef
  have hc_last : ∀ τ, c τ (Fin.last _) = 1 := by
    intro τ
    have : Fin.last (layerFastDimension S) = Fin.natAdd (layerFastDimension S) (0 : Fin 1) := by
      ext; simp
    simp only [hcdef, this, Fin.append_right]
  have hc_fast : ∀ τ i, c τ (Fin.castAdd 1 i) = layerFlowFactor S τ i := by
    intro τ i; simp only [hcdef, Fin.append_left]
  have hc_le : ∀ τ, ‖τ‖ < Real.log 2 / W → ∀ i, ‖c τ i‖ ≤ 2 := by
    intro τ hτ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [hc_fast]; exact norm_layerFlowFactor_le S hτ i
    · have : i = 0 := Subsingleton.elim _ _
      subst this
      have hl : Fin.natAdd (layerFastDimension S) (0 : Fin 1) = Fin.last _ := by ext; simp
      rw [hl, hc_last]; norm_num
  have hmapball : ∀ τ, ‖τ‖ < Real.log 2 / W → ∀ Z : ComplexSpace (layerFastDimension S + 1),
      ‖Z‖ < N.fastRadius / 2 → ‖(fun i => c τ i * Z i)‖ < N.fastRadius := by
    intro τ hτ Z hZ
    have hb : ‖(fun i => c τ i * Z i)‖ ≤ 2 * ‖Z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [norm_mul]
      exact mul_le_mul (hc_le τ hτ i) (norm_le_pi_norm Z i) (norm_nonneg _) (by norm_num)
    linarith
  have hfun : ∀ τ (Z : ComplexSpace (layerFastDimension S + 1)),
      chargeTransform N K J x (layerFlowFast S τ (fun i => Z (Fin.castAdd 1 i))) (Z (Fin.last _)) =
        φ (fun i => c τ i * Z i) := by
    intro τ Z
    rw [hφdef, ← chargeTransform_apply_selected, layerFlowFast_eq_factor, hc_last, one_mul]
    simp only [hc_fast]
  have hjoint : AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace (layerFastDimension S + 1) =>
      φ (fun i => c q.1 i * q.2 i)) (Metric.ball 0 (Real.log 2 / W) ×ˢ
        Metric.ball 0 (N.fastRadius / 2)) := by
    intro q hq
    have hq1 : ‖q.1‖ < Real.log 2 / W := mem_ball_zero_iff.mp hq.1
    have hq2 : ‖q.2‖ < N.fastRadius / 2 := mem_ball_zero_iff.mp hq.2
    have hφq := hφan _ (mem_ball_zero_iff.mpr (hmapball q.1 hq1 q.2 hq2))
    have hci : ∀ i, AnalyticAt ℂ (fun τ => c τ i) q.1 := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [hc_fast]; exact analyticAt_layerFlowFactor S q.1 i
      · simp only [hcdef, Fin.append_right]; exact analyticAt_const
    have hmap : AnalyticAt ℂ (fun q : ℂ × ComplexSpace (layerFastDimension S + 1) =>
        fun i => c q.1 i * q.2 i) q :=
      analyticAt_pi_iff.mpr fun i =>
        ((hci i).comp analyticAt_fst).mul ((analyticAt_coord q.2 i).comp analyticAt_snd)
    exact hφq.comp_of_eq hmap rfl
  obtain ⟨han, hco⟩ := multiTaylorCoefficient_deriv_param hr hρ hjoint
  have hfun' : (fun Z : ComplexSpace (layerFastDimension S + 1) =>
      deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ (fun i => Z (Fin.castAdd 1 i)))
        (Z (Fin.last _))) 0) = fun Z => deriv (fun τ => φ (fun i => c τ i * Z i)) 0 := by
    funext Z
    congr 1
    funext τ
    exact hfun τ Z
  rw [hfun']
  refine ⟨han, fun ν j => (hco _).trans ?_⟩
  set K0 : ℂ := if j < J ∧ chargeRetained S K ν then N.transform j ν x else 0 with hK0
  have hev : (fun τ => multiTaylorCoefficient (fun Z : ComplexSpace (layerFastDimension S + 1) =>
      φ (fun i => c τ i * Z i)) (layerFormalIndex S j ν)) =ᶠ[𝓝 0]
      fun τ => Complex.exp ((layerImbalance S ν : ℂ) * τ) * K0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with τ hτ
    have hτ' : ‖τ‖ < Real.log 2 / W := mem_ball_zero_iff.mp hτ
    rw [multiTaylorCoefficient_comp_scale hρ hφan (c τ) (hmapball τ hτ') (layerFormalIndex S j ν),
      hφco]
    congr 1
    unfold layerFormalIndex
    rw [Fin.prod_univ_add]
    simp only [hcdef, Fin.append_left, Fin.append_right, one_pow, Finset.prod_const_one, mul_one]
    exact prod_layerFlowFactor_pow S τ ν
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun τ => Complex.exp ((layerImbalance S ν : ℂ) * τ) * K0)
      (Complex.exp ((layerImbalance S ν : ℂ) * 0) * ((layerImbalance S ν : ℂ) * 1) * K0) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul (layerImbalance S ν : ℂ)).cexp).mul_const K0
  rw [hd.deriv]
  simp

end Hilbert16.OneRateLayers
