import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerDriftProduct
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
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
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.CoefficientProduct
import Hilbert16.OneRateLayers.Pending.DriftProductBalanced
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.MixedScaleBound
import Hilbert16.OneRateLayers.Pending.TaylorTruncation
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.OneRateLayers.ReducedSystemDefs
import Hilbert16.OneRateLayers.ResidualSeries
import Hilbert16.OneRateLayers.ResidualTerms
/-!
# Formal cancellation in the normalization residual

At a point of the doubled box the Taylor coefficients of the normalization
residual at every retained fast index and slow degree below the truncation
order are the left sides of the balanced and imbalance equations of the
normalization, so they vanish. The truncated residual differs from it by the
Taylor remainder in the mixed increment, which is of the next charge on the
weighted polydiscs of either side, so its retained coefficients vanish too.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

variable {S : LayerSpec} {R : LayerRectification S}

theorem coeff_mul_congr_of_le {σ : Type*} [DecidableEq σ] {P Q P' Q' : MvPolynomial σ ℂ}
    {m : σ →₀ ℕ}
    (hP : ∀ a ≤ m, P.coeff a = P'.coeff a) (hQ : ∀ a ≤ m, Q.coeff a = Q'.coeff a) :
    (P * Q).coeff m = (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hP p.1 (h ▸ le_self_add), hQ p.2 (h ▸ le_add_self)]

theorem le_layerFormalIndex {S : LayerSpec} {j : ℕ} {μ : LayerFastIndex S}
    {a : Fin (layerFastDimension S + 1) →₀ ℕ}
    (hle : a ≤ Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) :
    a (Fin.last _) ≤ j ∧ (fun i => a (Fin.castAdd 1 i)) ≤ μ := by
  have hm : ∀ i, (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) i =
      layerFormalIndex S j μ i := fun i => rfl
  refine ⟨?_, fun i => ?_⟩
  · have := (Finsupp.le_def.mp hle) (Fin.last _)
    rwa [hm, layerFormalIndex_last] at this
  · have := (Finsupp.le_def.mp hle) (Fin.castAdd 1 i)
    rwa [hm, layerFormalIndex_castAdd] at this

/-- The normalization residual as a function of the joint fast-and-slow
variables. -/
abbrev normalResidualZ (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (Z : ComplexSpace (layerFastDimension S + 1)) : ℂ :=
  layerNormalResidual N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))

/-- The truncated residual as a function of the joint fast-and-slow variables. -/
abbrev truncatedResidualZ (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (Z : ComplexSpace (layerFastDimension S + 1)) : ℂ :=
  layerTruncatedResidual N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))

/-- The normalization residual is analytic near the origin, and its Taylor
coefficients at retained fast indices and slow degrees below the truncation
order are the combinations of the normalization equations, hence zero.
Source: `07-regular.tex:184–236`. -/
theorem normalResidual_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox2 N) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ (normalResidualZ N K J x) (Metric.ball 0 ρ) ∧
      ∀ (μ : LayerFastIndex S) (j : ℕ), chargeRetained S K μ → j < J →
        multiTaylorCoefficient (normalResidualZ N K J x) (layerFormalIndex S j μ) = 0 := by
  have hx4 := layerBox2_subset N hx
  obtain ⟨ρA, hρA, hAan, hAco⟩ := fieldTerm_coefficients N K J hx
  obtain ⟨hBan, hBco⟩ := layerSelectedSeries_coefficients N K J (a := N.drift) (Or.inr rfl)
    (fun μ => chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ) (fun _ h => h.1) hx4
  obtain ⟨hCan, hCco⟩ := slowDerivTerm_coefficients N K J hx
  obtain ⟨hGan, hGco⟩ := stateDerivTerm_coefficients N K J hx
  obtain ⟨hEan, hEco⟩ := flowTerm_coefficients N K J hx
  have hρ : 0 < min ρA (N.fastRadius / 2) := lt_min hρA (by linarith [N.fast_positive])
  set ρ := min ρA (N.fastRadius / 2) with hρdef
  have hsub1 : Metric.ball (0 : ComplexSpace (layerFastDimension S + 1)) ρ ⊆ Metric.ball 0 ρA :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub2 : Metric.ball (0 : ComplexSpace (layerFastDimension S + 1)) ρ ⊆
      Metric.ball 0 (N.fastRadius / 2) := Metric.ball_subset_ball (min_le_right _ _)
  have hsub3 : Metric.ball (0 : ComplexSpace (layerFastDimension S + 1)) ρ ⊆
      Metric.ball 0 N.fastRadius :=
    hsub2.trans (Metric.ball_subset_ball (by linarith [N.fast_positive]))
  set A : ComplexSpace (layerFastDimension S + 1) → ℂ := fun Z =>
    R.field ((x.1, x.2.1 + chargeTransform N K J x (fun i => Z (Fin.castAdd 1 i))
      (Z (Fin.last _)), x.2.2), fun i => Z (Fin.castAdd 1 i)) with hA
  set B := layerSelectedSeries S N.drift (fun μ => chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ)
    J x with hB
  set C : ComplexSpace (layerFastDimension S + 1) → ℂ := fun Z => Z (Fin.last _) *
    deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) (fun i => Z (Fin.castAdd 1 i))
      (Z (Fin.last _))) x.1 with hC
  set G : ComplexSpace (layerFastDimension S + 1) → ℂ := fun Z =>
    deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) (fun i => Z (Fin.castAdd 1 i))
      (Z (Fin.last _))) x.2.1 with hG
  set E : ComplexSpace (layerFastDimension S + 1) → ℂ := fun Z =>
    deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ (fun i => Z (Fin.castAdd 1 i)))
      (Z (Fin.last _))) 0 with hE
  have hA' := hAan.mono hsub1
  have hB' := hBan.mono hsub3
  have hC' := hCan.mono hsub3
  have hG' := hGan.mono hsub3
  have hE' := hEan.mono hsub2
  have hD' : AnalyticOnNhd ℂ (fun Z => G Z * B Z) (Metric.ball 0 ρ) := fun Z hZ =>
    (hG' Z hZ).mul (hB' Z hZ)
  have hfun : normalResidualZ N K J x = fun Z => A Z - B Z - C Z - G Z * B Z - E Z := rfl
  have hAB : AnalyticOnNhd ℂ (fun Z => A Z - B Z) (Metric.ball 0 ρ) := hA'.sub hB'
  have hABC : AnalyticOnNhd ℂ (fun Z => A Z - B Z - C Z) (Metric.ball 0 ρ) := hAB.sub hC'
  have hABCD : AnalyticOnNhd ℂ (fun Z => A Z - B Z - C Z - G Z * B Z) (Metric.ball 0 ρ) :=
    hABC.sub hD'
  refine ⟨ρ, hρ, hfun ▸ hABCD.sub hE', fun μ j hμ hj => ?_⟩
  rw [hfun, multiTaylorCoefficient_sub hρ hABCD hE', multiTaylorCoefficient_sub hρ hABC hD',
    multiTaylorCoefficient_sub hρ hAB hC', multiTaylorCoefficient_sub hρ hA' hB',
    hAco μ j hμ hj, hBco, hCco, hEco,
    multiTaylorCoefficient_mul hρ hG' hB' (j + additiveFastDegree μ) _
      (le_of_eq (sum_layerFormalIndex S j μ))]
  -- the drift product
  have hdp : (finiteFastPolynomial (j + additiveFastDegree μ) (multiTaylorCoefficient G) *
      finiteFastPolynomial (j + additiveFastDegree μ) (multiTaylorCoefficient B)).coeff
        (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) =
      layerDriftProduct S N.transform N.drift j μ x := by
    unfold layerDriftProduct layerFormalPolynomial
    refine coeff_mul_congr_of_le (fun a hle => ?_) (fun a hle => ?_)
    · obtain ⟨hlast, hfast⟩ := le_layerFormalIndex hle
      rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · rw [← layerFormalIndex_eq_self S (fun i => a i), hGco,
          if_pos ⟨lt_of_le_of_lt hlast hj, chargeRetained_of_le S K hfast hμ⟩,
          layerFormalIndex_last]
        simp only [layerFormalIndex_castAdd]
      · rfl
    · obtain ⟨hlast, hfast⟩ := le_layerFormalIndex hle
      rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · rw [← layerFormalIndex_eq_self S (fun i => a i), hBco, layerFormalIndex_last]
        simp only [layerFormalIndex_castAdd]
        by_cases hL : 1 ≤ layerLeftCharge S (fun i => a (Fin.castAdd 1 i))
        · rw [if_pos ⟨lt_of_le_of_lt hlast hj, chargeRetained_of_le S K hfast hμ, hL⟩]
        · rw [if_neg (fun h => hL h.2.2), N.equations.drift_support _ _ _ hx4
            (Or.inl (by omega))]
      · rfl
  rw [hdp]
  -- the remaining terms, from the normalization equations
  have hjJ : j - 1 < J := lt_of_le_of_lt (Nat.sub_le j 1) hj
  have hBc : (if j < J ∧ chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then N.drift j μ x
      else 0) = N.drift j μ x := by
    by_cases hL : 1 ≤ layerLeftCharge S μ
    · rw [if_pos ⟨hj, hμ, hL⟩]
    · rw [if_neg (fun h => hL h.2.2), N.equations.drift_support _ _ _ hx4 (Or.inl (by omega))]
  have hTc : (if j < J ∧ chargeRetained S K μ then N.transform j μ x else 0) = N.transform j μ x :=
    if_pos (⟨hj, hμ⟩ : j < J ∧ chargeRetained S K μ)
  have hCc : (if j = 0 then (0 : ℂ) else if j - 1 < J ∧ chargeRetained S K μ then
      deriv (fun s => N.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1 else 0) =
      (if j = 0 then 0 else deriv (fun s => N.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1) := by
    by_cases h0 : j = 0
    · simp [h0]
    · simp [h0, hjJ, hμ]
  rw [hBc, hTc, hCc]
  by_cases himb : layerImbalance S μ = 0
  · have hds : (if j = 0 then (0 : ℂ) else
        deriv (fun s => N.transform (j - 1) μ (s, x.2.1, x.2.2)) x.1) = 0 := by
      split_ifs
      · rfl
      · have hev : (fun s => N.transform (j - 1) μ (s, x.2.1, x.2.2)) =ᶠ[𝓝 x.1]
            fun _ => (0 : ℂ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self (by linarith [N.time_positive] : (0 : ℝ) < 2 * N.timeRadius))]
            with s hs
          exact N.equations.transform_balanced _ _ _ (layerBox2_time_curve N hx s hs) himb
        rw [hev.deriv_eq, deriv_const]
    have hdrift : N.drift j μ x = layerComposition R N.transform j μ x := by
      rw [N.equations.drift_equation _ _ _ hx4, if_pos himb]
    rw [hds, hdrift, layerDriftProduct_eq_zero_of_balanced N hx4 j himb, himb]
    simp
  · have hC0 : N.drift j μ x = 0 := N.equations.drift_support _ _ _ hx4 (Or.inr himb)
    have heq := N.equations.transform_equation j μ x hx4 himb
    rw [hC0, heq]
    ring

/-- Formal cancellation in the truncated residual: its Taylor coefficients in
the fast arguments and the inverse clock vanish at every retained fast index and
inverse-clock degree below the truncation order. The normalization residual has
this property by the normalization equations; the difference is the Taylor
remainder in the mixed increment, which on the weighted polydiscs of the side of
charge at most `K` is of order `ε ^ (K + 1)`.
Source: `07-regular.tex:184–236,305–321,334–350`. -/
theorem layerTruncatedResidual_coefficient_eq_zero (N : LayerFormalNormalization R) (K J : ℕ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox2 N)
    (hG : ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ (truncatedResidualZ N K J x) (Metric.ball 0 ρ))
    {μ : LayerFastIndex S} {j : ℕ} (hμ : chargeRetained S K μ) (hj : j < J) :
    multiTaylorCoefficient (truncatedResidualZ N K J x) (layerFormalIndex S j μ) = 0 := by
  have hx4 := layerBox2_subset N hx
  obtain ⟨ρ1, hρ1, hNan, hNco⟩ := normalResidual_coefficients N K J hx
  obtain ⟨ρ2, hρ2, hTan⟩ := hG
  obtain ⟨C0, hC0⟩ := layerNormalResidual_sub_truncated N K
  obtain ⟨hpan, -⟩ := layerSelectedSeries_coefficients N K J (a := N.transform) (Or.inl rfl)
    (chargePure S) (fun _ h => chargeRetained_of_pure S K h) hx4
  have hp0 := layerSelectedSeries_transform_zero N K J (chargePure S)
    (fun _ h => chargeRetained_of_pure S K h) hx4
  obtain ⟨hman, -⟩ := layerSelectedSeries_coefficients N K J (a := N.transform) (Or.inl rfl)
    (fun μ => chargeRetained S K μ ∧ ¬ chargePure S μ) (fun _ h => h.1) hx4
  have hm0 := layerSelectedSeries_transform_zero N K J
    (fun μ => chargeRetained S K μ ∧ ¬ chargePure S μ) (fun _ h => h.1) hx4
  obtain ⟨δp, hδp, hδp'⟩ := Metric.continuousAt_iff.mp
    (hpan 0 (Metric.mem_ball_self N.fast_positive)).continuousAt N.stateRadius N.state_positive
  obtain ⟨δm, hδm, hδm'⟩ := Metric.continuousAt_iff.mp
    (hman 0 (Metric.mem_ball_self N.fast_positive)).continuousAt N.stateRadius N.state_positive
  obtain ⟨side, hα⟩ : ∃ side : Bool,
      ∑ i, layerSideWeight S side i * layerFormalIndex S j μ i ≤ K := by
    rcases hμ with h | h
    · exact ⟨true, by rw [sum_layerSideWeight_true]; exact h⟩
    · exact ⟨false, by rw [sum_layerSideWeight_false]; exact h⟩
  obtain ⟨C1, hC1nn, hC1⟩ := chargeMixedTransform_side_bound N K J hx4 side
  set ρ0 : ℝ := min (min ρ1 ρ2) (min (min δp δm) (min (R.fastRadius / 2) (N.fastRadius / 2)))
    with hρ0def
  have hρ0 : 0 < ρ0 := lt_min (lt_min hρ1 hρ2) (lt_min (lt_min hδp hδm)
    (lt_min (by linarith [R.fast_positive]) (by linarith [N.fast_positive])))
  have hρ0N : ρ0 ≤ N.fastRadius / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  have hρ0R : ρ0 ≤ R.fastRadius / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have hρ0p : ρ0 ≤ δp := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ0m : ρ0 ≤ δm := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hN' : AnalyticOnNhd ℂ (normalResidualZ N K J x) (Metric.ball 0 ρ0) :=
    hNan.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have hT' : AnalyticOnNhd ℂ (truncatedResidualZ N K J x) (Metric.ball 0 ρ0) :=
    hTan.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
  have hD : AnalyticOnNhd ℂ (fun Z => normalResidualZ N K J x Z - truncatedResidualZ N K J x Z)
      (Metric.ball 0 ρ0) := hN'.sub hT'
  have hρ : 0 < ρ0 / 2 := by linarith
  have hzero := multiTaylorCoefficient_eq_zero_of_weighted hD (layerSideWeight S side) K
    (ρ := ρ0 / 2) (C := max C0 0 * C1 ^ (K + 1)) hρ (fun ε hε0 hε1 y hy => by
      have hpow : ∀ i, ε ^ layerSideWeight S side i ≤ 1 := fun i => pow_le_one₀ hε0.le hε1
      have hyi : ∀ i, ‖y i‖ ≤ ρ0 / 2 := fun i =>
        (hy i).trans (mul_le_of_le_one_left hρ.le (hpow i))
      have hyn : ‖y‖ ≤ ρ0 / 2 := (pi_norm_le_iff_of_nonneg hρ.le).mpr hyi
      have hyρ0 : ‖y‖ < ρ0 := by linarith
      refine ⟨mem_ball_zero_iff.mpr hyρ0, ?_⟩
      have hyf := norm_fastPart_le y
      have h1 : ‖(fun i => y (Fin.castAdd 1 i))‖ < R.fastRadius / 2 := by linarith
      have h2 : ‖(fun i => y (Fin.castAdd 1 i))‖ < N.fastRadius := by
        linarith [N.fast_positive]
      have hdist : ∀ δ, ρ0 ≤ δ → dist y 0 < δ := fun δ hδ => by
        rw [dist_zero_right]; linarith
      have h3 : ‖chargePureTransform N J x (fun i => y (Fin.castAdd 1 i)) (y (Fin.last _))‖ ≤
          N.stateRadius := by
        have := hδp' (hdist δp hρ0p)
        rw [hp0, dist_zero_right] at this
        exact this.le
      have h4 : ‖chargeMixedTransform N K J x (fun i => y (Fin.castAdd 1 i)) (y (Fin.last _))‖ ≤
          N.stateRadius := by
        have := hδm' (hdist δm hρ0m)
        rw [hm0, dist_zero_right] at this
        exact this.le
      have hb := hC0 J x _ _ hx h1 h2 h3 h4
      have hm := hC1 ε hε0 hε1 y fun i =>
        (hy i).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hmn : 0 ≤ ‖chargeMixedTransform N K J x (fun i => y (Fin.castAdd 1 i))
          (y (Fin.last _))‖ := norm_nonneg _
      calc ‖normalResidualZ N K J x y - truncatedResidualZ N K J x y‖
          ≤ C0 * ‖chargeMixedTransform N K J x (fun i => y (Fin.castAdd 1 i))
              (y (Fin.last _))‖ ^ (K + 1) := hb
        _ ≤ max C0 0 * ‖chargeMixedTransform N K J x (fun i => y (Fin.castAdd 1 i))
              (y (Fin.last _))‖ ^ (K + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C0 0 * (C1 * ε) ^ (K + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmn hm _) (le_max_right _ _)
        _ = max C0 0 * C1 ^ (K + 1) * ε ^ (K + 1) := by ring) hα
  rw [multiTaylorCoefficient_sub hρ0 hN' hT', hNco μ j hμ hj, zero_sub, neg_eq_zero] at hzero
  exact hzero

end Hilbert16.OneRateLayers
