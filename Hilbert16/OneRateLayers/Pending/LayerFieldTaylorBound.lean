import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.Pending.LayerMajorantWeights
/-!
# Geometric Cauchy bound for Taylor coefficients of the rectified layer field

Using the multivariable Cauchy estimate `norm_complexProfileJet_le` on a closed
ball of radius `layerJetRadius R = min (R.stateRadius / 4) (R.fastRadius / 2)`
around `0` for `x ∈ layerFormalRoom R`, together with the factorial-power bound
`pow_self_le_exp_pow_mul_prod_factorial`, we bound the Taylor coefficients
`layerFieldTaylor R x ν` geometrically in the total jet order `∑ i, ν i`.
Source: `07-regular.tex:251–263`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Finset Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditivePrimitives
open scoped BigOperators

variable {S : LayerSpec}

/-- Polydisc radius around `0` in fast/state increments used for the Cauchy jet
estimate on `layerFormalRoom R`. -/
def layerJetRadius (R : LayerRectification S) : ℝ :=
  min (R.stateRadius / 4) (R.fastRadius / 2)

theorem layerJetRadius_pos (R : LayerRectification S) : 0 < layerJetRadius R := by
  unfold layerJetRadius
  have hs := R.state_positive
  have hf := R.fast_positive
  positivity

theorem layerJetRadius_le_stateRadius_div_four (R : LayerRectification S) :
    layerJetRadius R ≤ R.stateRadius / 4 :=
  min_le_left _ _

theorem layerJetRadius_le_fastRadius_div_two (R : LayerRectification S) :
    layerJetRadius R ≤ R.fastRadius / 2 :=
  min_le_right _ _

/-- Base growth factor `Real.exp 1 * 2 ^ (layerFastDimension S + 1) * (layerJetRadius R)⁻¹`
for `layerFieldTaylor`. -/
def layerJetGrowth (R : LayerRectification S) : ℝ :=
  Real.exp 1 * (2 : ℝ) ^ (layerFastDimension S + 1) * (layerJetRadius R)⁻¹

theorem layerJetGrowth_pos (R : LayerRectification S) : 0 < layerJetGrowth R := by
  unfold layerJetGrowth
  have h := layerJetRadius_pos R
  positivity

/-- The affine embedding mapping increment coordinates `X : ComplexSpace (layerFastDimension S + 1)`
at base point `x` into `OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S)`. -/
def layerJetEmbed (x : OneRatePoint S.ordinaryDimension)
    (X : ComplexSpace (layerFastDimension S + 1)) :
    OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) :=
  ((x.1, x.2.1 + X (Fin.last (layerFastDimension S)), x.2.2),
    fun i => X (Fin.castAdd 1 i))

theorem analyticAt_layerJetEmbed (x : OneRatePoint S.ordinaryDimension)
    (X : ComplexSpace (layerFastDimension S + 1)) :
    AnalyticAt ℂ (layerJetEmbed x) X := by
  unfold layerJetEmbed
  have h1 : AnalyticAt ℂ (fun _ : ComplexSpace (layerFastDimension S + 1) => x.1) X :=
    analyticAt_const
  have h2 : AnalyticAt ℂ (fun X : ComplexSpace (layerFastDimension S + 1) =>
      x.2.1 + X (Fin.last (layerFastDimension S))) X :=
    analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℂ) (Fin.last (layerFastDimension S))).analyticAt X)
  have h3 : AnalyticAt ℂ (fun _ : ComplexSpace (layerFastDimension S + 1) => x.2.2) X :=
    analyticAt_const
  have hfast : AnalyticAt ℂ (fun X : ComplexSpace (layerFastDimension S + 1) =>
      fun i : Fin (layerFastDimension S) => X (Fin.castAdd 1 i)) X :=
    (ContinuousLinearMap.pi fun i : Fin (layerFastDimension S) =>
      ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd 1 i)).analyticAt X
  exact (h1.prod (h2.prod h3)).prod hfast

theorem layerJetEmbed_mem_domain (R : LayerRectification S)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerFormalRoom R)
    {X : ComplexSpace (layerFastDimension S + 1)}
    (hX : X ∈ Metric.closedBall (0 : ComplexSpace (layerFastDimension S + 1)) (layerJetRadius R)) :
    (layerJetEmbed x X).1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius ∧
    ‖(layerJetEmbed x X).2‖ < R.fastRadius := by
  rw [Metric.mem_closedBall, dist_zero_right] at hX
  rcases hx with ⟨⟨t, ht, hxt⟩, hxs, hxp⟩
  have ht_pos := R.time_positive
  have hs_pos := R.state_positive
  have hp_pos := R.parameter_positive
  have hf_pos := R.fast_positive
  dsimp [layerJetEmbed]
  refine ⟨⟨⟨t, ht, by linarith⟩, ?_, by linarith⟩, ?_⟩
  · have hlast : ‖X (Fin.last (layerFastDimension S))‖ ≤ R.stateRadius / 4 :=
      ((norm_le_pi_norm X (Fin.last (layerFastDimension S))).trans hX).trans
        (layerJetRadius_le_stateRadius_div_four R)
    have htri : ‖x.2.1 + X (Fin.last (layerFastDimension S)) - (S.base.stateCenter : ℂ)‖ ≤
        ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖X (Fin.last (layerFastDimension S))‖ := by
      have heq : x.2.1 + X (Fin.last (layerFastDimension S)) - (S.base.stateCenter : ℂ) =
          (x.2.1 - (S.base.stateCenter : ℂ)) + X (Fin.last (layerFastDimension S)) := by ring
      rw [heq]
      exact norm_add_le _ _
    linarith
  · have hle : ‖fun i : Fin (layerFastDimension S) => X (Fin.castAdd 1 i)‖ ≤ ‖X‖ :=
      pi_norm_le_iff_of_nonneg (norm_nonneg X) |>.mpr fun i =>
        norm_le_pi_norm X (Fin.castAdd 1 i)
    have hfast := (hle.trans hX).trans (layerJetRadius_le_fastRadius_div_two R)
    linarith

/-- Length of the canonical coordinate word associated to a multi-index `ν`. -/
theorem jetWord_length {s : ℕ} (ν : Fin s → ℕ) :
    ((List.finRange s).flatMap (fun i => List.replicate (ν i) i)).length = ∑ i, ν i := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have h1 : (∑ i, ν i) = Multiset.sum (Multiset.map ν Finset.univ.val) := rfl
  rw [h1, Finset.val_univ_fin, Multiset.map_coe, Multiset.sum_coe]

/-- Geometric Cauchy bound for `layerFieldTaylor R x ν` on `layerFormalRoom R`. -/
theorem norm_layerFieldTaylor_le (R : LayerRectification S)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerFormalRoom R)
    (ν : Fin (layerFastDimension S + 1) → ℕ) :
    ‖layerFieldTaylor R x ν‖ ≤
      R.bound * (layerJetGrowth R) ^ (∑ i : Fin (layerFastDimension S + 1), ν i) := by
  let m := layerFastDimension S + 1
  let word := (List.finRange m).flatMap (fun i => List.replicate (ν i) i)
  let f : ComplexSpace m → ℂ := fun X =>
    R.field ((x.1, x.2.1 + (Fin.append X (0 : ComplexSpace 0)) (Fin.last (layerFastDimension S)), x.2.2),
      fun i => (Fin.append X (0 : ComplexSpace 0)) (Fin.castAdd 1 i))
  have hf_eq : f = R.field ∘ layerJetEmbed x := by
    funext X
    dsimp [f, layerJetEmbed]
    have hlast : (Fin.append X (0 : ComplexSpace 0)) (Fin.last (layerFastDimension S)) =
        X (Fin.last (layerFastDimension S)) :=
      Fin.append_left X (0 : ComplexSpace 0) (Fin.last (layerFastDimension S))
    have hcast : (fun i : Fin (layerFastDimension S) =>
        (Fin.append X (0 : ComplexSpace 0)) (Fin.castAdd 1 i)) =
        fun i : Fin (layerFastDimension S) => X (Fin.castAdd 1 i) := by
      funext i
      exact Fin.append_left X (0 : ComplexSpace 0) (Fin.castAdd 1 i)
    rw [hlast, hcast]
  have hf_anal : AnalyticOnNhd ℂ f (Metric.closedBall 0 (layerJetRadius R)) := by
    intro X hX
    rw [hf_eq]
    exact (R.field_analytic (layerJetEmbed x X)
      (layerJetEmbed_mem_domain R hx hX)).comp (analyticAt_layerJetEmbed x X)
  have hf_bound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace m) (layerJetRadius R),
      ‖f X‖ ≤ R.bound := by
    intro X hX
    rw [hf_eq]
    have hmem := layerJetEmbed_mem_domain R hx hX
    exact R.bounded (layerJetEmbed x X).1 (layerJetEmbed x X).2 hmem.1 hmem.2
  have hjet := norm_complexProfileJet_le hf_anal (layerJetRadius_pos R)
    Subset.rfl hf_bound word
  rw [jetWord_length ν] at hjet
  let N := ∑ i : Fin m, ν i
  have hprod_pos : 0 < ∏ i : Fin m, ((ν i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (ν i))
  have hnorm_prod : ‖∏ i : Fin m, ((ν i).factorial : ℂ)‖ =
      ∏ i : Fin m, ((ν i).factorial : ℝ) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Complex.norm_natCast _
  have hpow := pow_self_le_exp_pow_mul_prod_factorial ν
  have hdiv : ((N : ℝ) / layerJetRadius R) ^ N / (∏ i : Fin m, ((ν i).factorial : ℝ)) ≤
      (layerJetGrowth R) ^ N := by
    rw [div_le_iff₀ hprod_pos, div_eq_mul_inv, mul_pow]
    calc (N : ℝ) ^ N * (layerJetRadius R)⁻¹ ^ N
        ≤ ((Real.exp 1 * (2 : ℝ) ^ m) ^ N * ∏ i : Fin m, ((ν i).factorial : ℝ)) *
            (layerJetRadius R)⁻¹ ^ N := by
          have hr_pos := layerJetRadius_pos R
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (Real.exp 1 * (2 : ℝ) ^ m * (layerJetRadius R)⁻¹) ^ N *
            ∏ i : Fin m, ((ν i).factorial : ℝ) := by
          rw [mul_pow]
          ring
  unfold layerFieldTaylor profileTaylorCoefficient
  rw [norm_div, hnorm_prod]
  calc ‖Elimination.complexProfileJet word f 0‖ / (∏ i : Fin m, ((ν i).factorial : ℝ))
      ≤ (R.bound * ((N : ℝ) / layerJetRadius R) ^ N) /
          (∏ i : Fin m, ((ν i).factorial : ℝ)) := by
        gcongr
    _ = R.bound * (((N : ℝ) / layerJetRadius R) ^ N /
          (∏ i : Fin m, ((ν i).factorial : ℝ))) :=
        mul_div_assoc _ _ _
    _ ≤ R.bound * (layerJetGrowth R) ^ N :=
        mul_le_mul_of_nonneg_left hdiv R.bound_positive.le

end Hilbert16.OneRateLayers
