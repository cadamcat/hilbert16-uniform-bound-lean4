import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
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
import Hilbert16.OneRateLayers.Pending.FormalSeriesCoefficient
import Hilbert16.OneRateLayers.Pending.ParamDerivCoefficient
import Hilbert16.OneRateLayers.Pending.RetainedSummable
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Taylor coefficients of the reduced series

At a point of the normalization box, every family of retained transform or
drift monomials, truncated at a slow order, is analytic on the fast disk in the
fast arguments and the inverse clock, and its Taylor coefficients are the
selected canonical coefficients below the slow order.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

variable {S : LayerSpec} {R : LayerRectification S}

/-- The normalization box on which the canonical coefficients are given. -/
abbrev layerBox4 (N : LayerFormalNormalization R) : Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius) (4 * N.stateRadius)
    (4 * N.parameterRadius)

/-- A selected family of canonical coefficients, truncated at slow order `J`, as
a function of the joint fast-and-slow variables. -/
def layerSelectedSeries (S : LayerSpec) (a : LayerFormalArray S) (P : LayerFastIndex S → Prop)
    [DecidablePred P] (J : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (Z : ComplexSpace (layerFastDimension S + 1)) : ℂ :=
  ∑ j ∈ Finset.range J, Z (Fin.last _) ^ j * ∑' μ : LayerFastIndex S,
    if P μ then a j μ x * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ else 0

theorem layerSelectedSeries_eq (S : LayerSpec) (a : LayerFormalArray S)
    (P : LayerFastIndex S → Prop) [DecidablePred P] (J : ℕ) (x : OneRatePoint S.ordinaryDimension) :
    layerSelectedSeries S a P J x = fun Z => ∑ j ∈ Finset.range J, Z (Fin.last _) ^ j *
      ∑' μ : LayerFastIndex S, (if P μ then a j μ x else 0) *
        fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ := by
  funext Z
  unfold layerSelectedSeries
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine tsum_congr fun μ => ?_
  split_ifs <;> simp

theorem layerSelected_summable (N : LayerFormalNormalization R) (K : ℕ)
    {a : LayerFormalArray S} (ha : a = N.transform ∨ a = N.drift)
    (P : LayerFastIndex S → Prop) [DecidablePred P] (hP : ∀ μ, P μ → chargeRetained S K μ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox4 N) (j : ℕ) :
    Summable (fun μ : LayerFastIndex S =>
      ‖(if P μ then a j μ x else 0)‖ * N.fastRadius ^ additiveFastDegree μ) := by
  have key : ∀ kind : Bool, a = (if kind then N.transform else N.drift) → Summable
      (fun μ : LayerFastIndex S => ‖(if P μ then a j μ x else 0)‖ *
        N.fastRadius ^ additiveFastDegree μ) := by
    intro kind hk
    refine Summable.of_nonneg_of_le
      (fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg N.fast_positive.le _)) (fun μ => ?_)
      (summable_retained_coefficients N K kind j hx)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg N.fast_positive.le _)
    by_cases hPμ : P μ
    · rw [if_pos hPμ, if_pos (hP μ hPμ), hk]
      cases kind <;> simp
    · rw [if_neg hPμ, norm_zero]; exact norm_nonneg _
  rcases ha with rfl | rfl
  · exact key true (by simp)
  · exact key false (by simp)

/-- Selected retained families of canonical coefficients: analyticity on the
fast disk and Taylor coefficients. -/
theorem layerSelectedSeries_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {a : LayerFormalArray S} (ha : a = N.transform ∨ a = N.drift)
    (P : LayerFastIndex S → Prop) [DecidablePred P] (hP : ∀ μ, P μ → chargeRetained S K μ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox4 N) :
    AnalyticOnNhd ℂ (layerSelectedSeries S a P J x) (Metric.ball 0 N.fastRadius) ∧
      ∀ (ν : LayerFastIndex S) (j : ℕ),
        multiTaylorCoefficient (layerSelectedSeries S a P J x) (layerFormalIndex S j ν) =
          if j < J ∧ P ν then a j ν x else 0 := by
  obtain ⟨han, hco⟩ := slowFastSeries_coefficients N.fast_positive
    (fun j μ => if P μ then a j μ x else 0) J (layerSelected_summable N K ha P hP hx)
  rw [layerSelectedSeries_eq]
  refine ⟨han, fun ν j => ?_⟩
  have h := hco ν j
  unfold layerFormalIndex
  rw [h]
  by_cases hj : j < J
  · by_cases hPν : P ν <;> simp [hj, hPν]
  · simp [hj]

/-- Multiplying a selected series by the inverse clock shifts the slow degree. -/
theorem layerSelectedSeries_mul_last_coefficients (N : LayerFormalNormalization R) (K J : ℕ)
    {a : LayerFormalArray S} (ha : a = N.transform ∨ a = N.drift)
    (P : LayerFastIndex S → Prop) [DecidablePred P] (hP : ∀ μ, P μ → chargeRetained S K μ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox4 N)
    (ν : LayerFastIndex S) (j : ℕ) :
    multiTaylorCoefficient (fun Z => Z (Fin.last _) * layerSelectedSeries S a P J x Z)
        (layerFormalIndex S j ν) =
      if j = 0 then 0 else if j - 1 < J ∧ P ν then a (j - 1) ν x else 0 := by
  set c : ℕ → LayerFastIndex S → ℂ := fun j μ => if P μ then a j μ x else 0 with hc
  set c' : ℕ → LayerFastIndex S → ℂ := fun j μ => if j = 0 then 0 else c (j - 1) μ with hc'
  have hsum' : ∀ j, Summable (fun μ : LayerFastIndex S => ‖c' j μ‖ *
      N.fastRadius ^ additiveFastDegree μ) := by
    intro j
    rcases j with _ | j
    · simp [hc']
    · simpa [hc', hc] using layerSelected_summable N K ha P hP hx j
  obtain ⟨-, hco⟩ := slowFastSeries_coefficients N.fast_positive c' (J + 1) hsum'
  have hfun : (fun Z : ComplexSpace (layerFastDimension S + 1) =>
      Z (Fin.last _) * layerSelectedSeries S a P J x Z) = fun Z =>
      ∑ j ∈ Finset.range (J + 1), Z (Fin.last _) ^ j *
        ∑' μ, c' j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ := by
    funext Z
    rw [layerSelectedSeries_eq, Finset.sum_range_succ', Finset.mul_sum]
    simp only [hc', hc, if_true, zero_mul, tsum_zero, mul_zero, add_zero, Nat.add_sub_cancel,
      Nat.succ_ne_zero, if_false, pow_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hfun]
  have h := hco ν j
  unfold layerFormalIndex
  rw [h]
  rcases j with _ | j
  · simp [hc']
  · by_cases hj : j < J
    · by_cases hPν : P ν <;> simp [hc', hc, hj, hPν]
    · simp [hc', hc, hj]

/-- Parameter derivatives of a selected series along an analytic curve of slow
points: analyticity and Taylor coefficients. -/
theorem layerSelectedSeries_param_deriv (N : LayerFormalNormalization R) (K J : ℕ)
    {a : LayerFormalArray S} (ha : a = N.transform ∨ a = N.drift)
    (P : LayerFastIndex S → Prop) [DecidablePred P] (hP : ∀ μ, P μ → chargeRetained S K μ)
    {c : ℂ → OneRatePoint S.ordinaryDimension} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hmem : ∀ s ∈ Metric.ball s₀ r, c s ∈ layerBox4 N)
    (hjoint : AnalyticOnNhd ℂ (fun q : ℂ × ComplexSpace (layerFastDimension S + 1) =>
      layerSelectedSeries S a P J (c q.1) q.2) (Metric.ball s₀ r ×ˢ Metric.ball 0 N.fastRadius)) :
    AnalyticOnNhd ℂ (fun Z => deriv (fun s => layerSelectedSeries S a P J (c s) Z) s₀)
        (Metric.ball 0 N.fastRadius) ∧
      ∀ (ν : LayerFastIndex S) (j : ℕ),
        multiTaylorCoefficient (fun Z => deriv (fun s => layerSelectedSeries S a P J (c s) Z) s₀)
          (layerFormalIndex S j ν) =
        if j < J ∧ P ν then deriv (fun s => a j ν (c s)) s₀ else 0 := by
  obtain ⟨han, hco⟩ := multiTaylorCoefficient_deriv_param hr N.fast_positive
    (F := fun q => layerSelectedSeries S a P J (c q.1) q.2) hjoint
  refine ⟨han, fun ν j => ?_⟩
  rw [hco]
  have hev : (fun s => multiTaylorCoefficient (fun Z => layerSelectedSeries S a P J (c s) Z)
      (layerFormalIndex S j ν)) =ᶠ[𝓝 s₀] fun s => if j < J ∧ P ν then a j ν (c s) else 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hs
    exact (layerSelectedSeries_coefficients N K J ha P hP (hmem s hs)).2 ν j
  rw [hev.deriv_eq]
  split_ifs <;> simp

theorem chargeTransform_apply_selected (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (Z : ComplexSpace (layerFastDimension S + 1)) :
    chargeTransform N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _)) =
      layerSelectedSeries S N.transform (chargeRetained S K) J x Z := rfl

theorem chargeFullDrift_apply_selected (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (Z : ComplexSpace (layerFastDimension S + 1)) :
    chargeFullDrift N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _)) =
      layerSelectedSeries S N.drift (fun μ => chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ) J x Z :=
  rfl

theorem chargePureTransform_apply_selected (N : LayerFormalNormalization R) (J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (Z : ComplexSpace (layerFastDimension S + 1)) :
    chargePureTransform N J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _)) =
      layerSelectedSeries S N.transform (chargePure S) J x Z := rfl

theorem chargeMixedTransform_apply_selected (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (Z : ComplexSpace (layerFastDimension S + 1)) :
    chargeMixedTransform N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _)) =
      layerSelectedSeries S N.transform (fun μ => chargeRetained S K μ ∧ ¬ chargePure S μ) J x Z :=
  rfl

theorem chargeTransform_eq_selected (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) :
    (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        chargeTransform N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))) =
      layerSelectedSeries S N.transform (chargeRetained S K) J x := rfl

theorem chargeFullDrift_eq_selected (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) :
    (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        chargeFullDrift N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))) =
      layerSelectedSeries S N.drift (fun μ => chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ) J x :=
  rfl

theorem chargePureTransform_eq_selected (N : LayerFormalNormalization R) (J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) :
    (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        chargePureTransform N J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))) =
      layerSelectedSeries S N.transform (chargePure S) J x := rfl

theorem chargeMixedTransform_eq_selected (N : LayerFormalNormalization R) (K J : ℕ)
    (x : OneRatePoint S.ordinaryDimension) :
    (fun Z : ComplexSpace (layerFastDimension S + 1) =>
        chargeMixedTransform N K J x (fun i => Z (Fin.castAdd 1 i)) (Z (Fin.last _))) =
      layerSelectedSeries S N.transform (fun μ => chargeRetained S K μ ∧ ¬ chargePure S μ) J x :=
  rfl

/-- Pure indices are retained. -/
theorem chargeRetained_of_pure (S : LayerSpec) (K : ℕ) {μ : LayerFastIndex S}
    (h : chargePure S μ) : chargeRetained S K μ := by
  rcases h with h | h
  · left; unfold layerLeftCharge; simp [h]
  · right; unfold layerRightCharge; simp [h]

theorem multiTaylorCoefficient_zero_index {m : ℕ} (f : ComplexSpace m → ℂ) :
    multiTaylorCoefficient f 0 = f 0 := by
  unfold multiTaylorCoefficient
  have hw : (List.finRange m).flatMap (fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] := by
    simp [List.flatMap_eq_nil_iff]
  rw [hw]
  simp [complexProfileJet]

theorem layerFormalIndex_zero (S : LayerSpec) : layerFormalIndex S 0 0 = 0 := by
  funext i
  unfold layerFormalIndex
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- At the origin every selected series of the transform vanishes: its constant
coefficient is the balanced coefficient of the zero index. -/
theorem layerSelectedSeries_transform_zero (N : LayerFormalNormalization R) (K J : ℕ)
    (P : LayerFastIndex S → Prop) [DecidablePred P] (hP : ∀ μ, P μ → chargeRetained S K μ)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerBox4 N) :
    layerSelectedSeries S N.transform P J x 0 = 0 := by
  obtain ⟨-, hco⟩ := layerSelectedSeries_coefficients N K J (Or.inl rfl) P hP hx
  have h := hco 0 0
  rw [layerFormalIndex_zero, multiTaylorCoefficient_zero_index] at h
  rw [h]
  have hbal : layerImbalance S 0 = 0 := by
    simp [layerImbalance, layerLeftCharge, layerRightCharge]
  rw [N.equations.transform_balanced 0 0 x hx hbal]
  simp

end Hilbert16.OneRateLayers
