import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Bounds of the residual tails at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

/-- A fast monomial is at most the power of the ambient norm by the total degree. -/
private lemma residual_fastMonomial_norm_le {k : ℕ} (v : ComplexSpace k) (μ : Fin k → ℕ) :
    ‖fastMonomial v μ‖ ≤ ‖v‖ ^ ∑ i, μ i := by
  simp only [fastMonomial, norm_prod, norm_pow]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i, ‖v‖ ^ μ i :=
      Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v _) _)
    _ = ‖v‖ ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ ‖v‖

/-- The fixed-right tail at the inner point is bounded on the domain of the inner families, uniformly in the anchor.
Proof sketch. The tail is `∑_m t_{m,n} e^m` (`T.right_tail_sum`); `‖t_{m,n}‖ ≤ majorant m n` (`T.majorizes`, the point in the
parameter domain: `residualInnerPoint_mem` with `q₀ = residualInnerModulus`, `R₀ = residualOuterModulus θ₀ R`, admissible by its window, and
`R₀ = 2 R` or `R₀ = 4 θ₀ ≤ 4 ‖q‖` since `re q > θ₀`);
`G := 1 + ∑_m (fastRadius/8)^{|m|} majorant m n` (`T.columns_summable`). Source: `06-additive.tex:365–415`. -/
theorem residualInnerEntry_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (kind : Bool) (n : Fin S.right.count → ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) → ‖residualInnerEntry T θ₀ kind n upper R q z (additiveBComplexBounded C w) u‖ ≤ G := by
  intro d r θ₀ α₀ room
  let col : (Fin S.left.count → ℕ) → ℝ :=
    fun m => (T.fastRadius / 8) ^ (∑ i, m i) * T.majorant m n
  have hcol0 : ∀ m, 0 ≤ col m := fun m =>
    mul_nonneg (pow_nonneg (div_nonneg T.fastRadius_positive.le (by norm_num)) _)
      (T.majorant_nonnegative m n)
  have hcols : Summable col := by
    refine Summable.of_nonneg_of_le hcol0 (fun m => ?_) (T.columns_summable n)
    refine mul_le_mul_of_nonneg_right ?_ (T.majorant_nonnegative m n)
    exact pow_le_pow_left₀ (div_nonneg T.fastRadius_positive.le (by norm_num))
      (div_le_self T.fastRadius_positive.le (by norm_num)) _
  let G : ℝ := 1 + ∑' m, col m
  refine ⟨G, ?_, ?_⟩
  · have : 0 ≤ ∑' m, col m := tsum_nonneg hcol0
    linarith
  · intro R q z w u hV hw hu
    have hVkeep := hV
    unfold InnerValid at hV
    obtain ⟨hqin, hq2R, -, -⟩ := hV
    obtain ⟨hqre, -⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
    have hθ1 : (1 : ℝ) ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
    have hqpos : 0 < ‖q‖ := by linarith [hqre, hθ1, Complex.re_le_norm q]
    have hqθ : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
    have hθG : T.geometry.threshold < θ₀ :=
      lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
        (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
    set R₀ : ℝ := residualOuterModulus θ₀ R
    have hR₀ : R₀ = max (2 * R) (4 * θ₀) := rfl
    have h2le : 2 * R ≤ R₀ := by rw [hR₀]; exact le_max_left _ _
    have h4θle : 4 * θ₀ ≤ R₀ := by rw [hR₀]; exact le_max_right _ _
    have hqR₀ : ‖q‖ < R₀ := by linarith [hq2R, h2le]
    have hthr_q : T.geometry.threshold < ‖q‖ := by linarith [hθG, hqθ]
    have hthr_R : T.geometry.threshold < R₀ / 4 := by linarith [hθG, h4θle]
    have hq4q : ‖q‖ / 4 < ‖q‖ := by linarith [hqpos]
    have hq4R : ‖q‖ / 4 < R₀ / 4 := by linarith [hqR₀]
    have hab : max T.geometry.threshold (‖q‖ / 4) < min ‖q‖ (R₀ / 4) :=
      max_lt (lt_min hthr_q hthr_R) (lt_min hq4q hq4R)
    set q₀ : ℝ := residualInnerModulus T θ₀ q R
    have hq₀eq : q₀ = (max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (R₀ / 4)) / 2 := rfl
    have h₁ : T.geometry.threshold < q₀ := by
      rw [hq₀eq]; linarith [hab, le_max_left T.geometry.threshold (‖q‖ / 4)]
    have h₂ : ‖q‖ / 4 < q₀ := by
      rw [hq₀eq]; linarith [hab, le_max_right T.geometry.threshold (‖q‖ / 4)]
    have h₃ : q₀ < ‖q‖ := by
      rw [hq₀eq]; linarith [hab, min_le_left ‖q‖ (R₀ / 4)]
    have h₄ : 4 * q₀ < R₀ := by
      rw [hq₀eq]; linarith [hab, min_le_right ‖q‖ (R₀ / 4)]
    have hcase : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖ := by
      rcases le_total (4 * θ₀) (2 * R) with h | h
      · left
        rw [hR₀]
        exact max_le le_rfl h
      · right
        rw [hR₀]
        exact max_le (by linarith [h, hqθ]) (by linarith [hqθ])
    have hadm : ResidualInnerAdmissible T q q₀ R₀ := ⟨h₁, h₂, h₃, h₄⟩
    have hstate : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hu
      unfold residualStateRadius at hu
      have hord : 8 * A.formal.ordinaryRadius < T.stateRadius :=
        (lt_min_iff.mp A.formal.ordinaryRoom).2
      have h4 : 4 * A.formal.ordinaryRadius < T.stateRadius := by
        linarith [hord, A.formal.ordinaryRadius_positive]
      have hhalf : A.formal.ordinaryRadius / 2 ≤ 4 * A.formal.ordinaryRadius := by
        nlinarith [A.formal.ordinaryRadius_positive]
      exact hu.trans_le (hhalf.trans h4.le)
    obtain ⟨hdom, -, -, -, hE⟩ :=
      residualInnerPoint_mem P hc' hcc Pc C upper R q₀ R₀ q z w u hVkeep hw hadm hcase hstate
    set y := additiveBComplexBounded C w
    set x := residualInnerPoint S q z y u
    set E := y.2.2.1
    have hE8 : ‖E‖ ≤ T.fastRadius / 8 := by
      have hlt : A.formal.fastRadius < T.fastRadius := by
        linarith [A.formal.fastRoom, A.formal.fastRadius_positive]
      have hdiv : A.formal.fastRadius / 8 ≤ T.fastRadius / 8 :=
        div_le_div_of_nonneg_right hlt.le (by norm_num)
      exact (hE.trans_le hdiv).le
    have hEfast : ‖E‖ < T.fastRadius := by linarith [hE8, T.fastRadius_positive]
    have hs := T.right_tail_sum kind n upper q₀ R₀ x E h₁ h₄ hdom hEfast
    rw [residualInnerEntry, ← hs.tsum_eq]
    have hterm : ∀ m : Fin S.left.count → ℕ,
        ‖(if kind then T.transformCoefficient upper q₀ R₀ (Fin.append m n) x
          else T.driftCoefficient upper q₀ R₀ (Fin.append m n) x) * fastMonomial E m‖ ≤ col m := by
      intro m
      rw [norm_mul]
      have hmaj := T.majorizes upper q₀ R₀ m n x h₁ h₄ hdom
      have hcoeff : ‖(if kind then T.transformCoefficient upper q₀ R₀ (Fin.append m n) x
          else T.driftCoefficient upper q₀ R₀ (Fin.append m n) x)‖ ≤ T.majorant m n := by
        cases kind
        · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmaj
        · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hmaj
      have hmon : ‖fastMonomial E m‖ ≤ (T.fastRadius / 8) ^ ∑ i, m i :=
        (residual_fastMonomial_norm_le E m).trans
          (pow_le_pow_left₀ (norm_nonneg E) hE8 _)
      calc ‖(if kind then T.transformCoefficient upper q₀ R₀ (Fin.append m n) x
            else T.driftCoefficient upper q₀ R₀ (Fin.append m n) x)‖ * ‖fastMonomial E m‖
          ≤ T.majorant m n * (T.fastRadius / 8) ^ ∑ i, m i :=
            mul_le_mul hcoeff hmon (norm_nonneg _) (T.majorant_nonnegative m n)
        _ = col m := mul_comm _ _
    calc ‖∑' m, (if kind then T.transformCoefficient upper q₀ R₀ (Fin.append m n) x
          else T.driftCoefficient upper q₀ R₀ (Fin.append m n) x) * fastMonomial E m‖
        ≤ ∑' m, ‖(if kind then T.transformCoefficient upper q₀ R₀ (Fin.append m n) x
            else T.driftCoefficient upper q₀ R₀ (Fin.append m n) x) * fastMonomial E m‖ :=
          norm_tsum_le_tsum_norm hs.summable.norm
      _ ≤ ∑' m, col m := Summable.tsum_le_tsum hterm hs.summable.norm hcols
      _ ≤ G := le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)

end Hilbert16.AdditiveB
