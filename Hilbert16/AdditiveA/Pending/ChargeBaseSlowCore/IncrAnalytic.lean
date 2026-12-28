import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the slow increment at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem innerOuter_ge {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (R : ℝ) :
    4 * L.geometry.threshold + 8 ≤ innerOuterModulus L R ∧ 2 * R ≤ innerOuterModulus L R :=
  ⟨le_max_right _ _, le_max_left _ _⟩

private theorem innerModulus_admissible {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {q : ℂ} {R : ℝ} (hq : L.geometry.threshold < ‖q‖) (hqR : ‖q‖ < innerOuterModulus L R) :
    InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) := by
  have hth : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hg := innerOuter_ge L R
  have h4 : L.geometry.threshold < innerOuterModulus L R / 4 := by linarith [hg.1]
  have hqpos : 0 < ‖q‖ := by linarith
  have hMm : max L.geometry.threshold (‖q‖ / 4) < min ‖q‖ (innerOuterModulus L R / 4) :=
    max_lt (lt_min hq (by linarith)) (lt_min (by linarith) (by linarith))
  unfold InnerAdmissible innerModulus
  have h1 := le_max_left L.geometry.threshold (‖q‖ / 4)
  have h2 := le_max_right L.geometry.threshold (‖q‖ / 4)
  have h3 := min_le_left ‖q‖ (innerOuterModulus L R / 4)
  have h5 := min_le_right ‖q‖ (innerOuterModulus L R / 4)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem innerAdmissible_max {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {q : ℂ} {q₁ q₂ R₀ : ℝ} (h₁ : InnerAdmissible L q q₁ R₀) (h₂ : InnerAdmissible L q q₂ R₀) :
    InnerAdmissible L q (max q₁ q₂) R₀ := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  refine ⟨lt_max_of_lt_left a1, lt_max_of_lt_left a2, max_lt a3 b3, ?_⟩
  rcases le_total q₁ q₂ with h | h
  · rw [max_eq_right h]; exact b4
  · rw [max_eq_left h]; exact a4

private theorem mem_polygon_of_mem_extended (G : AdditiveLateralGeometry) {M R₀ : ℝ} {upper : Bool}
    {x : ℂ} (hR₀ : 1 ≤ R₀) (hx : ‖x‖ < R₀)
    (h : x ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt G.vertexRadius M R₀ upper) :
    x ∈ additivePolygon G.factor G.slope G.obstacle G.tilt M R₀ upper := by
  have hv := G.vertexRadius_small
  have hf := G.factor_large
  have hfR : (G.factor - 1) * R₀ ≥ G.factor - 1 := by nlinarith
  rcases h with (h | h) | h
  · exact h
  · exfalso
    rw [Metric.mem_ball, dist_eq_norm] at h
    have hc : ‖((G.factor * R₀ : ℝ) : ℂ)‖ = G.factor * R₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    have e : ((G.factor * R₀ : ℝ) : ℂ) = (x - -((G.factor * R₀ : ℝ) : ℂ)) - x := by ring
    have key : ‖((G.factor * R₀ : ℝ) : ℂ)‖ ≤ ‖x - -((G.factor * R₀ : ℝ) : ℂ)‖ + ‖x‖ :=
      calc ‖((G.factor * R₀ : ℝ) : ℂ)‖ = ‖(x - -((G.factor * R₀ : ℝ) : ℂ)) - x‖ := congrArg norm e
        _ ≤ _ := norm_sub_le _ _
    rw [hc] at key
    nlinarith
  · exfalso
    rw [Metric.mem_ball, dist_eq_norm] at h
    have hc : ‖((G.factor * R₀ : ℝ) : ℂ)‖ = G.factor * R₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    have e : ((G.factor * R₀ : ℝ) : ℂ) = x - (x - ((G.factor * R₀ : ℝ) : ℂ)) := by ring
    have key : ‖((G.factor * R₀ : ℝ) : ℂ)‖ ≤ ‖x‖ + ‖x - ((G.factor * R₀ : ℝ) : ℂ)‖ :=
      calc ‖((G.factor * R₀ : ℝ) : ℂ)‖ = ‖x - (x - ((G.factor * R₀ : ℝ) : ℂ))‖ := congrArg norm e
        _ ≤ _ := norm_sub_le _ _
    rw [hc] at key
    nlinarith

private theorem real_mem_polygon (G : AdditiveLateralGeometry) {M R R₀ : ℝ} {upper : Bool}
    (hR : 0 < R) (hRR : 2 * R ≤ R₀) (hM : M ≤ 2 * R) :
    (R : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt M R₀ upper := by
  have hf := G.factor_large
  have hs := G.slope_large
  have ht := G.tilt_positive
  have ho := G.obstacle_positive
  have hos := G.obstacle_small
  have hR0 : 0 < R₀ := by linarith
  have hfR : R < G.factor * R₀ := by nlinarith
  have hom : G.obstacle * M ≤ G.obstacle * (2 * R) := mul_le_mul_of_nonneg_left hM ho.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Complex.ofReal_re]; nlinarith
  · simp only [Complex.ofReal_re]; exact hfR
  · simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re, abs_of_pos hR]
    apply mul_pos (by linarith)
    linarith
  · simp only [Complex.ofReal_im, Complex.ofReal_re, abs_of_pos hR]
    cases upper <;> simp <;> nlinarith

private theorem innerPoint_re_half (q : ℂ) : (q / 2).re = q.re / 2 := by
  simp

/-- Two admissible inner moduli give the same increment at the inner point: the slow increment does not
depend on the frozen inner modulus (`slowIncrement_congr`). -/
private theorem incrValue_congr_modulus {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool) (ε : ℝ)
    {q₁ q₂ R₀ R : ℝ} {q z : ℂ} (y : AdditiveABoundedPoint S)
    (hR : 0 < R) (hqR : ‖q‖ < 2 * R) (hRR : 2 * R ≤ R₀) (hR₀ : 1 ≤ R₀)
    (hq : 0 < q.re) (hA₁ : InnerAdmissible L q q₁ R₀) (hA₂ : InnerAdmissible L q q₂ R₀)
    (hm₁ : innerPoint S q z y ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q₁ R₀)
    (hm₂ : innerPoint S q z y ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q₂ R₀)
    (hm₃ : innerPoint S q z y ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper (max q₁ q₂) R₀) :
    incrValue P upper ε q₁ R₀ R q z y = incrValue P upper ε q₂ R₀ R q z y := by
  obtain ⟨hz₁, -, ha₁⟩ := hm₁
  obtain ⟨hz₂, -, -⟩ := hm₂
  obtain ⟨-, hζ, -⟩ := hm₃
  have hqR0 : ‖q‖ < R₀ := by linarith
  have hmax : max q₁ q₂ ≤ 2 * R := by
    have h1 : q₁ < ‖q‖ := hA₁.2.2.1
    have h2 : q₂ < ‖q‖ := hA₂.2.2.1
    exact max_le (by linarith) (by linarith)
  have hζ₁ : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt (max q₁ q₂) R₀ upper :=
    mem_polygon_of_mem_extended L.geometry hR₀ hqR0 hζ
  have hζ₂ : (R : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt (max q₁ q₂) R₀ upper :=
    real_mem_polygon L.geometry hR hRR hmax
  have hq2 : 0 < (q / 2).re := by rw [innerPoint_re_half]; linarith
  have key := slowIncrement_congr L upper (q₁ := q₁) (q₂ := q₂) (R₀ := R₀)
    hA₁.1 hA₁.2.2.2 hA₂.1 hA₂.2.2.2 (z₁ := q / 2) (z₂ := q / 2) (δ₁ := 2 * y.1) (δ₂ := 2 * y.1)
    (a₁ := innerAmplitudes S q z y) (a₂ := innerAmplitudes S q z y)
    hz₁ hz₂ hq2 hq2 ha₁ ha₁ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
    (ζ₁ := q) (ζ₂ := (R : ℂ)) hζ₁ hζ₂ hq (by simpa using hR)
  unfold incrValue
  simp only [innerPoint] at *
  linear_combination key

private theorem analyticAt_fin_append {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m n : ℕ} {f : E → Fin m → ℂ} {g : E → Fin n → ℂ}
    {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun e => Fin.append (f e) (g e)) x := by
  refine AnalyticAt.pi (fun k => ?_)
  refine Fin.addCases (motive := fun k => AnalyticAt ℂ (fun e => Fin.append (f e) (g e) k) x)
    (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.1 hf j
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.1 hg j

private theorem analyticAt_components {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : AdditiveASpec}
    {y : E → AdditiveABoundedPoint S} {x : E} (hy : AnalyticAt ℂ y x) :
    AnalyticAt ℂ (fun e => (y e).1) x ∧ AnalyticAt ℂ (fun e => (y e).2.1) x ∧
      AnalyticAt ℂ (fun e => (y e).2.2.1) x ∧ AnalyticAt ℂ (fun e => (y e).2.2.2) x :=
  ⟨analyticAt_fst.comp hy, analyticAt_fst.comp (analyticAt_snd.comp hy),
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hy)),
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hy))⟩

/-- The slow block of the inner amplitudes: a negative exponent gives the constant `negv j`, a positive one
the power `z ^ d e_j` times `q ^ (-e_j)`. -/
private theorem analyticAt_slow_block {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : AdditiveASpec} {q z : E → ℂ}
    {y : E → AdditiveABoundedPoint S} {x : E} (hq : AnalyticAt ℂ q x) (hqs : q x ∈ Complex.slitPlane)
    (hz : AnalyticAt ℂ z x) (hy2 : AnalyticAt ℂ (fun e => (y e).2.1) x)
    (negv : Fin S.slow.count → ℂ) :
    AnalyticAt ℂ (fun e => fun j : Fin S.slow.count => (y e).2.1 j * (if S.slow.exponent j < 0 then
        negv j else z e ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) *
          Complex.log (q e)))) x := by
  refine AnalyticAt.pi (fun j => ?_)
  have hyj : AnalyticAt ℂ (fun e => (y e).2.1 j) x := analyticAt_pi_iff.1 hy2 j
  by_cases h : S.slow.exponent j < 0
  · simp only [h, if_true]
    exact hyj.mul analyticAt_const
  · simp only [h, if_false]
    have hexp : AnalyticAt ℂ (fun e => Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) *
        Complex.log (q e))) x :=
      (analyticAt_const.mul (hq.clog hqs)).cexp'
    exact hyj.mul ((hz.pow _).mul hexp)

private theorem analyticAt_innerAmplitudes {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : AdditiveASpec} {q z : E → ℂ}
    {y : E → AdditiveABoundedPoint S} {x : E} (hq : AnalyticAt ℂ q x) (hqs : q x ∈ Complex.slitPlane)
    (hz : AnalyticAt ℂ z x) (hy : AnalyticAt ℂ y x) :
    AnalyticAt ℂ (fun e => innerAmplitudes S (q e) (z e) (y e)) x := by
  obtain ⟨hy1, hy2, -, hy4⟩ := analyticAt_components hy
  unfold innerAmplitudes
  exact analyticAt_fin_append (analyticAt_fin_append
    (analyticAt_slow_block hq hqs hz hy2 (fun j => Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) *
      Complex.log 2))) (AnalyticAt.pi (fun _ => analyticAt_const.mul hy1))) hy4

private theorem analyticAt_innerUnitAmplitudes {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : AdditiveASpec} {q z : E → ℂ}
    {y : E → AdditiveABoundedPoint S} {x : E} (hq : AnalyticAt ℂ q x) (hqs : q x ∈ Complex.slitPlane)
    (hz : AnalyticAt ℂ z x) (hy : AnalyticAt ℂ y x) :
    AnalyticAt ℂ (fun e => innerUnitAmplitudes S (q e) (z e) (y e)) x := by
  obtain ⟨hy1, hy2, -, hy4⟩ := analyticAt_components hy
  unfold innerUnitAmplitudes
  exact analyticAt_fin_append (analyticAt_fin_append
    (analyticAt_slow_block hq hqs hz hy2 (fun _ => 1))
    (AnalyticAt.pi (fun _ => hy1))) hy4

private theorem analyticAt_principalFormalArguments {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : AdditiveASpec) {R : ℝ}
    {q : E → ℂ} {v : E → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {x : E}
    (hq : AnalyticAt ℂ q x) (hqs : q x ∈ Complex.slitPlane)
    (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun e => principalFormalArguments S (q e) (R : ℂ) (v e)) x := by
  unfold principalFormalArguments
  refine analyticAt_fin_append (AnalyticAt.pi (fun i => ?_)) (AnalyticAt.pi (fun i => ?_))
  · have hvi : AnalyticAt ℂ (fun e => v e (Fin.castAdd S.ordinaryDimension i)) x :=
      analyticAt_pi_iff.1 hv _
    by_cases h : 0 < additiveSlowWeight S.slow i
    · simp only [h, if_true]
      exact hvi.mul (analyticAt_const.cexp')
    · simp only [h, if_false]
      exact hvi.mul (analyticAt_const.mul (analyticAt_const.sub (hq.clog hqs))).cexp'
  · exact analyticAt_pi_iff.1 hv _

private theorem innerPositivePower_cast (S : AdditiveASpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℝ) =
      ((S.slow.exponent j : ℚ) : ℝ) * (additiveASlowDenominator S : ℝ) := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  have hmul : (S.slow.exponent j) * (additiveASlowDenominator S : ℚ) =
      (((S.slow.exponent j).num * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.mpr hj) (Int.natCast_nonneg k)
  have hcast : (((S.slow.exponent j).num * (k : ℤ) : ℤ) : ℝ) =
      ((S.slow.exponent j : ℚ) : ℝ) * (additiveASlowDenominator S : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hmul
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] at h
    exact h.symm
  unfold innerPositivePower
  rw [hmul, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  exact hcast

private theorem real_pos_power_bound (d p : ℕ) (e R Q W : ℝ) (hR : 0 < R) (hQ : 0 < Q) (hW : 0 ≤ W)
    (he : 0 ≤ e) (hp : (p : ℝ) = e * d) (hz : W ^ d * R < 128 * Q) :
    W ^ p * R ^ e * Q ^ (-e) ≤ (128 : ℝ) ^ e := by
  have hWd : 0 ≤ W ^ d := pow_nonneg hW d
  have hpow : (W ^ d) ^ e = W ^ p := by
    rw [← Real.rpow_natCast W d, ← Real.rpow_mul hW, show (d : ℝ) * e = (p : ℝ) by rw [hp]; ring,
      Real.rpow_natCast]
  have hmain : W ^ p * R ^ e * Q ^ (-e) = (W ^ d * R / Q) ^ e := by
    rw [Real.div_rpow (mul_nonneg hWd hR.le) hQ.le, Real.mul_rpow hWd hR.le, hpow,
      Real.rpow_neg hQ.le, div_eq_mul_inv]
  rw [hmain]
  apply Real.rpow_le_rpow (div_nonneg (mul_nonneg hWd hR.le) hQ.le) _ he
  rw [div_le_iff₀ hQ]
  linarith

private theorem real_neg_power_bound (e R Q : ℝ) (hR : 0 < R) (hQ : 0 < Q) (hQR : Q < 2 * R) (he : e ≤ 0) :
    R ^ e * Q ^ (-e) ≤ 2 ^ (-e) := by
  have hmain : R ^ e * Q ^ (-e) = (R / Q) ^ e := by
    rw [Real.div_rpow hR.le hQ.le, Real.rpow_neg hQ.le, div_eq_mul_inv]
  rw [hmain]
  have hhalf : (1 / 2 : ℝ) ≤ R / Q := by
    rw [le_div_iff₀ hQ]; linarith
  have h1 : (R / Q) ^ e ≤ (1 / 2 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf he
  have h2 : (1 / 2 : ℝ) ^ e = 2 ^ (-e) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [h2] at h1
  exact h1

private theorem norm_exp_real_log (c : ℝ) {R : ℝ} (hR : 0 < R) :
    ‖Complex.exp ((c : ℂ) * Complex.log (R : ℂ))‖ = R ^ c := by
  have h : (c : ℂ) * Complex.log (R : ℂ) = ((c * Real.log R : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hR.le]; push_cast; ring
  rw [Complex.norm_exp, h, Complex.ofReal_re, Real.rpow_def_of_pos hR]
  congr 1
  ring

private theorem norm_exp_neg_log (c : ℝ) {q : ℂ} (hq : q ≠ 0) :
    ‖Complex.exp (-(c : ℂ) * Complex.log q)‖ = ‖q‖ ^ (-c) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hq)]
  have h : (-(c : ℂ) * Complex.log q).re = -c * Real.log ‖q‖ := by
    simp [Complex.log_re]
  rw [h]
  congr 1
  ring


private theorem additiveSlowWeight_castSucc (S : SlowProfileList) (j : Fin S.count) :
    additiveSlowWeight S (Fin.castSucc j) = S.exponent j := by
  simp [additiveSlowWeight, Fin.castSucc, Fin.append_left]

private theorem additiveSlowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have h : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := rfl
  rw [additiveSlowWeight, h, Fin.append_right]

private theorem norm_exp_mul_log_sub (c : ℝ) {R : ℝ} (hR : 0 < R) {q : ℂ} (hq : q ≠ 0) :
    ‖Complex.exp ((c : ℂ) * (Complex.log R - Complex.log q))‖ = R ^ c * ‖q‖ ^ (-c) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hR, Real.rpow_def_of_pos (norm_pos_iff.mpr hq),
    ← Real.exp_add]
  congr 1
  have h : ((c : ℂ) * (Complex.log R - Complex.log q)).re =
      c * (Real.log R - Real.log ‖q‖) := by
    simp [Complex.log_re, Complex.log_ofReal_re]
  rw [h]
  ring

private theorem slot_profile_bound {S : AdditiveASpec} {R : ℝ} {q z y1 : ℂ} (hR : 0 < R) (hq : q ≠ 0)
    (hqR : ‖q‖ < 2 * R)
    (hz : ‖z‖ ^ additiveASlowDenominator S * R < 128 * ‖q‖) {j : Fin S.slow.count} {E : ℕ}
    (hE : |((S.slow.exponent j : ℚ) : ℝ)| ≤ E) :
    ‖y1 * ((if S.slow.exponent j < 0 then (1 : ℂ) else
        z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) *
      Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
        (if 0 < S.slow.exponent j then Complex.log R else Complex.log R - Complex.log q)))‖
      ≤ (128 : ℝ) ^ E * ‖y1‖ := by
  have hc : ((S.slow.exponent j : ℚ) : ℂ) = (((S.slow.exponent j : ℚ) : ℝ) : ℂ) :=
    (Complex.ofReal_ratCast _).symm
  rw [hc]
  have hE' : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans hE
  have hEabs : -((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (neg_le_abs _).trans hE
  have h128 : (128 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ (128 : ℝ) ^ E := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE'
  have h2 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (128 : ℝ) ^ E := by
    have a1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hEabs
    have a2 : (2 : ℝ) ^ (E : ℝ) ≤ (128 : ℝ) ^ E := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    linarith
  by_cases hneg : S.slow.exponent j < 0
  · have hneg' : ((S.slow.exponent j : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
    rw [if_pos hneg, if_neg (not_lt.2 hneg.le)]
    rw [one_mul]
    rw [norm_mul, norm_exp_mul_log_sub _ hR hq]
    have hb := real_neg_power_bound _ R ‖q‖ hR (norm_pos_iff.mpr hq) hqR hneg'.le
    calc ‖y1‖ * (R ^ ((S.slow.exponent j : ℚ) : ℝ) * ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)))
        ≤ ‖y1‖ * (128 : ℝ) ^ E := mul_le_mul_of_nonneg_left (hb.trans h2) (norm_nonneg _)
      _ = (128 : ℝ) ^ E * ‖y1‖ := mul_comm _ _
  · rw [if_neg hneg]
    by_cases hpos : 0 < S.slow.exponent j
    · have hj : 0 ≤ S.slow.exponent j := hpos.le
      have hpos' : 0 < ((S.slow.exponent j : ℚ) : ℝ) := by exact_mod_cast hpos
      rw [if_pos hpos]
      simp only [norm_mul, norm_pow]
      rw [norm_exp_neg_log _ hq, norm_exp_real_log _ hR]
      have hp := innerPositivePower_cast S j hj
      have key := real_pos_power_bound (additiveASlowDenominator S) (innerPositivePower S j)
        ((S.slow.exponent j : ℚ) : ℝ) R ‖q‖ ‖z‖ hR (norm_pos_iff.mpr hq) (norm_nonneg z)
        hpos'.le hp hz
      calc ‖y1‖ * (‖z‖ ^ innerPositivePower S j * ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) *
            R ^ ((S.slow.exponent j : ℚ) : ℝ))
          = ‖y1‖ * (‖z‖ ^ innerPositivePower S j * R ^ ((S.slow.exponent j : ℚ) : ℝ) *
            ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ))) := by ring
        _ ≤ ‖y1‖ * (128 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_left key (norm_nonneg _)
        _ ≤ ‖y1‖ * (128 : ℝ) ^ E := mul_le_mul_of_nonneg_left h128 (norm_nonneg _)
        _ = (128 : ℝ) ^ E * ‖y1‖ := mul_comm _ _
    · have h0 : S.slow.exponent j = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
      have hp0 : innerPositivePower S j = 0 := by
        have hp := innerPositivePower_cast S j (by rw [h0])
        rw [h0] at hp
        exact_mod_cast (by simpa using hp)
      rw [if_neg hpos]
      have h0' : ((S.slow.exponent j : ℚ) : ℝ) = 0 := by rw [h0]; simp
      rw [h0', hp0]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (128 : ℝ) ^ E := one_le_pow₀ (by norm_num)
      nlinarith [norm_nonneg y1]

private theorem clock_profile_bound {R : ℝ} {q y1 : ℂ} (hR : 0 < R) (hq : q ≠ 0) (hqR : ‖q‖ < 2 * R) :
    ‖y1 * Complex.exp (((-1 : ℚ) : ℂ) * (if (0 : ℚ) < -1 then Complex.log R
        else Complex.log R - Complex.log q))‖ ≤ 2 * ‖y1‖ := by
  rw [if_neg (by norm_num), show ((-1 : ℚ) : ℂ) = (((-1 : ℝ)) : ℂ) by push_cast; ring]
  rw [norm_mul, norm_exp_mul_log_sub _ hR hq]
  have hb := real_neg_power_bound (-1) R ‖q‖ hR (norm_pos_iff.mpr hq) hqR (by norm_num)
  have h2 : (2 : ℝ) ^ (-(-1 : ℝ)) = 2 := by norm_num
  rw [h2] at hb
  calc ‖y1‖ * (R ^ (-1 : ℝ) * ‖q‖ ^ (-(-1 : ℝ))) ≤ ‖y1‖ * 2 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = 2 * ‖y1‖ := mul_comm _ _


private theorem innerUnit_slow_apply {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S) (j : Fin S.slow.count) :
    innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      y.2.1 j * (if S.slow.exponent j < 0 then 1 else
        z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
  unfold innerUnitAmplitudes
  rw [Fin.append_left, show (Fin.castSucc j : Fin (S.slow.count + 1)) = Fin.castAdd 1 j from rfl,
    Fin.append_left]

private theorem innerUnit_last_apply {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S) :
    innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
  unfold innerUnitAmplitudes
  rw [Fin.append_left]
  rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl, Fin.append_right]

private theorem innerUnit_natAdd_apply {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S)
    (i : Fin S.ordinaryDimension) :
    innerUnitAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i) = y.2.2.2 i := by
  unfold innerUnitAmplitudes
  rw [Fin.append_right]

private theorem principal_profile_component {S : AdditiveASpec} {R : ℝ} {q z : ℂ} {y : AdditiveABoundedPoint S}
    (hR : 0 < R) (hq : q ≠ 0) (hqR : ‖q‖ < 2 * R)
    (hz : ‖z‖ ^ additiveASlowDenominator S * R < 128 * ‖q‖) {E : ℕ}
    (hE : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ E) {ρ : ℝ}
    (hy1 : ‖y.1‖ ≤ ρ) (hy2 : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ ≤ ρ)
    (i : Fin (S.slow.count + 1)) :
    ‖principalFormalArguments S q (R : ℂ) (innerUnitAmplitudes S q z y)
      (Fin.castAdd S.ordinaryDimension i)‖ ≤ ((128 : ℝ) ^ E + 2) * ρ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hy1
  have hK : (0 : ℝ) ≤ (128 : ℝ) ^ E := by positivity
  unfold principalFormalArguments
  rw [Fin.append_left]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [innerUnit_last_apply, additiveSlowWeight_last]
    have hb := clock_profile_bound (q := q) (y1 := y.1) hR hq hqR
    nlinarith [norm_nonneg y.1]
  · rw [innerUnit_slow_apply, additiveSlowWeight_castSucc]
    have hb := slot_profile_bound (S := S) (y1 := y.2.1 j) hR hq hqR hz (hE j)
    have hy := hy2 j
    rw [mul_assoc]
    calc _ ≤ (128 : ℝ) ^ E * ‖y.2.1 j‖ := hb
      _ ≤ (128 : ℝ) ^ E * ρ := mul_le_mul_of_nonneg_left hy hK
      _ ≤ ((128 : ℝ) ^ E + 2) * ρ := by nlinarith


private theorem exponent_abs_le_bound (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  unfold additiveARoomExponentBound
  have h1 : |((S.slow.exponent j : ℚ) : ℝ)| ≤ ((⌈|((((additiveARoomData S).slow.exponent j) : ℚ) : ℝ)|⌉₊ : ℕ) : ℝ) := by
    exact Nat.le_ceil _
  have h2 : (⌈|((((additiveARoomData S).slow.exponent j) : ℚ) : ℝ)|⌉₊ : ℕ) ≤
      ∑ k : Fin (additiveARoomData S).slow.count, ⌈|((((additiveARoomData S).slow.exponent k) : ℚ) : ℝ)|⌉₊ :=
    Finset.single_le_sum (f := fun k : Fin (additiveARoomData S).slow.count =>
      ⌈|((((additiveARoomData S).slow.exponent k) : ℚ) : ℝ)|⌉₊) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have h3 : ((⌈|((((additiveARoomData S).slow.exponent j) : ℚ) : ℝ)|⌉₊ : ℕ) : ℝ) ≤
      ((∑ k : Fin (additiveARoomData S).slow.count, ⌈|((((additiveARoomData S).slow.exponent k) : ℚ) : ℝ)|⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr h2
  exact h1.trans (by exact_mod_cast h3)

private theorem core_constant_bound (S : AdditiveASpec) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) :
    c' * ((128 : ℝ) ^ additiveARoomExponentBound (additiveARoomData S) + 2) ≤ 1 / 2000 := by
  set E := additiveARoomExponentBound (additiveARoomData S) with hEdef
  set d := additiveASlowDenominator S with hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    have := additiveASlowDenominator_pos S
    exact_mod_cast this
  have hdD : additiveARoomDenominator (additiveARoomData S) = d := rfl
  unfold additiveAChargeCoreFraction additiveAChargeFraction passageFraction at hcc
  rw [hdD, ← hEdef] at hcc
  set Den : ℝ := (8 * additiveAChargeRadius d) ^ (d * (1 + E)) with hDen
  have hDenpos : 0 < Den := by
    rw [hDen]; unfold additiveAChargeRadius; positivity
  have hc2 : c' * Den ≤ 1 / 2000 := by
    have h := (le_div_iff₀ hDenpos).1 (show c' ≤ _ / Den from hcc)
    exact h.trans (min_le_left _ _)
  have hbase : (384 : ℝ) ≤ 8 * additiveAChargeRadius d := by
    unfold additiveAChargeRadius; nlinarith
  have hdpos : 0 < d := additiveASlowDenominator_pos S
  have hexp : (1 + E) ≤ d * (1 + E) := Nat.le_mul_of_pos_left _ hdpos
  have hKle : (128 : ℝ) ^ E + 2 ≤ Den := by
    have hEge : (1 : ℝ) ≤ (384 : ℝ) ^ E := one_le_pow₀ (by norm_num)
    have hEle : (128 : ℝ) ^ E ≤ (384 : ℝ) ^ E := pow_le_pow_left₀ (by norm_num) (by norm_num) E
    have hb1 : (384 : ℝ) ^ (1 + E) ≤ (8 * additiveAChargeRadius d) ^ (1 + E) :=
      pow_le_pow_left₀ (by norm_num) hbase _
    have hb2 : (8 * additiveAChargeRadius d) ^ (1 + E) ≤ (8 * additiveAChargeRadius d) ^ (d * (1 + E)) :=
      pow_le_pow_right₀ (by linarith) hexp
    have hb3 : (384 : ℝ) ^ (1 + E) = 384 * (384 : ℝ) ^ E := by
      rw [pow_add, pow_one, mul_comm]
    rw [hDen]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hKle hc'.le
  linarith


private theorem analyticAt_formal_truncation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S' : SlowProfileList} {p : ℕ} {A' : AdditiveSlowSeries S' p 1}
    (B : FormalSlowPrimitives A') (J : ℕ) (logW : ℂ) {f : E → ComplexSpace (S'.count + 1 + p)}
    {lq : E → ℂ} {x0 : E} (hf : AnalyticAt ℂ f x0)
    (hfD : ‖fun a : Fin (S'.count + 1) => f x0 (Fin.castAdd p a)‖ < B.profileRadius ∧
      ‖(fun a : Fin p => f x0 (Fin.natAdd (S'.count + 1) a)) - A'.parameterCenter‖ < B.parameterRadius)
    (hlq : AnalyticAt ℂ lq x0) :
    AnalyticAt ℂ (fun e => B.truncation 0 1 J (f e) logW (lq e)) x0 := by
  unfold FormalSlowPrimitives.truncation
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul ?_))
  have c1 : Continuous fun v : ComplexSpace (S'.count + 1 + p) =>
      (fun a : Fin (S'.count + 1) => v (Fin.castAdd p a)) :=
    continuous_pi fun a => continuous_apply _
  have c2 : Continuous fun v : ComplexSpace (S'.count + 1 + p) =>
      (fun a : Fin p => v (Fin.natAdd (S'.count + 1) a)) - A'.parameterCenter :=
    (continuous_pi fun a => continuous_apply _).sub continuous_const
  have hD : IsOpen {v : ComplexSpace (S'.count + 1 + p) |
      ‖fun a : Fin (S'.count + 1) => v (Fin.castAdd p a)‖ < B.profileRadius ∧
      ‖(fun a : Fin p => v (Fin.natAdd (S'.count + 1) a)) - A'.parameterCenter‖ < B.parameterRadius} :=
    (isOpen_lt c1.norm continuous_const).inter (isOpen_lt c2.norm continuous_const)
  have hev : ∀ᶠ e in nhds x0, f e ∈ {v : ComplexSpace (S'.count + 1 + p) |
      ‖fun a : Fin (S'.count + 1) => v (Fin.castAdd p a)‖ < B.profileRadius ∧
      ‖(fun a : Fin p => v (Fin.natAdd (S'.count + 1) a)) - A'.parameterCenter‖ < B.parameterRadius} :=
    hf.continuousAt.preimage_mem_nhds (hD.mem_nhds hfD)
  have hsplit : (fun e => (B.polynomial 0 1 j (f e)).eval (logW - lq e)) =ᶠ[nhds x0]
      fun e => (B.polynomial 0 1 j (f e)).coeff 0 +
        (B.polynomial 0 1 j (f e)).coeff 1 * (logW - lq e) := by
    filter_upwards [hev] with e he
    have hdeg := B.log_degree 0 1 j (f e) (Nat.zero_le 1) le_rfl he.1 he.2
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ]
  have hc0 : AnalyticAt ℂ (fun e => (B.polynomial 0 1 j (f e)).coeff 0) x0 :=
    (B.analytic 0 1 j 0 (Nat.zero_le 1) le_rfl (f x0) hfD).comp hf
  have hc1 : AnalyticAt ℂ (fun e => (B.polynomial 0 1 j (f e)).coeff 1) x0 :=
    (B.analytic 0 1 j 1 (Nat.zero_le 1) le_rfl (f x0) hfD).comp hf
  exact (hc0.add (hc1.mul (analyticAt_const.sub hlq))).congr hsplit.symm

private theorem analyticAt_slowChargeNormalization {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : AdditiveASpec} {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (ε R : ℝ) {q : E → ℂ}
    {v : E → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {x0 : E}
    (hq : AnalyticAt ℂ q x0) (hqs : q x0 ∈ Complex.slitPlane) (hv : AnalyticAt ℂ v x0)
    (hD : ‖fun a : Fin (S.slow.count + 1) => principalFormalArguments S (q x0) (R : ℂ) (v x0)
        (Fin.castAdd S.ordinaryDimension a)‖ <
        (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).profileRadius ∧
      ‖(fun a : Fin S.ordinaryDimension => principalFormalArguments S (q x0) (R : ℂ) (v x0)
          (Fin.natAdd (S.slow.count + 1) a)) - complexify S.parameterCenter‖ <
        (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).parameterRadius) :
    AnalyticAt ℂ (fun e => slowChargeNormalization P ε R (q e) (v e)) x0 := by
  unfold slowChargeNormalization
  have hu := analyticAt_principalFormalArguments (R := R) S hq hqs hv
  exact analyticAt_formal_truncation (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0))
    (max 1 ⌊ε * R⌋₊) (Real.log R : ℂ) hu hD (hq.clog hqs)

private theorem principalFormalArguments_natAdd_apply {S : AdditiveASpec} (q w : ℂ)
    (x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (a : Fin S.ordinaryDimension) :
    principalFormalArguments S q w x (Fin.natAdd (S.slow.count + 1) a) = x (Fin.natAdd (S.slow.count + 1) a) := by
  unfold principalFormalArguments
  rw [Fin.append_right]

/-- The normalization arguments at the inner point lie in the domain of the formal primitives. -/
private theorem principal_mem_formal_domain {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {R : ℝ} {q z : ℂ}
    {y : AdditiveABoundedPoint S} (hR : 0 < R) (hq : q ≠ 0) (hqR : ‖q‖ < 2 * R)
    (hz : ‖z‖ ^ additiveASlowDenominator S * R < 128 * ‖q‖)
    (hy1 : ‖y.1‖ ≤ 7 / 4 * (c' * P.profileRadius))
    (hy2 : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ ≤ 7 / 4 * (c' * P.profileRadius))
    (hyP : ‖y.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * (c' * P.parameterRadius)) :
    ‖fun a : Fin (S.slow.count + 1) => principalFormalArguments S q (R : ℂ)
        (innerUnitAmplitudes S q z y) (Fin.castAdd S.ordinaryDimension a)‖ <
        (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).profileRadius ∧
      ‖(fun a : Fin S.ordinaryDimension => principalFormalArguments S q (R : ℂ)
          (innerUnitAmplitudes S q z y) (Fin.natAdd (S.slow.count + 1) a)) -
        complexify S.parameterCenter‖ <
        (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).parameterRadius := by
  have hK := core_constant_bound S hc' hcc
  have hPF := P.formal_profile 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)
  have hPFp := P.formal_parameter 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)
  have hPpos := P.profileRadius_positive
  have hPpos' := P.parameterRadius_positive
  have hFpos := (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).profileRadius_positive
  have hFpos' := (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).parameterRadius_positive
  have hEnn : (0 : ℝ) ≤ (128 : ℝ) ^ additiveARoomExponentBound (additiveARoomData S) := by positivity
  set E := additiveARoomExponentBound (additiveARoomData S) with hE
  have hK2 : (2 : ℝ) ≤ (128 : ℝ) ^ E + 2 := by linarith
  have hc1 : c' ≤ 1 := by nlinarith
  set ρ : ℝ := 7 / 4 * (c' * P.profileRadius) with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]; exact mul_nonneg (by norm_num) (mul_nonneg hc'.le hPpos.le)
  have hKc : c' * ((128 : ℝ) ^ E + 2) * P.profileRadius ≤ 1 / 2000 * P.profileRadius :=
    mul_le_mul_of_nonneg_right hK hPpos.le
  have hKρ : ((128 : ℝ) ^ E + 2) * ρ < 8 * P.profileRadius := by
    have e1 : ((128 : ℝ) ^ E + 2) * ρ = 7 / 4 * (c' * ((128 : ℝ) ^ E + 2) * P.profileRadius) := by
      rw [hρ]; ring
    rw [e1]
    nlinarith
  constructor
  · rw [pi_norm_lt_iff hFpos]
    intro a
    have hb := principal_profile_component (S := S) (R := R) (q := q) (z := z) (y := y) hR hq hqR hz
      (E := E) (fun j => exponent_abs_le_bound S j) (ρ := ρ) hy1 hy2 a
    have hF : 8 * P.profileRadius ≤ (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)).profileRadius := hPF
    exact lt_of_le_of_lt hb (lt_of_lt_of_le hKρ hF)
  · have hfun : (fun a : Fin S.ordinaryDimension => principalFormalArguments S q (R : ℂ)
          (innerUnitAmplitudes S q z y) (Fin.natAdd (S.slow.count + 1) a)) - complexify S.parameterCenter =
        y.2.2.2 - complexify S.parameterCenter := by
      funext a
      simp only [Pi.sub_apply, principalFormalArguments_natAdd_apply, innerUnit_natAdd_apply]
    rw [hfun]
    have h1 : 7 / 4 * (c' * P.parameterRadius) ≤ 8 * P.parameterRadius := by
      nlinarith
    exact lt_of_lt_of_le hyP (le_trans h1 hPFp)

private theorem analyticAt_innerPoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : AdditiveASpec} {q z : E → ℂ} {y : E → AdditiveABoundedPoint S} {x0 : E}
    (hq : AnalyticAt ℂ q x0) (hqs : q x0 ∈ Complex.slitPlane) (hz : AnalyticAt ℂ z x0)
    (hy : AnalyticAt ℂ y x0) :
    AnalyticAt ℂ (fun e => innerPoint S (q e) (z e) (y e)) x0 := by
  unfold innerPoint
  exact (hq.div analyticAt_const two_ne_zero).prod
    (hq.prod (analyticAt_innerAmplitudes hq hqs hz hy))

/-- The fixed-modulus increment is analytic at a point where the canonical primitive is analytic at the two
endpoint points and the normalization is analytic. -/
private theorem analyticAt_incrValue_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : AdditiveASpec} {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (upper : Bool) (ε : ℝ) {qb R₀ R : ℝ}
    {q z : E → ℂ} {y : E → AdditiveABoundedPoint S} {x0 : E}
    (hq : AnalyticAt ℂ q x0) (hqs : q x0 ∈ Complex.slitPlane) (hz : AnalyticAt ℂ z x0)
    (hy : AnalyticAt ℂ y x0)
    (hΛa : AnalyticAt ℂ (canonicalPrimitive L upper qb R₀) (innerPoint S (q x0) (z x0) (y x0)))
    (hΛb : AnalyticAt ℂ (canonicalPrimitive L upper qb R₀)
      ((q x0 / 2, (R : ℂ), innerAmplitudes S (q x0) (z x0) (y x0))))
    (hN : AnalyticAt ℂ (fun e => slowChargeNormalization P ε R (q e)
      (innerUnitAmplitudes S (q e) (z e) (y e))) x0) :
    AnalyticAt ℂ (fun e => incrValue P upper ε qb R₀ R (q e) (z e) (y e)) x0 := by
  obtain ⟨hy1, -, -, -⟩ := analyticAt_components hy
  have A1 : AnalyticAt ℂ (fun e => canonicalPrimitive L upper qb R₀ (innerPoint S (q e) (z e) (y e))) x0 :=
    AnalyticAt.comp (f := fun e => innerPoint S (q e) (z e) (y e)) hΛa
      (analyticAt_innerPoint hq hqs hz hy)
  have hcomp2 : AnalyticAt ℂ (fun e => (q e / 2, (R : ℂ), innerAmplitudes S (q e) (z e) (y e))) x0 :=
    (hq.div analyticAt_const two_ne_zero).prod
      (analyticAt_const.prod (analyticAt_innerAmplitudes hq hqs hz hy))
  have A2 : AnalyticAt ℂ (fun e => canonicalPrimitive L upper qb R₀
      (q e / 2, (R : ℂ), innerAmplitudes S (q e) (z e) (y e))) x0 :=
    AnalyticAt.comp (f := fun e => (q e / 2, (R : ℂ), innerAmplitudes S (q e) (z e) (y e))) hΛb hcomp2
  have hhalf : AnalyticAt ℂ (fun e => q e / 2) x0 := hq.div analyticAt_const two_ne_zero
  have A3 : AnalyticAt ℂ (fun e => (S.sign : ℂ) * (q e + 2 * (y e).1 * (q e / 2) * Complex.log (q e))) x0 :=
    analyticAt_const.mul (hq.add (((analyticAt_const.mul hy1).mul hhalf).mul (hq.clog hqs)))
  have A4 : AnalyticAt ℂ (fun e => (S.sign : ℂ) * ((R : ℂ) + 2 * (y e).1 * (q e / 2) *
      Complex.log (R : ℂ))) x0 :=
    analyticAt_const.mul ((analyticAt_const.add (((analyticAt_const.mul hy1).mul hhalf).mul analyticAt_const)))
  unfold incrValue slowPrimitivePart
  exact ((A1.sub A3).sub (A2.sub A4)).add hN

private theorem isOpen_additiveInnerRoom (θ α : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom θ α upper) := by
  have hc : Continuous fun q : ℂ => (if upper then q.im else -q.im) := by
    cases upper <;> simp <;> fun_prop
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (by fun_prop) hc)

private theorem isOpen_additiveAChargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (κ r ρ : ℝ) : IsOpen (additiveAChargeRoom C κ r ρ) := by
  have c1 : Continuous fun y : AdditiveABoundedPoint S => ‖y.1‖ :=
    continuous_norm.comp continuous_fst
  have c2 : Continuous fun y : AdditiveABoundedPoint S => ‖y.2.1‖ :=
    continuous_norm.comp (continuous_fst.comp continuous_snd)
  have c3 : Continuous fun y : AdditiveABoundedPoint S => ‖y.2.2.1‖ :=
    continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c4 : Continuous fun y : AdditiveABoundedPoint S => ‖y.2.2.2 - complexify S.parameterCenter‖ :=
    continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
  have c5 : Continuous fun y : AdditiveABoundedPoint S => |y.1.im| :=
    continuous_abs.comp (Complex.continuous_im.comp continuous_fst)
  have hbox : IsOpen (additiveABoundedBox S r ρ) :=
    (isOpen_lt c1 continuous_const).inter ((isOpen_lt c2 continuous_const).inter
      ((isOpen_lt c3 continuous_const).inter (isOpen_lt c4 continuous_const)))
  have hκ : IsOpen {y : AdditiveABoundedPoint S | |y.1.im| < κ} := isOpen_lt c5 continuous_const
  exact (hbox.inter hκ).preimage (additiveAComplexBoundedCLM C).continuous

private theorem innerOuter_cases {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (R : ℝ)
    {q : ℂ} (hq : L.geometry.threshold + 2 < ‖q‖) :
    innerOuterModulus L R ≤ 2 * R ∨ innerOuterModulus L R ≤ 4 * ‖q‖ := by
  rcases le_total (4 * L.geometry.threshold + 8) (2 * R) with h | h
  · left
    unfold innerOuterModulus
    exact max_le le_rfl h
  · right
    unfold innerOuterModulus
    exact max_le (by linarith) (by linarith)

/-- The normalized slow increment at the inner point is analytic on the domain of the inner factors.
Proof sketch: as `innerEntry_analytic`: near each point fix the inner modulus (`slowIncrement_congr` with the same inner point and
`(q/2, R)`), then the canonical primitive at fixed moduli is analytic on `lateralPolygonDomain` (`canonicalPrimitive_spec`; the points
`(q/2, q, a')` and `(q/2, R, a')` lie there, `innerPoint_mem`), the action terms are analytic for `0 < re`, and the normalization is a
finite sum of analytic functions (`FormalSlowPrimitives.analytic`, `principalFormalArguments` analytic in `(q, z, w)` for `0 < re q`).
Source: `06-additive.tex:729–826`. -/
theorem incrEntry_analytic {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (ε : ℝ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∀ R : ℝ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
        incrEntry P upper ε R p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2))
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} := by
  intro d r room R
  intro p hp
  obtain ⟨hqin, hq2R, hz2r, hroom, hpow⟩ := hp
  have hθ : L.geometry.threshold + 2 ≤ θ₀ := by
    linarith [le_max_right 1 L.geometry.threshold]
  have hθ1 : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hre : θ₀ < p.1.re := hqin.1
  have hθq : θ₀ < ‖p.1‖ := lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hθpos : 0 < θ₀ := by linarith
  have hqpos : 0 < ‖p.1‖ := hθpos.trans hθq
  have hq0 : p.1 ≠ 0 := norm_pos_iff.1 hqpos
  have hRpos : 0 < R := by linarith
  have hg := innerOuter_ge L R
  have hR₀1 : (1 : ℝ) ≤ innerOuterModulus L R := by linarith [hg.1]
  have hθR₀ : L.geometry.threshold < ‖p.1‖ := by linarith
  have hqR₀ : ‖p.1‖ < innerOuterModulus L R := by linarith [hg.2]
  have hAb := innerModulus_admissible L hθR₀ hqR₀
  have hcase0 := innerOuter_cases L R (q := p.1) (by linarith)
  have hmb := (innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
    (innerModulus L p.1 R) (innerOuterModulus L R) p.1 p.2.1 p.2.2 ⟨hqin, hq2R, hz2r, hpow⟩ hroom hAb
    hcase0).1
  have hcan := (canonicalPrimitive_spec L upper hAb.1 hAb.2.2.2).1
  have hpA : innerPoint S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2) ∈
      lateralPolygonDomain L upper (innerModulus L p.1 R) (innerOuterModulus L R) :=
    ⟨hmb.1, mem_polygon_of_mem_extended L.geometry hR₀1 hqR₀ hmb.2.1, hmb.2.2⟩
  have hpB : (p.1 / 2, (R : ℂ), innerAmplitudes S p.1 p.2.1 (additiveAComplexBoundedCLM C p.2.2)) ∈
      lateralPolygonDomain L upper (innerModulus L p.1 R) (innerOuterModulus L R) :=
    ⟨hmb.1, real_mem_polygon L.geometry hRpos hg.2 (by linarith [hAb.2.2.1]), hmb.2.2⟩
  have hΛa := hcan _ hpA
  have hΛb := hcan _ hpB
  have hq1 : AnalyticAt ℂ (fun e : ℂ × ℂ × ComplexSpace a => e.1) p := analyticAt_fst
  have hz1 : AnalyticAt ℂ (fun e : ℂ × ℂ × ComplexSpace a => e.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hsnd2 : AnalyticAt ℂ (fun e : ℂ × ℂ × ComplexSpace a => e.2.2) p :=
    AnalyticAt.comp (g := fun q : ℂ × ComplexSpace a => q.2) (f := fun e : ℂ × ℂ × ComplexSpace a => e.2)
      analyticAt_snd analyticAt_snd
  have hy1' : AnalyticAt ℂ (fun e : ℂ × ℂ × ComplexSpace a => additiveAComplexBoundedCLM C e.2.2) p :=
    AnalyticAt.comp (g := additiveAComplexBoundedCLM C) (f := fun e : ℂ × ℂ × ComplexSpace a => e.2.2)
      ((additiveAComplexBoundedCLM C).analyticAt p.2.2) hsnd2
  have hre0 : 0 < p.1.re := by linarith
  have hqs : p.1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hre0)
  have hr1 : 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) ≤
      7 / 4 * (c' * P.profileRadius) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  obtain ⟨hb, -⟩ := id hroom
  obtain ⟨hb1, hb2, -, hb4⟩ := hb
  have hy1 : ‖(additiveAComplexBoundedCLM C p.2.2).1‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
    le_trans hb1.le hr1
  have hy2 : ∀ j : Fin S.slow.count, ‖(additiveAComplexBoundedCLM C p.2.2).2.1 j‖ ≤
      7 / 4 * (c' * P.profileRadius) := fun j =>
    le_trans (le_trans (norm_le_pi_norm _ j) hb2.le) hr1
  have hD := principal_mem_formal_domain P hc' hcc hRpos hq0 hq2R hpow hy1 hy2 hb4
  have hN := analyticAt_slowChargeNormalization P ε R (q := fun e : ℂ × ℂ × ComplexSpace a => e.1)
    (v := fun e => innerUnitAmplitudes S e.1 e.2.1 (additiveAComplexBoundedCLM C e.2.2)) hq1 hqs
    (analyticAt_innerUnitAmplitudes hq1 hqs hz1 hy1') hD
  have hG := analyticAt_incrValue_fixed P upper ε (q := fun e : ℂ × ℂ × ComplexSpace a => e.1)
    (z := fun e => e.2.1) (y := fun e => additiveAComplexBoundedCLM C e.2.2) hq1 hqs hz1 hy1' hΛa hΛb hN
  have oInner : IsOpen {x : ℂ × ℂ × ComplexSpace a | x.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
    (isOpen_additiveInnerRoom θ₀ α₀ upper).preimage continuous_fst
  have oR1 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.1‖ < 2 * R} :=
    isOpen_lt (by fun_prop) continuous_const
  have oR2 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.2.1‖ < 2 * r} :=
    isOpen_lt (by fun_prop) continuous_const
  have oRoom : IsOpen {x : ℂ × ℂ × ComplexSpace a | x.2.2 ∈ room} :=
    (isOpen_additiveAChargeRoom C κ (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt)) (7 / 4 * (c' * P.parameterRadius))).preimage (continuous_snd.comp continuous_snd)
  have oPow : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.2.1‖ ^ d * R < 128 * ‖x.1‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have oL : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.1‖ / 4 < innerModulus L p.1 R} :=
    isOpen_lt (by fun_prop) continuous_const
  have oU : IsOpen {x : ℂ × ℂ × ComplexSpace a | innerModulus L p.1 R < ‖x.1‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hTopen := oInner.inter (oR1.inter (oR2.inter (oRoom.inter (oPow.inter (oL.inter oU)))))
  have hpT : p ∈ {x : ℂ × ℂ × ComplexSpace a | x.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧
      ‖x.1‖ < 2 * R ∧ ‖x.2.1‖ < 2 * r ∧ x.2.2 ∈ room ∧ ‖x.2.1‖ ^ d * R < 128 * ‖x.1‖ ∧
      ‖x.1‖ / 4 < innerModulus L p.1 R ∧ innerModulus L p.1 R < ‖x.1‖} :=
    ⟨hqin, hq2R, hz2r, hroom, hpow, hAb.2.1, hAb.2.2.1⟩
  have hGF : (fun x : ℂ × ℂ × ComplexSpace a =>
      incrValue P upper ε (innerModulus L p.1 R) (innerOuterModulus L R) R x.1 x.2.1
        (additiveAComplexBoundedCLM C x.2.2)) =ᶠ[nhds p]
      (fun x : ℂ × ℂ × ComplexSpace a => incrEntry P upper ε R x.1 x.2.1
        (additiveAComplexBoundedCLM C x.2.2)) := by
    refine Filter.eventually_of_mem (hTopen.mem_nhds hpT) (fun x hx => ?_)
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hx
    have hθx : L.geometry.threshold < ‖x.1‖ := by
      have := Complex.re_le_norm x.1
      linarith [hx1.1]
    have hxR₀ : ‖x.1‖ < innerOuterModulus L R := lt_of_lt_of_le hx2 hg.2
    have hA1 := innerModulus_admissible L hθx hxR₀
    have hA2 : InnerAdmissible L x.1 (innerModulus L p.1 R) (innerOuterModulus L R) :=
      ⟨hAb.1, hx6, hx7, hAb.2.2.2⟩
    have hcase := innerOuter_cases L R (q := x.1) (by linarith [Complex.re_le_norm x.1, hx1.1])
    have hm1 := (innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
      (innerModulus L x.1 R) (innerOuterModulus L R) x.1 x.2.1 x.2.2 ⟨hx1, hx2, hx3, hx5⟩ hx4 hA1
      hcase).1
    have hm2 := (innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
      (innerModulus L p.1 R) (innerOuterModulus L R) x.1 x.2.1 x.2.2 ⟨hx1, hx2, hx3, hx5⟩ hx4 hA2
      hcase).1
    have hm3 := (innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
      (max (innerModulus L x.1 R) (innerModulus L p.1 R)) (innerOuterModulus L R) x.1 x.2.1 x.2.2
      ⟨hx1, hx2, hx3, hx5⟩ hx4 (innerAdmissible_max hA1 hA2) hcase).1
    have hxq : 0 < x.1.re := by linarith [hx1.1]
    exact (incrValue_congr_modulus P upper ε (additiveAComplexBoundedCLM C x.2.2) hRpos hx2 hg.2 hR₀1
      hxq hA1 hA2 hm1 hm2 hm3).symm
  exact hG.congr hGF

end Hilbert16.AdditiveA
