import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerWorking
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Actual
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Formal expansion of the residual tails at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

private lemma residualInnerEntryFormal_tail {K p q : ℝ} (hK : 0 < K) (hp : 0 < p) (hKp : K * p ≤ 1 / 2)
    (hq : 0 < q) {J : ℕ} (hJ1 : p * q ≤ 2 * (J : ℝ)) (hJ2 : (J : ℝ) ≤ p * q) :
    K ^ (J + 1) * (J.factorial : ℝ) * (q ^ J)⁻¹ ≤ K * Real.exp (-(Real.log 2 * p / 2 * q)) := by
  have hfac : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
  have hJq : (J : ℝ) ^ J ≤ (p * q) ^ J := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ2 J
  have hqJ : 0 < q ^ J := pow_pos hq J
  have h2 : K ^ (J + 1) * (J.factorial : ℝ) ≤ K ^ (J + 1) * (p * q) ^ J :=
    mul_le_mul_of_nonneg_left (hfac.trans hJq) (pow_nonneg hK.le _)
  have h3 : K ^ (J + 1) * (p * q) ^ J * (q ^ J)⁻¹ = K * (K * p) ^ J := by
    field_simp
    ring
  have h1 : K ^ (J + 1) * (J.factorial : ℝ) * (q ^ J)⁻¹ ≤ K * (K * p) ^ J :=
    (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hqJ.le)).trans h3.le
  have h4 : (K * p) ^ J ≤ (1 / 2) ^ J := pow_le_pow_left₀ (mul_nonneg hK.le hp.le) hKp J
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h5 : (1 / 2 : ℝ) ^ J = Real.exp (-(Real.log 2 * (J : ℝ))) := by
    rw [show -(Real.log 2 * (J : ℝ)) = (J : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul, hexp2]
  have hfin : Real.log 2 * p / 2 * q ≤ Real.log 2 * (J : ℝ) := by
    have := mul_nonneg hl2 (sub_nonneg.mpr hJ1)
    nlinarith
  calc K ^ (J + 1) * (J.factorial : ℝ) * (q ^ J)⁻¹ ≤ K * (K * p) ^ J := h1
    _ ≤ K * (1 / 2) ^ J := mul_le_mul_of_nonneg_left h4 hK.le
    _ = K * Real.exp (-(Real.log 2 * (J : ℝ))) := by rw [h5]
    _ ≤ K * Real.exp (-(Real.log 2 * p / 2 * q)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le

private lemma residualInnerEntryFormal_monomial {k : ℕ} (v : ComplexSpace k) (μ : Fin k → ℕ) :
    ‖fastMonomial v μ‖ ≤ ‖v‖ ^ additiveFastDegree μ := by
  simp only [fastMonomial, additiveFastDegree, norm_prod, norm_pow]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i, ‖v‖ ^ μ i :=
      Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v _) _)
    _ = ‖v‖ ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ ‖v‖

private lemma additiveBComplexBounded_add {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (w v : ComplexSpace a) :
    additiveBComplexBounded C (w + v) =
      additiveBComplexBounded C w + additiveBComplexBounded C v := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((w + v) j).re) =
      (fun j => (w j).re) + (fun j => (v j).re) := by
    ext j; simp
  have him : (fun j : Fin a => ((w + v) j).im) =
      (fun j => (w j).im) + (fun j => (v j).im) := by
    ext j; simp
  rw [hre, him, C.layout.map_add, C.layout.map_add]
  ext <;> simp [complexify] <;> ring

private lemma additiveBComplexBounded_smul {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (z : ℂ) (w : ComplexSpace a) :
    additiveBComplexBounded C (z • w) = z • additiveBComplexBounded C w := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((z • w) j).re) =
      z.re • (fun j => (w j).re) - z.im • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]
  have him : (fun j : Fin a => ((z • w) j).im) =
      z.im • (fun j => (w j).re) + z.re • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]; ring
  rw [hre, him, C.layout.map_sub, C.layout.map_smul, C.layout.map_smul,
    C.layout.map_add, C.layout.map_smul, C.layout.map_smul]
  ext <;> apply Complex.ext <;>
    simp [complexify, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

private noncomputable def residualInnerBoundedCLM {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := additiveBComplexBounded_add C
      map_smul' := additiveBComplexBounded_smul C }
  ⟨B, B.continuous_of_finiteDimensional⟩

private lemma residualInnerEntryFormal_c_small {S : AdditiveBSpec} {c' : ℝ}
    (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S)) : c' ≤ 1 / 4096 := by
  have hdiv : additiveBChargeCoreFraction (additiveBRoomData S) ≤
      additiveBChargeRoomFraction (additiveBRoomData S) := by
    unfold additiveBChargeCoreFraction
    refine div_le_self (additiveBChargeRoomFraction_pos _).le (one_le_pow₀ ?_)
    have hd : (0 : ℝ) ≤ (additiveBRoomDenominator (additiveBRoomData S) : ℝ) := Nat.cast_nonneg _
    unfold additiveBChargeRadius
    linarith
  have hfr : additiveBChargeRoomFraction (additiveBRoomData S) ≤ 1 / 4096 := by
    unfold additiveBChargeRoomFraction
    exact min_le_left _ _
  exact hcc.trans (hdiv.trans hfr)

private lemma residualInnerEntryFormal_fast
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖(additiveBComplexBounded C w).2.2.1‖ < A.formal.fastRadius / 8 := by
  have hcsmall : c' ≤ 1 / 4096 := residualInnerEntryFormal_c_small hcc
  simp only [additiveBChargeRoom, Set.mem_preimage, additiveBBoundedBox, Set.mem_setOf_eq] at hw
  set m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hE : ‖(additiveBComplexBounded C w).2.2.1‖ < 7 / 4 * (c' * m) := hw.2.2.1
  have hm : m ≤ A.formal.fastRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hpos : 0 < A.formal.fastRadius := A.formal.fastRadius_positive
  have h1 : 7 / 4 * (c' * m) ≤ A.formal.fastRadius * (7 / 4 * (1 / 4096)) := by
    calc
      7 / 4 * (c' * m) = m * (7 / 4 * c') := by ring
      _ ≤ A.formal.fastRadius * (7 / 4 * c') :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ A.formal.fastRadius * (7 / 4 * (1 / 4096)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcsmall (by norm_num)) hpos.le
  have h2 : A.formal.fastRadius * (7 / 4 * (1 / 4096)) < A.formal.fastRadius / 8 := by
    have hlt : (7 : ℝ) / 4 * ((1 : ℝ) / 4096) < (1 : ℝ) / 8 := by norm_num
    have hdiv : A.formal.fastRadius / 8 = A.formal.fastRadius * (1 / 8) := by ring
    rw [hdiv]
    exact mul_lt_mul_of_pos_left hlt hpos
  exact lt_trans (lt_of_lt_of_le hE h1) h2

private lemma residualInnerEntryFormal_moduli
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) {upper : Bool} {d : ℕ} {r R : ℝ} {q z : ℂ}
    (hV : InnerValid (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper d r R q z) :
    ResidualInnerAdmissible T q (residualInnerModulus T (additiveBChargeTheta0 Pc) q R)
        (residualOuterModulus (additiveBChargeTheta0 Pc) R) ∧
      (residualOuterModulus (additiveBChargeTheta0 Pc) R ≤ 2 * R ∨
        residualOuterModulus (additiveBChargeTheta0 Pc) R ≤ 4 * ‖q‖) := by
  let θ₀ : ℝ := additiveBChargeTheta0 Pc
  have hV' : InnerValid θ₀ (additiveBChargeAngle0 Pc) upper d r R q z := hV
  unfold InnerValid at hV'
  obtain ⟨hqin, hq2R, -, -⟩ := hV'
  obtain ⟨hqre, -⟩ := hqin
  have hθ1 : (1 : ℝ) ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
  have hqpos : 0 < ‖q‖ := by linarith [hqre, hθ1, Complex.re_le_norm q]
  have hqθ : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  let R₀ : ℝ := residualOuterModulus θ₀ R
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
  let q₀ : ℝ := residualInnerModulus T θ₀ q R
  have hq₀eq : q₀ = (max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (R₀ / 4)) / 2 := rfl
  have h₁ : T.geometry.threshold < q₀ := by
    rw [hq₀eq]; linarith [hab, le_max_left T.geometry.threshold (‖q‖ / 4)]
  have h₂ : ‖q‖ / 4 < q₀ := by
    rw [hq₀eq]; linarith [hab, le_max_right T.geometry.threshold (‖q‖ / 4)]
  have h₃ : q₀ < ‖q‖ := by
    rw [hq₀eq]; linarith [hab, min_le_left ‖q‖ (R₀ / 4)]
  have h₄ : 4 * q₀ < R₀ := by
    rw [hq₀eq]; linarith [hab, min_le_right ‖q‖ (R₀ / 4)]
  refine ⟨⟨h₁, h₂, h₃, h₄⟩, ?_⟩
  rcases le_total (4 * θ₀) (2 * R) with h | h
  · left
    change R₀ ≤ 2 * R
    rw [hR₀]
    exact max_le le_rfl h
  · right
    change R₀ ≤ 4 * ‖q‖
    rw [hR₀]
    exact max_le (by linarith [h, hqθ]) (by linarith [hqθ])

private lemma residualInnerEntryFormal_witness
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) :
    ∃ R : ℝ, ∃ q z : ℂ, InnerValid (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper
      (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S)) R q z := by
  let θ₀ : ℝ := additiveBChargeTheta0 Pc
  let α₀ : ℝ := additiveBChargeAngle0 Pc
  let d : ℕ := additiveBDenominator S
  let r : ℝ := additiveBChargeRadius d
  refine ⟨θ₀ + 2, ((θ₀ + 1 : ℝ) : ℂ), 0, ?_⟩
  have hθ1 : (1 : ℝ) ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
  have hα : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hre : (((θ₀ + 1 : ℝ) : ℂ)).re = θ₀ + 1 := Complex.ofReal_re _
  have him0 : (((θ₀ + 1 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  have hpos : 0 < θ₀ + 1 := by linarith
  have hnorm : ‖((θ₀ + 1 : ℝ) : ℂ)‖ = θ₀ + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hre]; linarith
    · have hside : (if upper then (((θ₀ + 1 : ℝ) : ℂ)).im else -(((θ₀ + 1 : ℝ) : ℂ)).im) = 0 := by
        cases upper <;> simp [him0]
      rw [hside, hre]
      have : 0 < α₀ * (θ₀ + 1) := mul_pos hα hpos
      linarith
  · rw [hnorm]; linarith
  · rw [norm_zero]
    exact mul_pos two_pos (additiveBChargeRadius_pos d)
  · rw [norm_zero, zero_pow (additiveBDenominator_pos S).ne', zero_mul]
    have : 0 < ‖((θ₀ + 1 : ℝ) : ℂ)‖ := by rw [hnorm]; exact hpos
    positivity

private lemma residualInnerFast_analytic {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ => (additiveBComplexBounded C p.2.1).2.2.1)
      Set.univ := by
  let slot : AdditiveBBoundedPoint S →L[ℂ] ComplexSpace S.left.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count)
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.slow.count)
        (ComplexSpace S.left.count ×
          (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)))).comp
        (ContinuousLinearMap.snd ℂ ℂ
          (ComplexSpace S.slow.count × (ComplexSpace S.left.count ×
            (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))))
  let arg : ℂ × ComplexSpace a × ℂ →L[ℂ] ComplexSpace a :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace a) ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace a × ℂ))
  have hslot : ∀ y : AdditiveBBoundedPoint S, slot y = y.2.2.1 := by
    intro y
    simp [slot, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
  have hfun : (fun p : ℂ × ComplexSpace a × ℂ => (additiveBComplexBounded C p.2.1).2.2.1) =
      fun p => slot (residualInnerBoundedCLM C (arg p)) := by
    ext p
    rw [hslot, show residualInnerBoundedCLM C (arg p) = additiveBComplexBounded C (arg p) from rfl]
    simp [arg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
  rw [hfun]
  exact ((slot.comp (residualInnerBoundedCLM C)).comp arg).analyticOnNhd _

private lemma residualInnerFormalArguments_analytic {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ =>
      residualInnerFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2) Set.univ := by
  let L : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S := residualInnerBoundedCLM C
  have hlin : ∀ ℓ : AdditiveBBoundedPoint S →L[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ =>
        ℓ (additiveBComplexBounded C p.2.1)) Set.univ := by
    intro ℓ
    let arg : ℂ × ComplexSpace a × ℂ →L[ℂ] ComplexSpace a :=
      (ContinuousLinearMap.fst ℂ (ComplexSpace a) ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace a × ℂ))
    have harg : ∀ p, arg p = p.2.1 := by
      intro p
      simp [arg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
    have hfun : (fun p => ℓ (additiveBComplexBounded C p.2.1)) =
        fun p => (ℓ.comp L) (arg p) := by
      ext p
      rw [harg]
      rfl
    rw [hfun]
    exact ((ℓ.comp L).comp arg).analyticOnNhd _
  have hcomp : ∀ i : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)),
      AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ =>
        residualInnerFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2 i) Set.univ := by
    intro i
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left j =>
        simp only [residualInnerFormalArguments, Fin.append_left]
        let ℓ : AdditiveBBoundedPoint S →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj j).comp
            ((ContinuousLinearMap.fst ℂ (ComplexSpace S.slow.count)
              (ComplexSpace S.left.count × (ComplexSpace S.right.count ×
                (ℂ × ComplexSpace S.ordinaryDimension)))).comp
              (ContinuousLinearMap.snd ℂ ℂ
                (ComplexSpace S.slow.count × (ComplexSpace S.left.count ×
                  (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))))
        have hχ : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ =>
            (additiveBComplexBounded C p.2.1).2.1 j) Set.univ := by
          simpa [ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using hlin ℓ
        by_cases hneg : S.slow.exponent j < 0
        · simpa [if_pos hneg, mul_one] using hχ
        · simp only [if_neg hneg]
          exact hχ.mul (analyticOnNhd_fst.pow _)
      | right s =>
        simp only [residualInnerFormalArguments, Fin.append_left, Fin.append_right]
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] using
          hlin (ContinuousLinearMap.fst ℂ ℂ
            (ComplexSpace S.slow.count × (ComplexSpace S.left.count ×
              (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)))))
    | right l =>
      induction l using Fin.addCases with
      | left s =>
        simp only [residualInnerFormalArguments, Fin.append_right, Fin.append_left]
        exact analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
      | right o =>
        simp only [residualInnerFormalArguments, Fin.append_right]
        let ℓ : AdditiveBBoundedPoint S →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj o).comp
            ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
              ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
                (ℂ × ComplexSpace S.ordinaryDimension)).comp
                ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
                  (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))).comp
                  ((ContinuousLinearMap.snd ℂ (ComplexSpace S.slow.count)
                    (ComplexSpace S.left.count × (ComplexSpace S.right.count ×
                      (ℂ × ComplexSpace S.ordinaryDimension)))).comp
                    (ContinuousLinearMap.snd ℂ ℂ
                      (ComplexSpace S.slow.count × (ComplexSpace S.left.count ×
                        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)))))))))
        simpa [ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_snd'] using hlin ℓ
  exact AnalyticOnNhd.pi hcomp

set_option maxHeartbeats 2000000 in
/-- The fixed-right tail at the inner point has a Gevrey expansion in `q⁻¹` whose coefficients, the formal tails of the formal library at the inner formal
arguments, are analytic in `(z, w, u)` on the disc of radius `8 r`.
Proof sketch (as `AdditiveA.innerEntry_formal`). The coefficients `residualInnerFormal` are the formal tails
at the inner formal arguments; the lateral factor `exp (-L(q))^k = q⁻¹^k` (`L(q) = log q` on the principal side,
`AdditiveA.lateral_logarithm_eq_log`); analytic and Gevrey by `A.formal.formal_tail_analytic` and `formal_tail_gevrey`
(`residualInnerPoint_working`: the formal arguments lie in the formal box for `‖z‖ < 8 r`, `‖e‖ < A.formal.fastRadius`). Remainder:
`A.formal.lateral_remainder kind (.right n) 0 0` at the working point (`J ≤ c ‖q‖`, empty word) summed over the tail (`A.formal.actual_tail_sum`,
the summable `M J ν` with `∑ ≤ K^{J+1} J!`): `≤ K^{J+1} J! ‖q‖^{-J} ≤ C e^{-c ‖q‖}` in the window `p ‖q‖ ≤ 2 J ≤ 2 p ‖q‖`, `p ≤ 1/(2 e K)`.
Source: `06-additive.tex:285–316,666–694,773–787`. -/
theorem residualInnerEntry_formal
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
    ∃ g : ℝ, 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ =>
          residualInnerFormal A kind n k p.1 (additiveBComplexBounded C p.2.1) p.2.2)
        (Metric.ball 0 (8 * r) ×ˢ room ×ˢ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A))) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < 8 * r → w ∈ room →
        u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
          ‖residualInnerFormal A kind n k z (additiveBComplexBounded C w) u‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
          u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖residualInnerEntry T θ₀ kind n upper R q z (additiveBComplexBounded C w) u -
                ∑ k ∈ Finset.range J, residualInnerFormal A kind n k z (additiveBComplexBounded C w) u * q⁻¹ ^ k‖ ≤
              constant * Real.exp (-(decay * ‖q‖)) := by
  intro d r θ₀ α₀ room
  have hfast : ∀ w ∈ room, ‖(additiveBComplexBounded C w).2.2.1‖ < A.formal.fastRadius / 8 :=
    fun w hw => residualInnerEntryFormal_fast P hc' hcc C hw
  obtain ⟨Rw, qw, zw, hVw⟩ := residualInnerEntryFormal_witness P Pc upper
  have hmodw := residualInnerEntryFormal_moduli P Pc hVw
  have hbox_all : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < 8 * r → w ∈ room →
      u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
      residualInnerFormalArguments S z (additiveBComplexBounded C w) u ∈
        additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) := by
    intro z w u hz hw hu
    obtain ⟨-, -, -, hlast⟩ := residualInnerPoint_working P hc' hcc Pc C upper Rw
      (residualInnerModulus T θ₀ qw Rw) (residualOuterModulus θ₀ Rw) qw zw w u hVw hw
      hmodw.1 hmodw.2 hu
    exact hlast z hz
  let g : ℝ := max 1 (A.formal.tailConstant kind (AdditiveBTailRequest.right n) 0)
  refine ⟨g, le_max_left _ _, ?_, ?_, ?_⟩
  · intro k
    let domain := Metric.ball (0 : ℂ) (8 * r) ×ˢ room ×ˢ
      Metric.ball (S.stateCenter : ℂ) (residualStateRadius A)
    have hpair : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ =>
        (residualInnerFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2,
          (additiveBComplexBounded C p.2.1).2.2.1)) domain := by
      intro p hp
      exact (residualInnerFormalArguments_analytic C p (Set.mem_univ p)).prod
        (residualInnerFast_analytic C p (Set.mem_univ p))
    refine (A.formal.formal_tail_analytic kind (AdditiveBTailRequest.right n) 0 k).comp hpair ?_
    intro p hp
    refine ⟨hbox_all p.1 p.2.1 p.2.2 ?_ hp.2.1 hp.2.2, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_right] using hp.1
    · have hE8 := hfast p.2.1 hp.2.1
      exact hE8.trans (div_lt_self A.formal.fastRadius_positive (by norm_num))
  · intro k z w u hz hw hu
    let E := (additiveBComplexBounded C w).2.2.1
    let x := residualInnerFormalArguments S z (additiveBComplexBounded C w) u
    have hbox := hbox_all z w u hz hw hu
    have hE8 := hfast w hw
    have hElt : ‖E‖ < A.formal.fastRadius :=
      hE8.trans (div_lt_self A.formal.fastRadius_positive (by norm_num))
    have hEle : ‖E‖ ≤ A.formal.fastRadius := le_of_lt hElt
    have hsum := A.formal.formal_tail_sum kind (AdditiveBTailRequest.right n) 0 k x E hbox hElt
    rw [residualInnerFormal, ← hsum.tsum_eq]
    have hsn : Summable (fun ν : Fin S.left.count → ℕ =>
        ‖additiveBFormalEntry A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ k x *
          fastMonomial E ν‖) := hsum.summable.norm
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    have hpt : ∀ ν : Fin S.left.count → ℕ,
        ‖additiveBFormalEntry A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ k x *
          fastMonomial E ν‖ ≤
        A.formal.formalMajorant kind (AdditiveBTailRequest.right n) 0 k ν *
          A.formal.fastRadius ^ additiveFastDegree ν := by
      intro ν
      rw [norm_mul]
      exact mul_le_mul (A.formal.formal_majorizes kind (AdditiveBTailRequest.right n) 0 k ν x hbox)
        ((residualInnerEntryFormal_monomial E ν).trans
          (pow_le_pow_left₀ (norm_nonneg _) hEle _))
        (norm_nonneg _) (A.formal.formalMajorant_nonnegative _ _ _ _ _)
    have hcmp := A.formal.formal_summable kind (AdditiveBTailRequest.right n) 0 k
    refine (Summable.tsum_le_tsum hpt hsn hcmp).trans ?_
    refine (A.formal.formal_tail_gevrey kind (AdditiveBTailRequest.right n) 0 k).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (A.formal.tailConstant_positive kind (AdditiveBTailRequest.right n) 0).le (le_max_right _ _)
        (k + 1))
      (Nat.cast_nonneg _)
  · obtain ⟨K, c, M, hK, hc, hMnn, hsumM, htsumM, hrem⟩ :=
      A.formal.lateral_remainder kind (AdditiveBTailRequest.right n) 0 0
    have h2K : 0 < 2 * K := by linarith
    refine ⟨min c (1 / (2 * K)), lt_min hc (div_pos one_pos h2K), ?_⟩
    intro proportion hp hple
    have hpc : proportion ≤ c := hple.trans (min_le_left _ _)
    have hpK : K * proportion ≤ 1 / 2 := by
      have h1 : proportion ≤ 1 / (2 * K) := hple.trans (min_le_right _ _)
      rw [le_div_iff₀ h2K] at h1
      nlinarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log 2 * proportion / 2, K, div_pos (mul_pos hl2 hp) two_pos, hK, ?_⟩
    intro R q z w u hV hw hu J hJlo hJhi
    have hθ1 : (1 : ℝ) ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
    have hre_pos : 0 < q.re := by linarith [hV.1.1, hθ1]
    have hqpos : 0 < ‖q‖ := lt_of_lt_of_le hre_pos (Complex.re_le_norm q)
    have hJpos : 1 ≤ J := by
      rcases Nat.eq_zero_or_pos J with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, mul_zero] at hJlo
        nlinarith [mul_pos hp hqpos]
      · exact h0
    have hJc : (J : ℝ) ≤ c * ‖q‖ := hJhi.trans (mul_le_mul_of_nonneg_right hpc (norm_nonneg q))
    have hmod := residualInnerEntryFormal_moduli P Pc hV
    let q₀ : ℝ := residualInnerModulus T θ₀ q R
    let R₀ : ℝ := residualOuterModulus θ₀ R
    obtain ⟨hthr, -, -, h4q⟩ := hmod.1
    let y := additiveBComplexBounded C w
    let slow := residualInnerSlowArguments S q z y u
    let E := y.2.2.1
    let x := residualInnerPoint S q z y u
    obtain ⟨hdec, hwork, hform, hlast⟩ := residualInnerPoint_working P hc' hcc Pc C upper R q₀ R₀
      q z w u hV hw hmod.1 hmod.2 hu
    have hz8 : ‖z‖ < 8 * r := by
      have hrpos : 0 < r := additiveBChargeRadius_pos d
      have hzr : ‖z‖ < 2 * r := hV.2.2.1
      linarith
    have hbox := hlast z hz8
    have hE8 := hfast w hw
    have hElt : ‖E‖ < A.formal.fastRadius :=
      hE8.trans (div_lt_self A.formal.fastRadius_positive (by norm_num))
    have hEle : ‖E‖ ≤ A.formal.fastRadius := le_of_lt hElt
    have hmem := hwork.1
    rw [hdec] at hmem
    have hqdom : q ∈ T.geometry.domain upper q₀ R₀ := by
      simp only [additiveBParameterDomain, Set.mem_setOf_eq, residualInnerPoint] at hmem
      exact hmem.2.1
    have hexp : Complex.exp (-T.geometry.logarithm upper q₀ R₀ q) = q⁻¹ := by
      rw [Complex.exp_neg, T.geometry.exponential upper q₀ R₀ q hthr h4q hqdom]
    have hpartial : ∀ ν : Fin S.left.count → ℕ,
        additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J upper q₀ R₀ x =
          ∑ j ∈ Finset.range J, q⁻¹ ^ j * additiveBFormalEntry A.formal.coefficient
            ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ j (residualInnerFormalArguments S z y u) := by
      intro ν
      unfold additiveBSlowPartial
      rw [hform]
      have hxq : x.1.2.1 = q := by simp [x, residualInnerPoint]
      rw [hxq, hexp]
    have hForm : ∀ j : ℕ, HasSum (fun ν : Fin S.left.count → ℕ =>
        additiveBFormalEntry A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ j
          (residualInnerFormalArguments S z y u) * fastMonomial E ν)
        (residualInnerFormal A kind n j z y u) := by
      intro j
      have h := A.formal.formal_tail_sum kind (AdditiveBTailRequest.right n) 0 j
        (residualInnerFormalArguments S z y u) E hbox hElt
      simpa [residualInnerFormal, E, AdditiveBTailRequest.dimension] using h
    have hOne : ∀ j ∈ Finset.range J, HasSum (fun ν : Fin S.left.count → ℕ =>
        q⁻¹ ^ j * (additiveBFormalEntry A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ j
          (residualInnerFormalArguments S z y u) * fastMonomial E ν))
        (residualInnerFormal A kind n j z y u * q⁻¹ ^ j) := by
      intro j _hj
      convert (hForm j).mul_left (q⁻¹ ^ j) using 1
      ring
    have hSum := hasSum_sum hOne
    have hPart : HasSum (fun ν : Fin S.left.count → ℕ =>
        additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J upper q₀ R₀ x *
          fastMonomial E ν)
        (∑ k ∈ Finset.range J, residualInnerFormal A kind n k z y u * q⁻¹ ^ k) := by
      convert hSum using 1
      · ext ν
        rw [hpartial ν, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _hj
        ring
    have hAct : HasSum (fun ν : Fin S.left.count → ℕ =>
        T.entry ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ upper q₀ R₀ x * fastMonomial E ν)
        (residualInnerEntry T θ₀ kind n upper R q z y u) := by
      have h0 := A.formal.actual_tail_sum kind (AdditiveBTailRequest.right n) 0 upper q₀ R₀ (q / 2) q slow E
        hthr h4q hwork hElt
      rw [hdec] at h0
      have hval : (AdditiveBTailRequest.right n).actual T kind 0 upper q₀ R₀ x E =
          residualInnerEntry T θ₀ kind n upper R q z y u := by
        simp only [AdditiveBTailRequest.actual, iteratedDeriv_zero, residualInnerEntry]
        rw [Prod.mk.eta]
      rw [hval] at h0
      exact h0
    have hDiff := hAct.sub hPart
    have hrepr : residualInnerEntry T θ₀ kind n upper R q z y u -
        ∑ k ∈ Finset.range J, residualInnerFormal A kind n k z y u * q⁻¹ ^ k =
        ∑' ν : Fin S.left.count → ℕ, (T.entry ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ upper q₀ R₀ x -
          additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J upper q₀ R₀ x) *
          fastMonomial E ν := by
      rw [← hDiff.tsum_eq]
      refine tsum_congr fun ν => ?_
      ring
    have hterm : ∀ ν : Fin S.left.count → ℕ,
        ‖(T.entry ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ upper q₀ R₀ x -
          additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J upper q₀ R₀ x) *
          fastMonomial E ν‖ ≤
        (‖q‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν) := by
      intro ν
      have hword : ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))).length ≤ 0 := by
        simp
      have hjet := hrem upper q₀ R₀ (q / 2) q slow
        ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) J ν
        hthr h4q hword hJpos hJc hwork
      have hjet1 : ‖T.entry ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ upper q₀ R₀ x -
          additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J upper q₀ R₀ x‖ ≤
          M J ν * (‖q‖ ^ J)⁻¹ := by
        have hjet' := hjet
        simp only [complexProfileJet, slow, y] at hjet'
        have hw0 : ((radialJetWeight S.slow
            ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) : ℚ) : ℝ) = 0 := by
          simp [radialJetWeight]
        rw [hw0, zero_sub] at hjet'
        have hrpow : Real.rpow ‖q‖ (-(J : ℝ)) = (‖q‖ ^ J)⁻¹ :=
          (Real.rpow_neg (norm_nonneg q) (J : ℝ)).trans
            (congrArg (fun t => t⁻¹) (Real.rpow_natCast ‖q‖ J))
        rw [hrpow, hdec] at hjet'
        simpa [x, y] using hjet'
      rw [norm_mul]
      calc ‖T.entry ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ upper q₀ R₀ x -
            additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J upper q₀ R₀ x‖ *
          ‖fastMonomial E ν‖
          ≤ (M J ν * (‖q‖ ^ J)⁻¹) * ‖fastMonomial E ν‖ :=
            mul_le_mul_of_nonneg_right hjet1 (norm_nonneg _)
        _ ≤ (M J ν * (‖q‖ ^ J)⁻¹) * A.formal.fastRadius ^ additiveFastDegree ν :=
            mul_le_mul_of_nonneg_left
              ((residualInnerEntryFormal_monomial E ν).trans
                (pow_le_pow_left₀ (norm_nonneg _) hEle _))
              (mul_nonneg (hMnn J ν) (inv_nonneg.mpr (pow_nonneg (norm_nonneg q) _)))
        _ = (‖q‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν) := by
            rw [mul_assoc, mul_left_comm]
    have hcmpSum : Summable (fun ν : Fin S.left.count → ℕ =>
        (‖q‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν)) :=
      (hsumM J).mul_left _
    have hpull : ∑' ν : Fin S.left.count → ℕ,
        (‖q‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν) =
        (‖q‖ ^ J)⁻¹ * ∑' ν : Fin S.left.count → ℕ,
          M J ν * A.formal.fastRadius ^ additiveFastDegree ν := tsum_mul_left
    have hnonneg : 0 ≤ (‖q‖ ^ J)⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg q) _)
    calc ‖residualInnerEntry T θ₀ kind n upper R q z y u -
          ∑ k ∈ Finset.range J, residualInnerFormal A kind n k z y u * q⁻¹ ^ k‖
        = ‖∑' ν : Fin S.left.count → ℕ, (T.entry ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ upper q₀ R₀ x -
            additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.right n).index ν, 0⟩ J
              upper q₀ R₀ x) * fastMonomial E ν‖ := by rw [hrepr]
      _ ≤ ∑' ν : Fin S.left.count → ℕ,
          (‖q‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν) :=
        tsum_of_norm_bounded hcmpSum.hasSum hterm
      _ = (‖q‖ ^ J)⁻¹ * ∑' ν : Fin S.left.count → ℕ,
          M J ν * A.formal.fastRadius ^ additiveFastDegree ν := hpull
      _ ≤ (‖q‖ ^ J)⁻¹ * (K ^ (J + 1) * (J.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (htsumM J) hnonneg
      _ = K ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹ := by rw [mul_comm]
      _ ≤ K * Real.exp (-(Real.log 2 * proportion / 2 * ‖q‖)) :=
        residualInnerEntryFormal_tail hK hp hpK hqpos hJlo hJhi

end Hilbert16.AdditiveB
