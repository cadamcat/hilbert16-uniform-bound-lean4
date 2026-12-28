import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.GeomProfileCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualAnchorWide
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Analyticity of the residual tails at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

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

private lemma additiveBComplexBounded_analytic {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (additiveBComplexBounded C) Set.univ := by
  classical
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := additiveBComplexBounded_add C
      map_smul' := additiveBComplexBounded_smul C }
  let L : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  change AnalyticOnNhd ℂ B Set.univ
  exact L.analyticOnNhd _

private lemma isOpen_additiveBBoundedBox (S : AdditiveBSpec) (r σ ρ : ℝ) :
    IsOpen (additiveBBoundedBox S r σ ρ) := by
  have h1 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have h4 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      continuous_const
  have h5 : IsOpen {y : AdditiveBBoundedPoint S |
      ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < σ} :=
    isOpen_lt
      (continuous_norm.comp
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))).sub continuous_const))
      continuous_const
  have h6 : IsOpen {y : AdditiveBBoundedPoint S |
      ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt
      (continuous_norm.comp
        ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))).sub continuous_const))
      continuous_const
  simp only [additiveBBoundedBox, Set.ofPred_and]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma isOpen_additiveBChargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (r σ ρ : ℝ) : IsOpen (additiveBChargeRoom C r σ ρ) := by
  rw [additiveBChargeRoom]
  exact (isOpen_additiveBBoundedBox S r σ ρ).preimage (additiveBComplexBounded_analytic C).continuous

private lemma isOpen_additiveInnerRoom (threshold angle : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom threshold angle upper) := by
  have h1 : IsOpen {q : ℂ | threshold < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(angle * q.re) < (if upper then q.im else -q.im)} := by
    cases upper
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  exact h1.inter h2

private lemma residualStateRadius_lt {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (A : AdditiveBSlowCoefficientLibrary T) :
    residualStateRadius A < T.stateRadius := by
  unfold residualStateRadius
  have h := A.formal.ordinaryRoom
  rw [lt_min_iff] at h
  linarith [A.formal.ordinaryRadius_positive]

private lemma residualFast_lt {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (A : AdditiveBSlowCoefficientLibrary T) :
    A.formal.fastRadius / 8 < T.fastRadius := by
  linarith [A.formal.fastRoom, A.formal.fastRadius_positive]

/-- On the inner domain the midpoint modulus is admissible, and the outer modulus is at most twice the anchor or four
times the inner endpoint. -/
private lemma residualInnerModulus_admissible {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {θ₀ : ℝ} (hθ : T.geometry.threshold < θ₀)
    (R : ℝ) {q : ℂ} (hθre : θ₀ < q.re) (hq_R : ‖q‖ < 2 * R) :
    ResidualInnerAdmissible T q (residualInnerModulus T θ₀ q R) (residualOuterModulus θ₀ R) ∧
      (residualOuterModulus θ₀ R ≤ 2 * R ∨ residualOuterModulus θ₀ R ≤ 4 * ‖q‖) := by
  set R₀ := residualOuterModulus θ₀ R
  set q₀ := residualInnerModulus T θ₀ q R
  have hq_norm : θ₀ < ‖q‖ :=
    lt_of_lt_of_le hθre ((le_abs_self q.re).trans (Complex.abs_re_le_norm q))
  have hq_pos : 0 < ‖q‖ := by linarith [T.geometry.threshold_large, hθ]
  have hthr_q : T.geometry.threshold < ‖q‖ := by linarith
  have h4q : ‖q‖ / 4 < ‖q‖ := by linarith
  have hq_R₀ : ‖q‖ < R₀ := by
    dsimp [R₀, residualOuterModulus]
    exact lt_of_lt_of_le hq_R (le_max_left (2 * R) (4 * θ₀))
  have hθ_R₀ : θ₀ ≤ R₀ / 4 := by
    dsimp [R₀, residualOuterModulus]
    have h4θ : 4 * θ₀ ≤ max (2 * R) (4 * θ₀) := le_max_right (2 * R) (4 * θ₀)
    linarith
  have hthr_R₀ : T.geometry.threshold < R₀ / 4 := by linarith
  have h4_R₀ : ‖q‖ / 4 < R₀ / 4 := by linarith
  have hab : max T.geometry.threshold (‖q‖ / 4) < min ‖q‖ (R₀ / 4) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hthr_q, hthr_R₀⟩, ⟨h4q, h4_R₀⟩⟩
  have hadm : ResidualInnerAdmissible T q q₀ R₀ := by
    dsimp [ResidualInnerAdmissible, q₀, residualInnerModulus]
    refine ⟨by linarith [hab, le_max_left T.geometry.threshold (‖q‖ / 4)],
      by linarith [hab, le_max_right T.geometry.threshold (‖q‖ / 4)],
      by linarith [hab, min_le_left ‖q‖ (R₀ / 4)],
      by linarith [hab, min_le_right ‖q‖ (R₀ / 4)]⟩
  have hcase : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖ := by
    dsimp [R₀, residualOuterModulus]
    by_cases h : 4 * θ₀ ≤ 2 * R
    · left
      rw [max_eq_left h]
    · right
      have h' : 2 * R ≤ 4 * θ₀ := by linarith
      rw [max_eq_right h']
      linarith
  exact ⟨hadm, hcase⟩

set_option maxHeartbeats 2000000 in
private lemma residualInnerPoint_analytic {S : AdditiveBSpec} {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) {p₀ : ℂ × ℂ × ComplexSpace a × ℂ} (hqre : 0 < p₀.1.re) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      residualInnerPoint S p.1 p.2.1 (additiveBComplexBounded C p.2.2.1) p.2.2.2) p₀ ∧
    AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      (additiveBComplexBounded C p.2.2.1).2.2.1) p₀ := by
  have hY : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      additiveBComplexBounded C p.2.2.1) p₀ :=
    ((additiveBComplexBounded_analytic C) _ (Set.mem_univ _)).comp
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
  have hY1 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      (additiveBComplexBounded C p.2.2.1).1) p₀ :=
    analyticAt_fst.comp hY
  have hY21 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      (additiveBComplexBounded C p.2.2.1).2.1) p₀ :=
    analyticAt_fst.comp (analyticAt_snd.comp hY)
  have hY221 : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      (additiveBComplexBounded C p.2.2.1).2.2.1) p₀ :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hY))
  have hYord : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      (additiveBComplexBounded C p.2.2.1).2.2.2.2.2) p₀ :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp hY))))
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ => p.1) p₀ := analyticAt_fst
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ => p.2.1) p₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hu : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ => p.2.2.2) p₀ :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hslit : p₀.1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hqre)
  have hlog : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ => Complex.log p.1) p₀ :=
    hq.clog hslit
  have h_amp : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      residualInnerAmplitudes S p.1 p.2.1 (additiveBComplexBounded C p.2.2.1)) p₀ := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun k => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun c => ?_) k
      · simp only [residualInnerAmplitudes, Fin.append_left]
        have hχj : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
            (additiveBComplexBounded C p.2.2.1).2.1 j) p₀ :=
          ((ContinuousLinearMap.proj (R := ℂ) j :
            ComplexSpace S.slow.count →L[ℂ] ℂ).analyticAt _).comp hY21
        by_cases he : S.slow.exponent j < 0
        · simp only [he, ↓reduceIte]
          exact hχj.mul analyticAt_const
        · simp only [he, ↓reduceIte]
          have hc : AnalyticAt ℂ (fun _ : ℂ × ℂ × ComplexSpace a × ℂ =>
              -((S.slow.exponent j : ℚ) : ℂ)) p₀ := analyticAt_const
          have hexp : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log p.1)) p₀ :=
            analyticAt_cexp.comp (hc.mul hlog)
          exact hχj.mul ((hz.pow (residualPositivePower S j)).mul hexp)
      · fin_cases c
        simp only [residualInnerAmplitudes, Fin.append_left, Fin.append_right]
        exact analyticAt_const.mul hY1
    · simp only [residualInnerAmplitudes, Fin.append_right]
      exact ((ContinuousLinearMap.proj (R := ℂ) l :
        ComplexSpace S.ordinaryDimension →L[ℂ] ℂ).analyticAt _).comp hYord
  have hpt : AnalyticAt ℂ (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
      residualInnerPoint S p.1 p.2.1 (additiveBComplexBounded C p.2.2.1) p.2.2.2) p₀ :=
    ((hq.div_const (c := 2)).prod (hq.prod h_amp)).prod hu
  exact ⟨hpt, hY221⟩

/-- At one inner point the fixed-right tail does not depend on which admissible inner modulus is frozen. -/
private lemma residualInnerTail_moduli_eq_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (kind : Bool) (n : Fin S.right.count → ℕ)
    (upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : T.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂)
    {q z : ℂ} {y : AdditiveBBoundedPoint S} {u : ℂ}
    (hmem₁ : residualInnerPoint S q z y u ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₁ R₀)
    (hmem₂ : residualInnerPoint S q z y u ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₂ R₀)
    (hre : 0 < (q / 2).re) (hE : ‖y.2.2.1‖ < T.fastRadius) :
    T.rightTail kind n upper q₁ R₀ (residualInnerPoint S q z y u) y.2.2.1 =
      T.rightTail kind n upper q₂ R₀ (residualInnerPoint S q z y u) y.2.2.1 := by
  have hx₁ := hmem₁
  have hx₂ := hmem₂
  simp only [additiveBParameterDomain, Set.mem_ofPred_eq, residualInnerPoint] at hmem₁ hmem₂
  set a := residualInnerAmplitudes S q z y
  obtain ⟨hclock₁, -, hbox₁, hu₁⟩ := hmem₁
  obtain ⟨hclock₂, hend₂, hbox₂, -⟩ := hmem₂
  have hprof := geometryProfiles_congr T.geometry S.slow upper h₁ h₁R h₂ h₂R hq
    (z₁ := q / 2) (z₂ := q / 2) (a₁ := a) (a₂ := a)
    hclock₁ hclock₂ hre hre (fun _ _ => rfl) (fun _ _ => rfl)
  have hord : ∀ i : Fin S.ordinaryDimension,
      a (Fin.natAdd (S.slow.count + 1) i) = a (Fin.natAdd (S.slow.count + 1) i) := fun _ => rfl
  have hcoeff := residual_moduli_congr T upper h₁ h₁R h₂ h₂R hq
    hclock₁ hclock₂ hbox₁ hbox₂ hprof hord
  have hterm : ∀ m : Fin S.left.count → ℕ,
      (if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)
        else T.driftCoefficient upper q₁ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)) =
      (if kind then T.transformCoefficient upper q₂ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)
        else T.driftCoefficient upper q₂ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)) := by
    intro m
    have hμ := hcoeff (Fin.append m n) hu₁ q hend₂
    cases kind with
    | false => exact hμ.2
    | true => exact hμ.1
  have hs₁ := T.right_tail_sum kind n upper q₁ R₀ (residualInnerPoint S q z y u) y.2.2.1
    h₁ h₁R hx₁ hE
  have hs₂ := T.right_tail_sum kind n upper q₂ R₀ (residualInnerPoint S q z y u) y.2.2.1
    h₂ h₂R hx₂ hE
  have hfun : (fun m =>
      (if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)
        else T.driftCoefficient upper q₁ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)) * fastMonomial y.2.2.1 m) =
      (fun m =>
      (if kind then T.transformCoefficient upper q₂ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)
        else T.driftCoefficient upper q₂ R₀ (Fin.append m n)
          (residualInnerPoint S q z y u)) * fastMonomial y.2.2.1 m) := by
    funext m
    rw [hterm m]
  rw [hfun] at hs₁
  exact hs₁.unique hs₂

private lemma residualInnerTail_moduli_eq {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (kind : Bool) (n : Fin S.right.count → ℕ)
    (upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : T.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀)
    {q z : ℂ} {y : AdditiveBBoundedPoint S} {u : ℂ}
    (hmem₁ : residualInnerPoint S q z y u ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₁ R₀)
    (hmem₂ : residualInnerPoint S q z y u ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₂ R₀)
    (hre : 0 < (q / 2).re) (hE : ‖y.2.2.1‖ < T.fastRadius) :
    T.rightTail kind n upper q₁ R₀ (residualInnerPoint S q z y u) y.2.2.1 =
      T.rightTail kind n upper q₂ R₀ (residualInnerPoint S q z y u) y.2.2.1 := by
  rcases le_total q₁ q₂ with hq | hq
  · exact residualInnerTail_moduli_eq_le T kind n upper h₁ h₁R h₂ h₂R hq hmem₁ hmem₂ hre hE
  · exact (residualInnerTail_moduli_eq_le T kind n upper h₂ h₂R h₁ h₁R hq hmem₂ hmem₁ hre hE).symm

/-- For each anchor `R`, the fixed-right tail at the inner point is analytic in `(q, z, w, u)` on the domain of the inner families.
Proof sketch (as `AdditiveA.innerEntry_analytic`). The inner modulus `residualInnerModulus T q R` depends on `‖q‖`, but near each
point of the domain the value does not depend on the admissible inner modulus (`residual_moduli_congr`: same clock, same amplitudes; summed
over the tail, `T.right_tail_sum`), so locally it equals the tail at a fixed admissible `q₀` (an open condition in `q`); there it is the
composition of `T.right_tail_analytic` (point in the parameter domain, `‖e‖ < T.fastRadius`: `residualInnerPoint_mem`) with the analytic map
`(q, z, w, u) ↦ (residualInnerPoint S q z (additiveBComplexBounded C w) u, e)` (`Complex.log` on `re > 0`, powers, the `ℂ`-linear
`additiveBComplexBounded C`). Source: `06-additive.tex:365–415,1160–1166`. -/
theorem residualInnerEntry_analytic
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
    ∀ R : ℝ, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a × ℂ => residualInnerEntry T θ₀ kind n upper R p.1 p.2.1 (additiveBComplexBounded C p.2.2.1) p.2.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧ p.2.2.1 ∈ room ∧
          ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧ p.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A)} := by
  intro d r θ₀ α₀ room R p₀ hp0
  dsimp at hp0
  obtain ⟨hq_room, hq_R, hz_r, hw_room, hcap, hu_ball⟩ := hp0
  have hθT : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (le_max_right (3 : ℝ) Pc.threshold))
  have hqre_pos : 0 < p₀.1.re := by
    have h3 : (3 : ℝ) ≤ θ₀ := by
      change (3 : ℝ) ≤ additiveBChargeTheta0 Pc
      rw [additiveBChargeTheta0]
      exact le_max_left _ _
    linarith [hq_room.1]
  set R₀ := residualOuterModulus θ₀ R
  set q₀ := residualInnerModulus T θ₀ p₀.1 R
  obtain ⟨hadm0, hR0_0⟩ := residualInnerModulus_admissible T hθT R hq_room.1 hq_R
  have hq0_th : T.geometry.threshold < q₀ := hadm0.1
  have hq0_low : ‖p₀.1‖ / 4 < q₀ := hadm0.2.1
  have hq0_high : q₀ < ‖p₀.1‖ := hadm0.2.2.1
  have hq0_R₀ : 4 * q₀ < R₀ := hadm0.2.2.2
  have hstate := residualStateRadius_lt A
  have hfast := residualFast_lt A
  have hu0 : ‖p₀.2.2.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    have hball : ‖p₀.2.2.2 - (S.stateCenter : ℂ)‖ < residualStateRadius A := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
    exact hball.trans hstate
  have hvalid0 : InnerValid θ₀ α₀ upper d r R p₀.1 p₀.2.1 := ⟨hq_room, hq_R, hz_r, hcap⟩
  have hmem0 := residualInnerPoint_mem P hc' hcc Pc C upper R q₀ R₀
    p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 hvalid0 hw_room hadm0 hR0_0 hu0
  have hE0 : ‖(additiveBComplexBounded C p₀.2.2.1).2.2.1‖ < T.fastRadius :=
    lt_trans hmem0.2.2.2.2 hfast
  have hpt := residualInnerPoint_analytic C hqre_pos
  set tail : AdditiveBPoint S × ComplexSpace S.left.count → ℂ :=
    fun y => T.rightTail kind n upper q₀ R₀ y.1 y.2
  set φ : ℂ × ℂ × ComplexSpace a × ℂ → AdditiveBPoint S × ComplexSpace S.left.count :=
    fun p => (residualInnerPoint S p.1 p.2.1 (additiveBComplexBounded C p.2.2.1) p.2.2.2,
      (additiveBComplexBounded C p.2.2.1).2.2.1)
  have hφ : AnalyticAt ℂ φ p₀ := hpt.1.prod hpt.2
  have hφmem : φ p₀ ∈ {y | y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper q₀ R₀ ∧ ‖y.2‖ < T.fastRadius} :=
    ⟨hmem0.1, hE0⟩
  have htail : AnalyticAt ℂ tail (φ p₀) :=
    T.right_tail_analytic kind n upper q₀ R₀ hq0_th hq0_R₀ (φ p₀) hφmem
  have hg : AnalyticAt ℂ (tail ∘ φ) p₀ := htail.comp hφ
  set V := {p : ℂ × ℂ × ComplexSpace a × ℂ |
    p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧
    ‖p.1‖ < 2 * R ∧
    ‖p.2.1‖ < 2 * r ∧
    p.2.2.1 ∈ room ∧
    ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
    p.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) ∧
    ‖p.1‖ / 4 < q₀ ∧
    q₀ < ‖p.1‖}
  have hV1 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | p.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
    (isOpen_additiveInnerRoom θ₀ α₀ upper).preimage continuous_fst
  have hV2 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.1‖ < 2 * R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hV3 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.2.1‖ < 2 * r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have hV4 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | p.2.2.1 ∈ room} :=
    (isOpen_additiveBChargeRoom C _ _ _).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hV5 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
    isOpen_lt
      (((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow d).mul continuous_const)
      (continuous_const.mul (continuous_norm.comp continuous_fst))
  have hV6 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ |
      p.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A)} :=
    Metric.isOpen_ball.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hV7 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.1‖ / 4 < q₀} :=
    isOpen_lt ((continuous_norm.comp continuous_fst).div_const 4) continuous_const
  have hV8 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | q₀ < ‖p.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have hV_open : IsOpen V := by
    simp only [V, Set.ofPred_and]
    exact hV1.inter (hV2.inter (hV3.inter (hV4.inter (hV5.inter (hV6.inter (hV7.inter hV8))))))
  have hp0_V : p₀ ∈ V := ⟨hq_room, hq_R, hz_r, hw_room, hcap, hu_ball, hq0_low, hq0_high⟩
  have h_eventually : Filter.EventuallyEq (nhds p₀)
      (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
        residualInnerEntry T θ₀ kind n upper R p.1 p.2.1
          (additiveBComplexBounded C p.2.2.1) p.2.2.2) (tail ∘ φ) := by
    filter_upwards [hV_open.eventually_mem hp0_V]
    intro p hp
    obtain ⟨hq_room_p, hq_R_p, hz_r_p, hw_room_p, hcap_p, hu_ball_p, hq0_low_p, hq0_high_p⟩ := hp
    have hvalid_p : InnerValid θ₀ α₀ upper d r R p.1 p.2.1 :=
      ⟨hq_room_p, hq_R_p, hz_r_p, hcap_p⟩
    have hadm_p := residualInnerModulus_admissible T hθT R hq_room_p.1 hq_R_p
    have hadm_q0 : ResidualInnerAdmissible T p.1 q₀ R₀ :=
      ⟨hq0_th, hq0_low_p, hq0_high_p, hq0_R₀⟩
    have hu_p : ‖p.2.2.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      have hball : ‖p.2.2.2 - (S.stateCenter : ℂ)‖ < residualStateRadius A := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu_ball_p
      exact hball.trans hstate
    have hmem1 := residualInnerPoint_mem P hc' hcc Pc C upper R
      (residualInnerModulus T θ₀ p.1 R) R₀ p.1 p.2.1 p.2.2.1 p.2.2.2
      hvalid_p hw_room_p hadm_p.1 hadm_p.2 hu_p
    have hmem2 := residualInnerPoint_mem P hc' hcc Pc C upper R
      q₀ R₀ p.1 p.2.1 p.2.2.1 p.2.2.2 hvalid_p hw_room_p hadm_q0 hadm_p.2 hu_p
    have hE : ‖(additiveBComplexBounded C p.2.2.1).2.2.1‖ < T.fastRadius :=
      lt_trans hmem1.2.2.2.2 hfast
    have heq := residualInnerTail_moduli_eq T kind n upper hadm_p.1.1 hadm_p.1.2.2.2
      hq0_th hq0_R₀ hmem1.1 hmem2.1 hmem1.2.2.1 hE
    dsimp [residualInnerEntry, tail, φ]
    exact heq
  exact hg.congr h_eventually.symm

end Hilbert16.AdditiveB
