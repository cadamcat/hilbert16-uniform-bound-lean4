import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FiberInverse
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerFormalArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointWorking
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner expansion of the inner entries -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Tail bound of the optimal truncation: for `p ‖q‖/2 ≤ J ≤ p ‖q‖`, the term `K^(J+1) J! ‖q‖^{-J}` is at most
`K exp(-(log 2) p ‖q‖ / 2)` when `K p ≤ 1/2`. -/
private lemma innerEntryFormal_tail {K p q : ℝ} (hK : 0 < K) (hp : 0 < p) (hKp : K * p ≤ 1 / 2)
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

/-- The inner modulus of an inner clock is admissible for every outer modulus at least `2 R`, and the outer modulus
is comparable to the clock. -/
private lemma innerEntryFormal_admissible {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {θ₀ : ℝ} (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (R : ℝ) {q : ℂ}
    (hqre : θ₀ < q.re) (hqR : ‖q‖ < 2 * R) :
    InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) ∧
      (innerOuterModulus L R ≤ 2 * R ∨ innerOuterModulus L R ≤ 4 * ‖q‖) := by
  have hθL : L.geometry.threshold + 2 ≤ θ₀ := by
    linarith [le_max_right (1 : ℝ) L.geometry.threshold]
  have hth1 : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hq_norm : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hLq : L.geometry.threshold < ‖q‖ := by linarith
  have h4q : ‖q‖ / 4 < ‖q‖ := by linarith
  have hR₀ : ‖q‖ < innerOuterModulus L R := lt_of_lt_of_le hqR (le_max_left _ _)
  have hR₀' : 4 * L.geometry.threshold + 8 ≤ innerOuterModulus L R := le_max_right _ _
  have hL_R₀ : L.geometry.threshold < innerOuterModulus L R / 4 := by linarith
  have h4_R₀ : ‖q‖ / 4 < innerOuterModulus L R / 4 := by linarith
  have hab : max L.geometry.threshold (‖q‖ / 4) < min ‖q‖ (innerOuterModulus L R / 4) :=
    max_lt (lt_min hLq hL_R₀) (lt_min h4q h4_R₀)
  refine ⟨?_, ?_⟩
  · unfold InnerAdmissible innerModulus
    have hA := le_max_left L.geometry.threshold (‖q‖ / 4)
    have hB := le_max_right L.geometry.threshold (‖q‖ / 4)
    have hC := min_le_left ‖q‖ (innerOuterModulus L R / 4)
    have hD := min_le_right ‖q‖ (innerOuterModulus L R / 4)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · unfold innerOuterModulus
    rcases le_total (4 * L.geometry.threshold + 8) (2 * R) with h | h
    · exact Or.inl (max_le le_rfl h)
    · exact Or.inr (max_le (by linarith) (by linarith))

/-- The inner entries have an optimal expansion in `q⁻¹` whose coefficients are analytic in the profile ratio and the bounded
arguments on a polydisc of radius above `4 r`.
Inputs: `innerPoint_working` (working point and formal arguments at the inner point) and
`innerFormalArguments_room`; `exists_fiberInverse_formal`.
Proof sketch: at the inner point the lateral formal arguments are `innerFormalArguments S z y` (`lateral_logarithm_eq_log` at `q`
and `q/2`, `log q - log (q/2) = log 2`), analytic in `(z, w)` and in the room of the formal coefficients for `‖z‖ < 8 r`
(core fraction, as in `outerArguments_analytic`). Coefficients: inverse: `V k (innerFormalArguments S z y) y.2.2.1` with `V` from
`exists_fiberInverse_formal`; fiber coefficient `m`: `m = 0` `A.formal.coefficient .graph k`, `m = 1` `if k = 0 then 1 else 0`,
`m ≥ 2` `A.formal.coefficient (.fiber m _) k` at `innerFormalArguments`; `formalRadius := 8 r`. Remainder: the inner point is a
working point at the inner moduli (`innerPoint_mem`; the padding ball as in `slopeSegment_geometry`), `exp (-log_L q) = q⁻¹`,
so `exists_fiberInverse_formal` (resp. `A.formal.lateral_remainder`, empty word) gives `K^{J+1} J! ‖q‖^{-J}` for
`1 ≤ J ≤ c ‖q‖`; in the window `J ≤ p ‖q‖`, `p ≤ min (c, 1/(2K))`, this is `≤ K 2^{-J} ≤ K e^{-(log 2) p ‖q‖ / 2}`; for `J = 0`
(`‖q‖ < 2/p`) the bound holds with a large constant (`innerEntry_bound`). Source: `06-additive.tex:285–294,773–779`. -/
theorem innerEntry_formal {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (inv : Bool) (m : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ), 4 * r < formalRadius ∧ 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
        (Metric.ball 0 formalRadius ×ˢ room)) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
        ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w) - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  intro d r room
  have hr : 0 < r := additiveAChargeRadius_pos d
  have hθ3 : (3 : ℝ) ≤ θ₀ := by linarith [le_max_left (1 : ℝ) L.geometry.threshold]
  have hc_le : c' ≤ 1 / 2000 := by
    have hX : (1 : ℝ) ≤ (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) * (1 + additiveARoomExponentBound (additiveARoomData S))) := by
      apply one_le_pow₀
      unfold additiveAChargeRadius
      have : (0 : ℝ) ≤ (additiveARoomDenominator (additiveARoomData S) : ℝ) := Nat.cast_nonneg _
      linarith
    have hfr : 0 ≤ additiveAChargeFraction (additiveARoomData S) := (passageFraction_pos _).le
    have hfr1 : additiveAChargeFraction (additiveARoomData S) ≤ 1 / 2000 := min_le_left _ _
    calc c' ≤ additiveAChargeCoreFraction (additiveARoomData S) := hcc
      _ ≤ additiveAChargeFraction (additiveARoomData S) := div_le_self hfr hX
      _ ≤ 1 / 2000 := hfr1
  -- the state coordinate of the room is below a quarter of the fiber radius
  have hv4 : ∀ w ∈ room, ‖(additiveAComplexBoundedCLM C w).2.2.1‖ < A.formal.fiberRadius / 4 := by
    intro w hw
    have hb : ‖(additiveAComplexBoundedCLM C w).2.2.1‖ <
        7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) := hw.1.2.2.1
    have hfr := A.formal.fiberRadius_positive
    have hm : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ A.formal.fiberRadius :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h1 : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
        1 / 2000 * A.formal.fiberRadius :=
      (mul_le_mul_of_nonneg_left hm hc'.le).trans (mul_le_mul_of_nonneg_right hc_le hfr.le)
    linarith
  have hmono : ∀ X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension),
      X ∈ formalSlowRoom S (A.formal.profileRadius / 4) (A.formal.parameterRadius / 4) →
        X ∈ formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius := by
    intro X hX
    obtain ⟨h1, h2⟩ := hX
    exact ⟨by linarith [A.formal.profileRadius_positive], by linarith [A.formal.parameterRadius_positive]⟩
  have hXroom : ∀ (z : ℂ) (w : ComplexSpace a), ‖z‖ < 8 * r → w ∈ room →
      innerFormalArguments S z (additiveAComplexBoundedCLM C w) ∈
        formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius := by
    intro z w hz hw
    exact hmono _ ((innerFormalArguments_room P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper).2 z w hz hw)
  obtain ⟨V, G, hG1, hVan, hVbd, -, K₁, c₁, hK₁, hc₁, hinvexp⟩ := exists_fiberInverse_formal L A
  -- the final assembly from a family of formal coefficients and a remainder bound
  have assemble : ∀ (F : ℕ → ℂ → ComplexSpace a → ℂ) (g : ℝ), 1 ≤ g →
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => F k p.1 p.2) (Metric.ball 0 (8 * r) ×ˢ room)) →
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < 8 * r → w ∈ room → ‖F k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) →
      (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z →
          w ∈ room → ∀ J : ℕ, 1 ≤ J → (J : ℝ) ≤ c * ‖q‖ →
          ‖innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w) - ∑ k ∈ Finset.range J, F k z w * q⁻¹ ^ k‖ ≤
            K ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹) →
      ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ), 4 * r < formalRadius ∧ 1 ≤ g ∧
        (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
          (Metric.ball 0 formalRadius ×ˢ room)) ∧
        (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
          ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
        ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
          ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
            ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
            ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
              ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
                ‖innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w) -
                    ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
                  constant * Real.exp (-(decay * ‖q‖)) := by
    intro F g hg1 hFan hFbd ⟨K, c, hK, hc, hexp⟩
    have h2K : 0 < 2 * K := by linarith
    refine ⟨F, 8 * r, g, by linarith, hg1, hFan, hFbd, min c (1 / (2 * K)), lt_min hc (div_pos one_pos h2K), ?_⟩
    intro p hp hple
    have hpc : p ≤ c := hple.trans (min_le_left _ _)
    have hpK : K * p ≤ 1 / 2 := by
      have h1 : p ≤ 1 / (2 * K) := hple.trans (min_le_right _ _)
      rw [le_div_iff₀ h2K] at h1
      nlinarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log 2 * p / 2, K, div_pos (mul_pos hl2 hp) two_pos, hK, ?_⟩
    intro R q z w hV hw J hJ1 hJ2
    have hre_pos : 0 < q.re := by linarith [hV.1.1]
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le hre_pos (Complex.re_le_norm q)
    have hJpos : 1 ≤ J := by
      rcases Nat.eq_zero_or_pos J with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, mul_zero] at hJ1
        nlinarith [mul_pos hp hq_pos]
      · exact h0
    have hJc : (J : ℝ) ≤ c * ‖q‖ := hJ2.trans (mul_le_mul_of_nonneg_right hpc (norm_nonneg q))
    exact (hexp R q z w hV hw J hJpos hJc).trans (innerEntryFormal_tail hK hp hpK hq_pos hJ1 hJ2)
  cases inv
  · -- the formal coefficients of the lateral entries, for the graph and the fibers
    have hcoeff_an : ∀ (e : AdditiveASlowEntry) (k : ℕ),
        AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
          A.formal.coefficient e k (innerFormalArguments S p.1 (additiveAComplexBoundedCLM C p.2)))
          (Metric.ball 0 (8 * r) ×ˢ room) := by
      intro e k
      have hA : AnalyticOnNhd ℂ (A.formal.coefficient e k)
          (formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius) := A.formal.analytic e k
      have hf1 : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
          innerFormalArguments S p.1 (additiveAComplexBoundedCLM C p.2)) (Metric.ball 0 (8 * r) ×ˢ room) :=
        (innerFormalArguments_room P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper).1
      refine hA.comp hf1 ?_
      intro p hp
      exact hXroom p.1 p.2 (by simpa [Metric.mem_ball, dist_zero_right] using hp.1) hp.2
    have hcoeff_bd : ∀ (e : AdditiveASlowEntry) (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < 8 * r → w ∈ room →
        ‖A.formal.coefficient e k (innerFormalArguments S z (additiveAComplexBoundedCLM C w))‖ ≤
          max 1 (A.formal.constant 1 (fun _ => e)) ^ (k + 1) * (k.factorial : ℝ) := by
      intro e k z w hz hw
      have hX := hXroom z w hz hw
      have hb := A.formal.gevrey 1 (fun _ => e) 0 k _ hX.1 hX.2
      have hc0 : 0 ≤ A.formal.constant 1 (fun _ => e) := (A.formal.constant_positive 1 (fun _ => e)).le
      exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 (le_max_right _ _) _)
        (Nat.cast_nonneg _))
    have hcoeff_exp : ∀ e : AdditiveASlowEntry,
        (∀ (upper' : Bool) (q' R' : ℝ) (x : AdditiveLateralPoint S),
          L.coefficient upper' q' R' x m = L.entry e upper' q' R' x) →
        ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z →
          w ∈ room → ∀ J : ℕ, 1 ≤ J → (J : ℝ) ≤ c * ‖q‖ →
          ‖innerEntry L false m upper R q z (additiveAComplexBoundedCLM C w) -
              ∑ k ∈ Finset.range J, A.formal.coefficient e k
                (innerFormalArguments S z (additiveAComplexBoundedCLM C w)) * q⁻¹ ^ k‖ ≤
            K ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹ := by
      intro e hL
      obtain ⟨K₂, c₂, hK₂, hc₂, hlr⟩ := A.formal.lateral_remainder e 0
      refine ⟨K₂, c₂, hK₂, hc₂, ?_⟩
      intro R q z w hV hw J hJ1 hJc
      have hqre : θ₀ < q.re := hV.1.1
      have hqR : ‖q‖ < 2 * R := hV.2.1
      obtain ⟨hadm, hcase⟩ := innerEntryFormal_admissible L hθ₀ R hqre hqR
      obtain ⟨hwork, hlat⟩ := innerPoint_working P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R _ _ q z w hV hw hadm hcase
      obtain ⟨hmem, -, -, -, -⟩ :=
        innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false m R R _ _ q z w hV hw hadm hcase
      have hexpq : Complex.exp (-L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R)
          (innerPoint S q z (additiveAComplexBoundedCLM C w)).2.1) = q⁻¹ := by
        show Complex.exp (-L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) q) = q⁻¹
        rw [Complex.exp_neg, L.geometry.exponential upper _ _ q hadm.1 hadm.2.2.2 hmem.2.1]
      have hkey := hlr upper (innerModulus L q R) (innerOuterModulus L R)
        (innerPoint S q z (additiveAComplexBoundedCLM C w)) [] J hadm.1 hadm.2.2.2 (by simp) hJ1 hJc hwork
      have hrp : Real.rpow ‖(innerPoint S q z (additiveAComplexBoundedCLM C w)).2.1‖
          ((radialJetWeight S.slow ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) : ℝ) - (J : ℝ)) =
            (‖q‖ ^ J)⁻¹ := by
        have h0 : ((radialJetWeight S.slow ([] : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) : ℚ) : ℝ) =
            0 := by
          simp [radialJetWeight]
        rw [h0, zero_sub]
        exact (Real.rpow_neg (norm_nonneg q) (J : ℝ)).trans (congrArg (fun x => x⁻¹) (Real.rpow_natCast ‖q‖ J))
      rw [hrp] at hkey
      have hent : innerEntry L false m upper R q z (additiveAComplexBoundedCLM C w) =
          L.coefficient upper (innerModulus L q R) (innerOuterModulus L R)
            (innerPoint S q z (additiveAComplexBoundedCLM C w)) m := rfl
      have hsum : ∑ k ∈ Finset.range J, A.formal.coefficient e k
            (innerFormalArguments S z (additiveAComplexBoundedCLM C w)) * q⁻¹ ^ k =
          additiveASlowPartial L A.formal.coefficient e J upper (innerModulus L q R) (innerOuterModulus L R)
            (innerPoint S q z (additiveAComplexBoundedCLM C w)) := by
        unfold additiveASlowPartial
        rw [hlat]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hexpq]
        ring
      rw [hent, hL, hsum]
      exact hkey
    rcases m with _ | _ | m'
    · -- the graph
      exact assemble (fun k z w => A.formal.coefficient AdditiveASlowEntry.graph k
          (innerFormalArguments S z (additiveAComplexBoundedCLM C w)))
        (max 1 (A.formal.constant 1 (fun _ => AdditiveASlowEntry.graph))) (le_max_left _ _)
        (fun k => hcoeff_an _ k) (fun k z w hz hw => hcoeff_bd _ k z w hz hw)
        (hcoeff_exp AdditiveASlowEntry.graph (fun _ _ _ _ => L.zero_coefficient _ _ _ _))
    · -- the linear coefficient
      refine assemble (fun k _ _ => if k = 0 then (1 : ℂ) else 0) 1 le_rfl
        (fun k => analyticOnNhd_const) ?_ ⟨1, 1, one_pos, one_pos, ?_⟩
      · intro k z w _ _
        split_ifs
        · simp only [norm_one, one_pow, one_mul]
          exact_mod_cast Nat.factorial_pos k
        · simp
      · intro R q z w hV hw J hJ1 hJc
        have hent : innerEntry L false 1 upper R q z (additiveAComplexBoundedCLM C w) = 1 := by
          show L.coefficient upper _ _ _ 1 = 1
          exact L.linear_coefficient _ _ _ _
        have hsum : ∑ k ∈ Finset.range J, (if k = 0 then (1 : ℂ) else 0) * q⁻¹ ^ k = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb
            simp [hb]
          · intro h0
            exact absurd (Finset.mem_range.mpr (by omega)) h0
        show ‖innerEntry L false 1 upper R q z (additiveAComplexBoundedCLM C w) -
            ∑ k ∈ Finset.range J, (if k = 0 then (1 : ℂ) else 0) * q⁻¹ ^ k‖ ≤
          1 ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹
        rw [hent, hsum, sub_self, norm_zero]
        positivity
    · -- the fibers of order at least two
      exact assemble (fun k z w => A.formal.coefficient (AdditiveASlowEntry.fiber (m' + 2) (by omega)) k
          (innerFormalArguments S z (additiveAComplexBoundedCLM C w)))
        (max 1 (A.formal.constant 1 (fun _ => AdditiveASlowEntry.fiber (m' + 2) (by omega)))) (le_max_left _ _)
        (fun k => hcoeff_an _ k) (fun k z w hz hw => hcoeff_bd _ k z w hz hw)
        (hcoeff_exp (AdditiveASlowEntry.fiber (m' + 2) (by omega)) (fun _ _ _ _ => rfl))
  · -- the inverse fiber change
    refine assemble (fun k z w => V k (innerFormalArguments S z (additiveAComplexBoundedCLM C w))
      ((additiveAComplexBoundedCLM C w).2.2.1)) G hG1 ?_ ?_ ?_
    · intro k
      have hf1 : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
          innerFormalArguments S p.1 (additiveAComplexBoundedCLM C p.2)) (Metric.ball 0 (8 * r) ×ˢ room) :=
        (innerFormalArguments_room P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper).1
      have hY0 : ∀ p : ℂ × ComplexSpace a,
          AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => additiveAComplexBoundedCLM C p.2) p := fun p =>
        ((additiveAComplexBoundedCLM C).analyticAt _).comp analyticAt_snd
      have hY : ∀ p : ℂ × ComplexSpace a,
          AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => (additiveAComplexBoundedCLM C p.2).2.2.1) p := fun p =>
        analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (hY0 p)))
      have hf : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
          (innerFormalArguments S p.1 (additiveAComplexBoundedCLM C p.2),
            (additiveAComplexBoundedCLM C p.2).2.2.1)) (Metric.ball 0 (8 * r) ×ˢ room) :=
        fun p hp => (hf1 p hp).prod (hY p)
      have hV' : AnalyticOnNhd ℂ (fun q : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) × ℂ =>
          V k q.1 q.2) (formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius ×ˢ
            Metric.ball 0 (A.formal.fiberRadius / 4)) := hVan k
      refine hV'.comp hf ?_
      intro p hp
      refine ⟨hXroom p.1 p.2 (by simpa [Metric.mem_ball, dist_zero_right] using hp.1) hp.2, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hv4 p.2 hp.2
    · intro k z w hz hw
      exact hVbd k _ _ (hXroom z w hz hw) (hv4 w hw)
    · refine ⟨K₁, c₁, hK₁, hc₁, ?_⟩
      intro R q z w hV hw J hJ1 hJc
      have hqre : θ₀ < q.re := hV.1.1
      have hqR : ‖q‖ < 2 * R := hV.2.1
      obtain ⟨hadm, hcase⟩ := innerEntryFormal_admissible L hθ₀ R hqre hqR
      obtain ⟨hwork, hlat⟩ := innerPoint_working P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R _ _ q z w hV hw hadm hcase
      obtain ⟨hmem, -, -, -, -⟩ :=
        innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper true m R R _ _ q z w hV hw hadm hcase
      have hz8 : ‖z‖ < 8 * r := by linarith [hV.2.2.1]
      have hlatX : lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
          (innerPoint S q z (additiveAComplexBoundedCLM C w)) ∈
            formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius := by
        rw [hlat]
        exact hXroom z w hz8 hw
      have hinv := hinvexp upper (innerModulus L q R) (innerOuterModulus L R)
        (innerPoint S q z (additiveAComplexBoundedCLM C w)) ((additiveAComplexBoundedCLM C w).2.2.1) J
        hadm.1 hadm.2.2.2 hJ1 hJc hwork hlatX (hv4 w hw)
      have hexpq : Complex.exp (-L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R)
          (innerPoint S q z (additiveAComplexBoundedCLM C w)).2.1) = q⁻¹ := by
        show Complex.exp (-L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) q) = q⁻¹
        rw [Complex.exp_neg, L.geometry.exponential upper _ _ q hadm.1 hadm.2.2.2 hmem.2.1]
      have hent : innerEntry L true m upper R q z (additiveAComplexBoundedCLM C w) =
          L.inverse upper (innerModulus L q R) (innerOuterModulus L R)
            (innerPoint S q z (additiveAComplexBoundedCLM C w)) ((additiveAComplexBoundedCLM C w).2.2.1) := rfl
      have hsum : ∑ k ∈ Finset.range J, V k (innerFormalArguments S z (additiveAComplexBoundedCLM C w))
            ((additiveAComplexBoundedCLM C w).2.2.1) * q⁻¹ ^ k =
          ∑ j ∈ Finset.range J, Complex.exp (-L.geometry.logarithm upper (innerModulus L q R)
              (innerOuterModulus L R) (innerPoint S q z (additiveAComplexBoundedCLM C w)).2.1) ^ j *
            V j (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
              (innerPoint S q z (additiveAComplexBoundedCLM C w)))
              ((additiveAComplexBoundedCLM C w).2.2.1) := by
        rw [hlat, hexpq]
        exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      show ‖innerEntry L true m upper R q z (additiveAComplexBoundedCLM C w) -
          ∑ k ∈ Finset.range J, V k (innerFormalArguments S z (additiveAComplexBoundedCLM C w))
            ((additiveAComplexBoundedCLM C w).2.2.1) * q⁻¹ ^ k‖ ≤
        K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹
      rw [hent, hsum]
      exact hinv

end Hilbert16.AdditiveA
