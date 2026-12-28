import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerAnchorLateral
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring anchors of the inner entries -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma innerOuterModulus_ge {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (R : ℝ) :
    2 * R ≤ innerOuterModulus L R ∧ 4 * L.geometry.threshold + 8 ≤ innerOuterModulus L R := by
  unfold innerOuterModulus
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma innerOuterModulus_mono {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R R' : ℝ}
    (hRR : R ≤ R') : innerOuterModulus L R ≤ innerOuterModulus L R' := by
  unfold innerOuterModulus
  have h : 2 * R ≤ 2 * R' := by linarith
  exact max_le (h.trans (le_max_left _ _)) (le_max_right _ _)

private lemma innerOuterModulus_cap {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ} {R R' : ℝ}
    (hRR : R ≤ R') (hq : L.geometry.threshold + 2 < ‖q‖) :
    innerOuterModulus L R ≤ 2 * R' ∨ innerOuterModulus L R ≤ 4 * ‖q‖ := by
  unfold innerOuterModulus
  by_cases h : 4 * L.geometry.threshold + 8 ≤ 2 * R'
  · exact Or.inl (max_le (by linarith) h)
  · have h' := not_le.mp h
    exact Or.inr (max_le (by linarith) (by linarith))

private lemma innerOuterModulus_le_abs {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R : ℝ}
    (hR0 : 0 ≤ R) : innerOuterModulus L R ≤ 2 * R + |4 * L.geometry.threshold + 8| := by
  unfold innerOuterModulus
  exact max_le (by linarith [abs_nonneg (4 * L.geometry.threshold + 8)])
    (by linarith [le_abs_self (4 * L.geometry.threshold + 8)])

private lemma innerOuterModulus_le_sixteen {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R R' : ℝ}
    (hR0 : 0 ≤ R) (hRR' : R' ≤ 2 * R) : innerOuterModulus L R' ≤ 16 * innerOuterModulus L R := by
  have hA := le_max_left (2 * R) (4 * L.geometry.threshold + 8)
  have hB := le_max_right (2 * R) (4 * L.geometry.threshold + 8)
  unfold innerOuterModulus
  exact max_le (by linarith) (by linarith)

/-- The window of the inner modulus: `q₀ = (max (θ, ‖q‖/4) + min (‖q‖, R₁/4)) / 2` lies strictly between
`max (θ, ‖q‖/4)` and `min (‖q‖, R₁/4)`, so it is admissible for the inner clock `q` at any outer modulus `R₀ ≥ R₁`. -/
private lemma innerModulus_window {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ} {R R₀ : ℝ}
    (hq0 : 0 < ‖q‖) (hq : L.geometry.threshold < ‖q‖) (hqR : ‖q‖ < innerOuterModulus L R)
    (hR₀ : innerOuterModulus L R ≤ R₀) :
    L.geometry.threshold < innerModulus L q R ∧ ‖q‖ / 4 < innerModulus L q R ∧
      innerModulus L q R < ‖q‖ ∧ 4 * innerModulus L q R < R₀ := by
  have hθR := (innerOuterModulus_ge L R).2
  have hb1 : L.geometry.threshold < min ‖q‖ (innerOuterModulus L R / 4) := lt_min hq (by linarith)
  have hb2 : ‖q‖ / 4 < min ‖q‖ (innerOuterModulus L R / 4) := lt_min (by linarith) (by linarith)
  have hab := max_lt hb1 hb2
  have h1 := le_max_left L.geometry.threshold (‖q‖ / 4)
  have h2 := le_max_right L.geometry.threshold (‖q‖ / 4)
  have h3 := min_le_left ‖q‖ (innerOuterModulus L R / 4)
  have h4 := min_le_right ‖q‖ (innerOuterModulus L R / 4)
  unfold innerModulus
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Neighbouring anchors `R ≤ R' ≤ 2 R` change the inner entries by `e^{-c R}` with a fixed polynomial loss.
Proof sketch: `R₁ := innerOuterModulus L R ≤ R₂ := innerOuterModulus L R' ≤ 2 R₁`. Choose `q₀` admissible for both
(`(max (θ, ‖q‖/4), min (‖q‖, R₁/4))`, nonempty as in `innerEntry_bound`); `lateral_moduli_congr` replaces both inner moduli
by `q₀` (same inner point; `innerPoint_mem` at `R₁` with the cap at `R ≤ R'`, and at `R₂` with the cap at `R'`), then
`lateral_inner_anchor` (`‖q‖ < 2 R ≤ R₁`, `Re q > 0`, the box at `R₂` from `innerPoint_mem`) gives
`Kn (1 + R₁)^P e^{-c R₁}`; `R₁ ≤ 2 R + 4 θ + 8` and `R₁ ≥ 2 R`: `≤ A (1 + R)^P e^{-2 c R}`. Source: `06-additive.tex:780–781,970–976`. -/
theorem innerEntry_anchor {S : AdditiveASpec}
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
    ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w) - innerEntry L inv m upper R' q z (additiveAComplexBoundedCLM C w)‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r room
  obtain ⟨Kn, c₀, P₀, hKn, hc₀, hP₀, hanchor⟩ := lateral_inner_anchor L inv m
  refine ⟨2 * c₀, Kn * (|4 * L.geometry.threshold + 8| + 3) ^ P₀, P₀, by linarith,
    mul_pos hKn (Real.rpow_pos_of_pos (by positivity) _), hP₀, ?_⟩
  intro R R' q z w hR hRR' hR'R hqmem hqR hz hw hcap
  have hR0 : 0 ≤ R := by linarith
  have hθ1 : (1 : ℝ) ≤ max 1 L.geometry.threshold := le_max_left _ _
  have hθ2 : L.geometry.threshold ≤ max 1 L.geometry.threshold := le_max_right _ _
  have hqre : θ₀ < q.re := hqmem.1
  have hnorm : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hqθ : L.geometry.threshold < ‖q‖ := by linarith
  have hqθ2 : L.geometry.threshold + 2 < ‖q‖ := by linarith
  have hq0 : 0 < ‖q‖ := by linarith
  have hqre0 : 0 < q.re := by linarith
  obtain ⟨hR1a, hR1b⟩ := innerOuterModulus_ge L R
  obtain ⟨hR2a, hR2b⟩ := innerOuterModulus_ge L R'
  have hmono : innerOuterModulus L R ≤ innerOuterModulus L R' := innerOuterModulus_mono L hRR'
  have hqR1 : ‖q‖ < innerOuterModulus L R := by linarith
  have hqR2 : ‖q‖ < innerOuterModulus L R' := by linarith
  have hR2le : innerOuterModulus L R' ≤ 16 * innerOuterModulus L R :=
    innerOuterModulus_le_sixteen L hR0 hR'R
  have hwin₁ := innerModulus_window L hq0 hqθ hqR1 (le_refl (innerOuterModulus L R))
  have hwin₁' := innerModulus_window L hq0 hqθ hqR1 hmono
  have hwin₂ := innerModulus_window L hq0 hqθ hqR2 (le_refl (innerOuterModulus L R'))
  have hcap₁ := innerOuterModulus_cap L hRR' hqθ2
  have hcap₂ := innerOuterModulus_cap L (le_refl R') hqθ2
  have hInner : InnerValid θ₀ α₀ upper d r R' q z := by
    unfold InnerValid
    exact ⟨hqmem, by linarith, hz, hcap⟩
  obtain ⟨hmem₁, -, hhalf, -, hv⟩ :=
    innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R' (innerModulus L q R)
      (innerOuterModulus L R) q z w hInner hw hwin₁ hcap₁
  obtain ⟨hmem₂, -, -, -, -⟩ :=
    innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R' (innerModulus L q R)
      (innerOuterModulus L R') q z w hInner hw hwin₁' hcap₂
  obtain ⟨hmem₃, -, -, -, -⟩ :=
    innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R' (innerModulus L q R')
      (innerOuterModulus L R') q z w hInner hw hwin₂ hcap₂
  have hcongr := lateral_moduli_congr L inv m upper hwin₂.1 hwin₂.2.2.2 hwin₁'.1 hwin₁'.2.2.2
    hmem₃ hmem₂ rfl hhalf hhalf (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hv
  have hanch := hanchor upper (innerModulus L q R) (innerOuterModulus L R) (innerOuterModulus L R')
    (innerPoint S q z (additiveAComplexBoundedCLM C w)) (additiveAComplexBoundedCLM C w).2.2.1
    hwin₁.1 hwin₁.2.2.2 hmono hR2le hmem₁ hmem₂.2.2 hqre0 hqR1.le
    rfl (angle_tilt_of_le hα₀t hqre0 upper hqmem.2)
    (innerPoint_last_le S q z _ (room_correction_le_half P hc' hcc C hw)) hv
  have hpow : (1 + innerOuterModulus L R) ^ P₀ ≤
      ((|4 * L.geometry.threshold + 8| + 3) * (1 + R)) ^ P₀ := by
    refine Real.rpow_le_rpow (by linarith) ?_ hP₀.le
    have hA := innerOuterModulus_le_abs L hR0
    nlinarith [mul_nonneg (abs_nonneg (4 * L.geometry.threshold + 8)) hR0]
  have hmul : ((|4 * L.geometry.threshold + 8| + 3) * (1 + R)) ^ P₀ =
      (|4 * L.geometry.threshold + 8| + 3) ^ P₀ * (1 + R) ^ P₀ :=
    Real.mul_rpow (by positivity) (by linarith)
  have hexp : Real.exp (-c₀ * innerOuterModulus L R) ≤ Real.exp (-(2 * c₀) * R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hR1a hc₀.le])
  unfold innerEntry
  rw [hcongr]
  refine le_trans hanch ?_
  have hK : 0 ≤ (|4 * L.geometry.threshold + 8| + 3) ^ P₀ := Real.rpow_nonneg (by positivity) _
  have hRP : 0 ≤ (1 + R) ^ P₀ := Real.rpow_nonneg (by linarith) _
  calc Kn * (1 + innerOuterModulus L R) ^ P₀ * Real.exp (-c₀ * innerOuterModulus L R)
      ≤ Kn * ((|4 * L.geometry.threshold + 8| + 3) ^ P₀ * (1 + R) ^ P₀) * Real.exp (-(2 * c₀) * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hpow.trans hmul.le) hKn.le) hexp (Real.exp_nonneg _)
          (mul_nonneg hKn.le (mul_nonneg hK hRP))
    _ = Kn * (|4 * L.geometry.threshold + 8| + 3) ^ P₀ * (1 + R) ^ P₀ * Real.exp (-(2 * c₀) * R) := by
        ring

end Hilbert16.AdditiveA
