import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Bounds of the inner entries -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A lateral coefficient at a point of the parameter domain is bounded by `1 + stateRadius + majorant m`:
the zero coefficient is the graph, at most `stateRadius / 16`; the linear coefficient is `1`; the
coefficients of order at least two are bounded by the majorant. -/
private lemma innerCoefficient_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool)
    {q₀ R₀ : ℝ} {x : AdditiveLateralPoint S} (m : ℕ) (hq : L.geometry.threshold < q₀) (hR : 4 * q₀ < R₀)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₀) :
    ‖L.coefficient upper q₀ R₀ x m‖ ≤ 1 + L.stateRadius + L.majorant m := by
  have hs := L.stateRadius_positive
  have hm := L.majorant_nonnegative m
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · interval_cases m
    · rw [L.zero_coefficient]
      have := L.graph_small upper q₀ R₀ x hq hR hx
      linarith
    · rw [L.linear_coefficient, norm_one]
      linarith
  · have := L.majorizes upper q₀ R₀ x m hq hR hx h2
    linarith

/-- The inner entries are bounded on the domain of the inner factors.
Proof sketch: `innerPoint_mem` (admissibility of `innerModulus`: the window `(max (θ, ‖q‖/4), min (‖q‖, R₀/4))` is nonempty since
`θ < ‖q‖`, `θ < R₀/4`, `‖q‖/4 < R₀/4`; `R₀ ≤ 2 R` or `R₀ = 4 θ + 8 ≤ 4 ‖q‖`). Inverse: `L.inverse_room` (`< stateRadius / 2`).
Coefficients: `m = 0` graph (`zero_coefficient`, `graph_small`), `m = 1` (`linear_coefficient`), `m ≥ 2` (`majorizes`).
`G := 1 + L.stateRadius + L.majorant m`. Source: `06-additive.tex:351–364`. -/
theorem innerEntry_bound {S : AdditiveASpec}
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
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w)‖ ≤ G := by
  intro d r room
  have hs := L.stateRadius_positive
  have hm := L.majorant_nonnegative m
  refine ⟨1 + L.stateRadius + L.majorant m, by linarith, ?_⟩
  intro R q z w hV hw
  have hθ₀3 : 3 ≤ θ₀ := by
    have := le_max_left 1 L.geometry.threshold
    linarith
  have hθθ : L.geometry.threshold + 2 ≤ θ₀ := by
    have := le_max_right 1 L.geometry.threshold
    linarith
  have hqre : θ₀ < q.re := hV.1.1
  have hqn : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq2R : ‖q‖ < 2 * R := hV.2.1
  have hqpos : 0 < ‖q‖ := by linarith
  have hR₀a : 2 * R ≤ innerOuterModulus L R := le_max_left _ _
  have hR₀b : 4 * L.geometry.threshold + 8 ≤ innerOuterModulus L R := le_max_right _ _
  have hA : L.geometry.threshold ≤ max L.geometry.threshold (‖q‖ / 4) := le_max_left _ _
  have hB : ‖q‖ / 4 ≤ max L.geometry.threshold (‖q‖ / 4) := le_max_right _ _
  have hC : min ‖q‖ (innerOuterModulus L R / 4) ≤ ‖q‖ := min_le_left _ _
  have hD : min ‖q‖ (innerOuterModulus L R / 4) ≤ innerOuterModulus L R / 4 := min_le_right _ _
  have hab : max L.geometry.threshold (‖q‖ / 4) < min ‖q‖ (innerOuterModulus L R / 4) :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have h₁ : L.geometry.threshold < innerModulus L q R := by
    unfold innerModulus
    linarith
  have h₂ : ‖q‖ / 4 < innerModulus L q R := by
    unfold innerModulus
    linarith
  have h₃ : innerModulus L q R < ‖q‖ := by
    unfold innerModulus
    linarith
  have h₄ : 4 * innerModulus L q R < innerOuterModulus L R := by
    unfold innerModulus
    linarith
  have hadm : InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) := by
    unfold InnerAdmissible
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hcase : innerOuterModulus L R ≤ 2 * R ∨ innerOuterModulus L R ≤ 4 * ‖q‖ := by
    rcases le_total (4 * L.geometry.threshold + 8) (2 * R) with h | h
    · left
      unfold innerOuterModulus
      exact max_le le_rfl h
    · right
      unfold innerOuterModulus
      exact max_le (by linarith) (by linarith)
  obtain ⟨hdom, -, -, -, hv⟩ :=
    innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R (innerModulus L q R)
      (innerOuterModulus L R) q z w hV hw hadm hcase
  unfold innerEntry lateralInnerValue
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact innerCoefficient_bound L upper m h₁ h₄ hdom
  · simp only [↓reduceIte]
    have hinv := L.inverse_room upper (innerModulus L q R) (innerOuterModulus L R) _ _ h₁ h₄ hdom hv
    linarith

end Hilbert16.AdditiveA
