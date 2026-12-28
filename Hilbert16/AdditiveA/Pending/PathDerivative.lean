import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.InverseActionDeriv
import Hilbert16.Blueprint.PrimitiveModels
/-! # Derivative of the passage path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/- Proof sketch. `actionSegment S q Q s = A₀ + s (A₁ - A₀)` with `(A₀, A₁) = (q, Q)` for
`S.sign = -1` and `(Q, q)` otherwise (`actionParameter`, `ring`); also
`actionSegment S q Q 1 - actionSegment S q Q 0 = A₁ - A₀`. Apply
`hasDerivAt_inverseAction` with `inverseAction_spec` (analyticity, the action identity,
and `‖W - A‖ ≤ 16 ‖δ‖ ‖A‖ ≤ ‖A‖/4` from `‖δ‖ < 1/64`). For the bound:
`‖1 + δ q / γ‖ ≥ 1 - ‖δ q / γ‖ ≥ 1/2` and `‖A₁ - A₀‖ = ‖Q - q‖`. -/
/-- Inside the room of the inverse action the passage path has the derivative
`passagePathDeriv`, of modulus at most twice the clock difference when the
correction term is at most one half. Source: `06-additive.tex:129–170`. -/
theorem passagePath_hasDerivAt {q δ Q : ℂ} {τ : ℝ}
    (hroom : (q, δ, actionSegment S q Q τ) ∈ inverseActionRoom) :
    1 + δ * q / passagePath S q δ Q τ ≠ 0 ∧
      HasDerivAt (passagePath S q δ Q) (passagePathDeriv S q δ Q τ) τ ∧
      (‖δ * q / passagePath S q δ Q τ‖ ≤ 1 / 2 →
        ‖passagePathDeriv S q δ Q τ‖ ≤ 2 * ‖Q - q‖) := by
  let A₀ : ℂ := actionSegment S q Q 0
  let A₁ : ℂ := actionSegment S q Q 1
  have hseg (s : ℝ) : actionSegment S q Q s = A₀ + (s : ℂ) * (A₁ - A₀) := by
    by_cases hs : S.sign = -1
    · simp [A₀, A₁, actionSegment, actionParameter, hs]
    · simp [A₀, A₁, actionSegment, actionParameter, hs]
      ring
  have hroom' : (q, δ, A₀ + (τ : ℂ) * (A₁ - A₀)) ∈ inverseActionRoom := by
    rw [← hseg τ]
    exact hroom
  have hnear : ∀ p ∈ inverseActionRoom,
      ‖inverseAction p - p.2.2‖ ≤ ‖p.2.2‖ / 4 := by
    intro p hp
    have hδ : ‖p.2.1‖ ≤ 1 / 64 := hp.1.le
    calc
      ‖inverseAction p - p.2.2‖ ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ :=
        (inverseAction_spec.2 p hp).2.1
      _ ≤ 16 * (1 / 64) * ‖p.2.2‖ := by
        gcongr
      _ = ‖p.2.2‖ / 4 := by ring
  have hder := hasDerivAt_inverseAction inverseAction_spec.1
    (fun p hp => (inverseAction_spec.2 p hp).1) hnear hroom'
  have hpathτ : passagePath S q δ Q τ =
      inverseAction (q, δ, A₀ + (τ : ℂ) * (A₁ - A₀)) := by
    simp only [passagePath, hseg]
  have hfun : (passagePath S q δ Q : ℝ → ℂ) =
      fun (s : ℝ) => inverseAction (q, δ, A₀ + (s : ℂ) * (A₁ - A₀)) := by
    funext s
    simp only [passagePath, hseg]
  have hnonzero : 1 + δ * q / passagePath S q δ Q τ ≠ 0 := by
    rw [hpathτ]
    exact hder.1
  have hderPath : HasDerivAt (passagePath S q δ Q)
      ((A₁ - A₀) / (1 + δ * q / passagePath S q δ Q τ)) τ := by
    rw [hpathτ, hfun]
    exact hder.2
  have hderiv : HasDerivAt (passagePath S q δ Q)
      (passagePathDeriv S q δ Q τ) τ := by
    simpa [passagePathDeriv, A₀, A₁] using hderPath
  refine ⟨hnonzero, hderiv, ?_⟩
  intro hsmall
  let z : ℂ := δ * q / passagePath S q δ Q τ
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + z‖ := by
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + z‖ + ‖z‖ := by
      calc
        (1 : ℝ) = ‖((1 : ℂ) + z) - z‖ := by simp
        _ ≤ ‖(1 : ℂ) + z‖ + ‖z‖ := norm_sub_le _ _
    have hz : ‖z‖ ≤ 1 / 2 := by
      simpa [z] using hsmall
    linarith
  have hnum : ‖A₁ - A₀‖ = ‖Q - q‖ := by
    by_cases hs : S.sign = -1
    · simp [A₀, A₁, actionSegment, actionParameter, hs]
    · simp [A₀, A₁, actionSegment, actionParameter, hs]
      rw [show q - Q = -(Q - q) by ring, norm_neg]
  have hquot : ‖(A₁ - A₀) / ((1 : ℂ) + z)‖ ≤ 2 * ‖A₁ - A₀‖ := by
    rw [norm_div]
    have hdenpos : 0 < ‖(1 : ℂ) + z‖ := lt_of_lt_of_le (by norm_num) hden
    apply (div_le_iff₀ hdenpos).2
    have hmul := mul_le_mul_of_nonneg_left hden (norm_nonneg (A₁ - A₀))
    nlinarith [hmul]
  change ‖(actionSegment S q Q 1 - actionSegment S q Q 0) /
      (1 + δ * q / passagePath S q δ Q τ)‖ ≤ 2 * ‖Q - q‖
  rw [show actionSegment S q Q 1 - actionSegment S q Q 0 = A₁ - A₀ by rfl]
  rw [show (1 : ℂ) + δ * q / passagePath S q δ Q τ = (1 : ℂ) + z by rfl]
  simpa [z, hnum] using hquot

end Hilbert16.AdditiveA
