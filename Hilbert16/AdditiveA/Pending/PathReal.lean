import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.RealInverseAction
import Hilbert16.Blueprint.PrimitiveModels
/-! # The passage path of real arguments is real -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {S : AdditiveASpec}

/- Proof sketch. `τ' = actionParameter S τ ∈ [0, 1]` (unfold, split on the sign, `hτ`).
Put `A = q + τ' (Q - q)`, so `q ≤ A ≤ Q` (`hqQ`, `nlinarith`), and
`actionSegment S q Q τ = (A : ℂ)` (`push_cast`). Then `inverseAction_real hq hδ hA hAQ hW hact`
gives `w` with `q ≤ w ≤ W` and `inverseAction (q, δ, A) = w`, so
`passagePath S q δ Q τ = (w : ℂ)` (unfold `passagePath`), whose real part is `w`
(`Complex.ofReal_re`). -/
/-- On real arguments with a real outer endpoint the passage path is real and
runs between the inner clock and the outer endpoint. Source: `06-additive.tex:35–61`. -/
theorem passagePath_real {q δ Q W : ℝ} (hq : 0 < q) (hδ : |δ| < 1 / 64) (hqQ : q ≤ Q)
    (hW : q < W) (hact : action q δ W = Q) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    passagePath S (q : ℂ) (δ : ℂ) (Q : ℂ) τ =
        (((passagePath S (q : ℂ) (δ : ℂ) (Q : ℂ) τ).re : ℝ) : ℂ) ∧
      q ≤ (passagePath S (q : ℂ) (δ : ℂ) (Q : ℂ) τ).re ∧
      (passagePath S (q : ℂ) (δ : ℂ) (Q : ℂ) τ).re ≤ W := by
  have hτ0 : 0 ≤ τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  have hparameter : actionParameter S τ ∈ Icc (0 : ℝ) 1 := by
    unfold actionParameter
    split_ifs
    · exact ⟨hτ0, hτ1⟩
    · constructor <;> linarith
  let A : ℝ := q + actionParameter S τ * (Q - q)
  have hA : q ≤ A := by
    dsimp [A]
    nlinarith [hparameter.1, hqQ]
  have hAQ : A ≤ Q := by
    dsimp [A]
    nlinarith [hparameter.2, hqQ]
  have hsegment : actionSegment S (q : ℂ) (Q : ℂ) τ = (A : ℂ) := by
    unfold actionSegment A
    push_cast
    ring
  obtain ⟨w, hwq, hwW, hroot, hinverse⟩ :=
    inverseAction_real hq hδ hA hAQ hW hact
  have hpath : passagePath S (q : ℂ) (δ : ℂ) (Q : ℂ) τ = (w : ℂ) := by
    unfold passagePath
    rw [hsegment]
    exact hinverse
  rw [hpath]
  exact ⟨by simp, by simpa using hwq, by simpa using hwW⟩

end Hilbert16.AdditiveA
