import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.InverseAction
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inverse action of real arguments is real -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

/- Proof sketch. `φ w = w + δ q log (w / q)` is continuous on `[q, W]` with `φ q = q ≤ A`
and `φ W = action q δ W = Q ≥ A`; by `intermediate_value_Icc` there is `w ∈ [q, W]` with
`φ w = A`. Room: `|δ| < 1/64`, `q / 2 < A` (`q ≤ A`, `q > 0`), `re (A q̄) = A q > -A q / 2`
(`Complex.conj_ofReal`, norms of positive reals). Near: `|w - A| = |δ| q log (w/q) ≤ |δ| (w - q)
≤ |δ| w` (`Real.log_le_sub_one_of_pos`) and `w ≤ A + |δ| w`, so `|w - A| ≤ A/4`. The complex
equation is the real one cast (`Complex.ofReal_log`). Conclude with the uniqueness clause of
`inverseAction_spec`. -/
/-- For a positive inner clock, a small real correction and a real action value
between the inner clock and the outer clock, the inverse action is the real
root of the real action in `[q, W]`. Source: `06-additive.tex:35–61`. -/
theorem inverseAction_real {q δ A W Q : ℝ} (hq : 0 < q) (hδ : |δ| < 1 / 64) (hA : q ≤ A)
    (hAQ : A ≤ Q) (hW : q < W) (hact : action q δ W = Q) :
    ∃ w : ℝ, q ≤ w ∧ w ≤ W ∧ action q δ w = A ∧
      inverseAction ((q : ℂ), (δ : ℂ), (A : ℂ)) = (w : ℂ) := by
  let f : ℝ → ℝ := fun x => action q δ x
  have hfcont : ContinuousOn f (Icc q W) := by
    have hdiv : ContinuousOn (fun x : ℝ => x / q) (Icc q W) :=
      continuousOn_id.div_const q
    have hlog : ContinuousOn (fun x : ℝ => Real.log (x / q)) (Icc q W) :=
      Real.continuousOn_log.comp hdiv fun x hx => ne_of_gt (div_pos (lt_of_lt_of_le hq hx.1) hq)
    have hmul : ContinuousOn (fun x : ℝ => δ * q * Real.log (x / q)) (Icc q W) := by
      exact (continuousOn_const.mul continuousOn_const).mul hlog
    exact continuousOn_id.add hmul
  have hleft : f q ≤ A := by
    simpa [f, action, hq.ne'] using hA
  have hright : A ≤ f W := by
    change A ≤ action q δ W
    rw [hact]
    exact hAQ
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hW.le hfcont ⟨hleft, hright⟩
  have hwpos : 0 < w := lt_of_lt_of_le hq hw.1
  have hratio_pos : 0 < w / q := div_pos hwpos hq
  have hratio_ge : 1 ≤ w / q := by
    calc
      1 = q / q := (div_self hq.ne').symm
      _ ≤ w / q := div_le_div_of_nonneg_right hw.1 hq.le
  have hlog_nonneg : 0 ≤ Real.log (w / q) := Real.log_nonneg hratio_ge
  have hlog_bound := Real.log_le_sub_one_of_pos hratio_pos
  have hqlog : 0 ≤ q * Real.log (w / q) := mul_nonneg hq.le hlog_nonneg
  have hqlog_bound : q * Real.log (w / q) ≤ w - q := by
    calc
      q * Real.log (w / q) ≤ q * (w / q - 1) :=
        mul_le_mul_of_nonneg_left hlog_bound hq.le
      _ = w - q := by field_simp
  have hdelta_eq : w - A = -(δ * (q * Real.log (w / q))) := by
    dsimp [f, action] at hfw
    nlinarith [hfw]
  have hdist : |w - A| = |δ| * (q * Real.log (w / q)) := by
    rw [hdelta_eq, abs_neg, abs_mul, abs_of_nonneg hqlog]
  have hdist_bound : |w - A| ≤ |δ| * w := by
    rw [hdist]
    calc
      |δ| * (q * Real.log (w / q)) ≤ |δ| * (w - q) :=
        mul_le_mul_of_nonneg_left hqlog_bound (abs_nonneg δ)
      _ ≤ |δ| * w := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg δ)
        linarith
  have hδle : |δ| ≤ 1 / 64 := le_of_lt hδ
  have hδw : |δ| * w ≤ (1 / 64 : ℝ) * w :=
    mul_le_mul_of_nonneg_right hδle hwpos.le
  have hwle : w ≤ A + (1 / 64 : ℝ) * w := by
    have := le_abs_self (w - A)
    linarith
  have hApos : 0 < A := lt_of_lt_of_le hq hA
  have hwupper : w ≤ A * (64 / 63 : ℝ) := by
    nlinarith
  have hnear : |w - A| ≤ A / 4 := by
    calc
      |w - A| ≤ |δ| * w := hdist_bound
      _ ≤ (1 / 64 : ℝ) * w := hδw
      _ ≤ (1 / 64 : ℝ) * (A * (64 / 63 : ℝ)) :=
        mul_le_mul_of_nonneg_left hwupper (by norm_num)
      _ ≤ A / 4 := by nlinarith [hApos]
  have hnormq : ‖(q : ℂ)‖ = q := by simp [Complex.norm_real, abs_of_pos hq]
  have hnormA : ‖(A : ℂ)‖ = A := by simp [Complex.norm_real, abs_of_pos hApos]
  have hroom : ((q : ℂ), (δ : ℂ), (A : ℂ)) ∈ inverseActionRoom := by
    rw [inverseActionRoom]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Complex.norm_real] using hδ
    · rw [hnormq, hnormA]
      nlinarith [hq]
    · rw [hnormq, hnormA]
      have hprod : (((A : ℂ) * starRingEnd ℂ (q : ℂ)).re) = A * q := by simp
      rw [hprod]
      nlinarith [mul_pos hApos hq]
  have hcomplex : (w : ℂ) + (δ : ℂ) * (q : ℂ) * Complex.log ((w : ℂ) / (q : ℂ)) = (A : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_log hratio_pos.le]
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) (by simpa [f, action] using hfw)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul] using hcast
  have hnear_complex : ‖(w : ℂ) - (A : ℂ)‖ ≤ ‖(A : ℂ)‖ / 4 := by
    simpa [Complex.norm_real, abs_of_pos hApos, ← Complex.ofReal_sub] using hnear
  have hunique := (inverseAction_spec.2 _ hroom).2.2 (w : ℂ) hnear_complex hcomplex
  exact ⟨w, hw.1, hw.2, hfw, hunique.symm⟩

end Hilbert16.AdditiveA
