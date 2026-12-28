import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

/-- The difference of the two logarithms of the action equals the logarithm of the ratio. -/
private lemma log_div_sub_log_div {q u v : ℝ} (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    Real.log (v / q) - Real.log (u / q) = Real.log (v / u) := by
  rw [← Real.log_div (div_ne_zero hv.ne' hq.ne') (div_ne_zero hu.ne' hq.ne')]
  congr 1
  field_simp

/-- On `w ≥ q` the action `w + δ q log (w / q)` is strictly increasing when `|δ| < 1/4`:
the logarithmic term grows at most like `(w - u) / q`, while the identity term grows
by `w - u`. -/
private lemma action_strictMonoOn {q δ : ℝ} (hq : 0 < q) (hδ : |δ| < 1 / 4) :
    StrictMonoOn (fun w => action q δ w) (Ioi q) := by
  intro u hu v hv huv
  have hu0 : 0 < u := lt_trans hq hu
  have hv0 : 0 < v := lt_trans hu0 huv
  have hLpos : 0 < Real.log (v / u) := Real.log_pos ((one_lt_div hu0).mpr huv)
  have hqLpos : 0 < q * Real.log (v / u) := mul_pos hq hLpos
  have hlogsub := log_div_sub_log_div hq hu0 hv0
  have hδlo : -(1 / 4 : ℝ) < δ := (abs_lt.mp hδ).1
  have hmul : (-(1 / 4 : ℝ)) * (q * Real.log (v / u)) <
      δ * (q * Real.log (v / u)) :=
    mul_lt_mul_of_pos_right hδlo hqLpos
  have hLle : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  have hqLle : q * Real.log (v / u) ≤ q * (v / u - 1) :=
    mul_le_mul_of_nonneg_left hLle hq.le
  have hqLlt : q * (v / u - 1) < v - u := by
    have h1 : q * (v / u - 1) = (q / u) * (v - u) := by field_simp
    rw [h1]
    have h2 : q / u < 1 := (div_lt_one hu0).mpr hu
    have h3 : 0 < v - u := sub_pos.mpr huv
    calc (q / u) * (v - u) < 1 * (v - u) := mul_lt_mul_of_pos_right h2 h3
      _ = v - u := one_mul _
  have hbound : -(1 / 4 : ℝ) * (v - u) < δ * (q * Real.log (v / u)) := by
    have h4 : -(1 / 4 : ℝ) * (v - u) < -(1 / 4 : ℝ) * (q * Real.log (v / u)) :=
      mul_lt_mul_of_neg_left (hqLle.trans_lt hqLlt) (by norm_num)
    exact h4.trans hmul
  have hpos : 0 < (v - u) + δ * (q * Real.log (v / u)) := by
    have h3 : 0 < v - u := sub_pos.mpr huv
    linarith
  have hdiff : δ * q * Real.log (v / q) - δ * q * Real.log (u / q) =
      δ * (q * Real.log (v / u)) := by
    rw [← hlogsub]
    ring
  unfold action
  linarith

/-- For `0 < q < Q` and `|δ| < 1/4` the action takes the value `Q` somewhere to the right
of `q`; the intermediate value theorem is applied on `[q, 2Q]`, where
`A(q) = q < Q` and `A(2Q) ≥ 2Q - q/4 (2Q/q - 1) > Q`. -/
private lemma exists_action_eq {q Q δ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hδ : |δ| < 1 / 4) :
    ∃ p, q < p ∧ action q δ p = Q := by
  have hcont : ContinuousOn (fun w => action q δ w - Q) (Icc q (2 * Q)) := by
    unfold action
    apply ContinuousOn.sub
    · apply ContinuousOn.add continuousOn_id
      apply ContinuousOn.const_mul
      apply ContinuousOn.log
      · exact continuousOn_id.div_const q
      · intro w hw
        have hw0 : 0 < w := lt_of_lt_of_le hq hw.1
        exact div_ne_zero hw0.ne' hq.ne'
    · exact continuousOn_const
  have hfq : (fun w => action q δ w - Q) q < 0 := by
    have h : action q δ q = q := by simp [action]
    simp only [h]
    linarith
  have hf2Q : 0 < (fun w => action q δ w - Q) (2 * Q) := by
    have hmain : Q < action q δ (2 * Q) := by
      have hQ : 0 < Q := lt_trans hq hqQ
      have h2Q : 0 < 2 * Q := by linarith
      have hratio : 1 < 2 * Q / q := (one_lt_div hq).mpr (by linarith)
      have hLpos : 0 < Real.log (2 * Q / q) := Real.log_pos hratio
      have hLle : Real.log (2 * Q / q) ≤ 2 * Q / q - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h2Q hq)
      have hqLpos : 0 < q * Real.log (2 * Q / q) := mul_pos hq hLpos
      have hδlo : -(1 / 4 : ℝ) < δ := (abs_lt.mp hδ).1
      have hmul : (-(1 / 4 : ℝ)) * (q * Real.log (2 * Q / q)) ≤
          δ * (q * Real.log (2 * Q / q)) :=
        mul_le_mul_of_nonneg_right hδlo.le hqLpos.le
      have hqLle : q * Real.log (2 * Q / q) ≤ q * (2 * Q / q - 1) :=
        mul_le_mul_of_nonneg_left hLle hq.le
      have hqLeq : q * (2 * Q / q - 1) = 2 * Q - q := by field_simp
      have hdiff : δ * q * Real.log (2 * Q / q) =
          δ * (q * Real.log (2 * Q / q)) := by ring
      unfold action
      rw [hdiff]
      nlinarith [hmul, hqLle, hqLeq, hq]
    simp only [Pi.sub_apply]
    linarith
  have hmem : (0 : ℝ) ∈ Icc ((fun w => action q δ w - Q) q)
      ((fun w => action q δ w - Q) (2 * Q)) :=
    ⟨le_of_lt hfq, le_of_lt hf2Q⟩
  have hq2Q : q ≤ 2 * Q := by linarith
  obtain ⟨p, hpIcc, hfp⟩ := (intermediate_value_Icc hq2Q hcont) hmem
  have hpq : q < p := by
    refine lt_of_le_of_ne hpIcc.1 ?_
    intro hqp
    subst p
    change action q δ q - Q = 0 at hfp
    simp [action, hq.ne'] at hfp
    linarith
  exact ⟨p, hpq, by linarith [hfp]⟩

/- Proof sketch. `action q δ w = w + δ * q * log (w / q)` has derivative
`1 + δ q / w ≥ 3/4` for `w ≥ q` (since `|δ q / w| ≤ |δ| < 1/4`), so it is strictly
increasing on `Ici q` (`strictMonoOn_of_deriv_pos` on the convex set `Ici q`).
Existence: `action q δ q = q < Q`, and `action q δ (2Q) ≥ 2Q - (1/4) q (2Q/q - 1) ≥ 3Q/2 > Q`
using `Real.log_le_sub_one_of_pos`; IVT (`intermediate_value_Icc`) on `[q, 2Q]` gives a root
`p ∈ (q, 2Q]`, so `outerEnd` takes the `dif_pos` branch and `Exists.choose_spec` gives the
first two conjuncts; uniqueness from strict monotonicity. Bound: `Q = p + δ q log(p/q) ≥
p - (1/4) q (p/q - 1) ≥ 3p/4`. -/
/-- The outer endpoint exists, is unique, and `3 p ≤ 4 Q`. -/
theorem outerEnd_spec {q Q δ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hδ : |δ| < 1 / 4) :
    q < outerEnd q Q δ ∧ action q δ (outerEnd q Q δ) = Q ∧ 3 * outerEnd q Q δ ≤ 4 * Q ∧
      ∀ p, q < p → action q δ p = Q → p = outerEnd q Q δ := by
  obtain ⟨p, hqp, hact⟩ := exists_action_eq hq hqQ hδ
  have hex : ∃ p, q < p ∧ action q δ p = Q := ⟨p, hqp, hact⟩
  have houter : outerEnd q Q δ = hex.choose := by
    unfold outerEnd
    rw [dif_pos hex]
  have hspec := hex.choose_spec
  have hpos : q < hex.choose := hspec.1
  have hact' : action q δ hex.choose = Q := hspec.2
  have hchoose0 : 0 < hex.choose := lt_trans hq hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [houter]
    exact hpos
  · rw [houter]
    exact hact'
  · rw [houter]
    have hratio : 1 < hex.choose / q := (one_lt_div hq).mpr hpos
    have hLpos : 0 < Real.log (hex.choose / q) := Real.log_pos hratio
    have hLnonneg : 0 ≤ Real.log (hex.choose / q) := hLpos.le
    have hLle : Real.log (hex.choose / q) ≤ hex.choose / q - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hchoose0 hq)
    have hqLnonneg : 0 ≤ q * Real.log (hex.choose / q) := mul_nonneg hq.le hLnonneg
    have hδlo : -(1 / 4 : ℝ) < δ := (abs_lt.mp hδ).1
    have hmul : (-(1 / 4 : ℝ)) * (q * Real.log (hex.choose / q)) ≤
        δ * (q * Real.log (hex.choose / q)) :=
      mul_le_mul_of_nonneg_right hδlo.le hqLnonneg
    have hqLle : q * Real.log (hex.choose / q) ≤ q * (hex.choose / q - 1) :=
      mul_le_mul_of_nonneg_left hLle hq.le
    have hqLeq : q * (hex.choose / q - 1) = hex.choose - q := by field_simp
    have hval : Q = hex.choose + δ * q * Real.log (hex.choose / q) := by
      simpa [action] using hact'.symm
    have hdiff : δ * q * Real.log (hex.choose / q) =
        δ * (q * Real.log (hex.choose / q)) := by ring
    rw [hdiff] at hval
    nlinarith [hval, hmul, hqLle, hqLeq, hq]
  · intro p hqp hactp
    have hinj := (action_strictMonoOn hq hδ).injOn
    have heq : action q δ p = action q δ hex.choose := hactp.trans hact'.symm
    have hp_eq : p = hex.choose :=
      hinj (mem_Ioi.mpr hqp) (mem_Ioi.mpr hpos) heq
    rw [houter, hp_eq]

end Hilbert16.BoxKernels
