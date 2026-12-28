import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.LeftSlackSums
/-! # Gaps after a dependent node at one time

At one real time past the start of a path the logarithm of a dependent node is the exponential sum of the later
logarithms with its fixed coefficients, plus its background. With the backgrounds bounded and the later gaps large it lies
near the leading term. So the gap after a dependent node is large when its leading child is the next node; when the next
node is free and the nodes up to the leading child are free with the caps small against the leading child; and when
the next node is dependent too and the first nonzero difference of the two coefficient rows is positive. When that
difference is negative the gap is negative, and when the rows agree the gap is the difference of the backgrounds.
Source: `02-flags.tex:33–49,305–336,389–404`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Set Finset Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} (Q : FreePath F) {v : ℝ}

/-- The total weight of a coefficient row. -/
def rowWeight (F : FlagSignature m k) (d : Fin m) : ℝ := ∑ j, |F.coefficient d j|

theorem rowWeight_nonneg (d : Fin m) : 0 ≤ rowWeight F d := sum_nonneg fun _ _ => abs_nonneg _

/-- A dependent logarithm lies near the term of its leading child. -/
theorem dependent_near_leading (started : Q.start < v) {d s : Fin m} (lead : LeadingChild F d s) {G M : ℝ}
    (gaps : ∀ j, s < j → G ≤ Q.referenceLog s v - Q.referenceLog j v) (bg : |Q.referenceBackground v d| ≤ M) :
    |Q.referenceLog d v - F.coefficient d s * Real.exp (Q.referenceLog s v)| ≤
      rowWeight F d * Real.exp (Q.referenceLog s v - G) + M := by
  rw [Q.dependent_agreement d v started lead.1]
  have near := expSum_near_leading (fun j => F.coefficient d j) (fun j => Q.referenceLog j v) s lead.2.2.2 gaps
  have split : ∑ j, F.coefficient d j * Real.exp (Q.referenceLog j v) + Q.referenceBackground v d -
      F.coefficient d s * Real.exp (Q.referenceLog s v) =
      (∑ j, F.coefficient d j * Real.exp (Q.referenceLog j v) - F.coefficient d s * Real.exp (Q.referenceLog s v)) +
        Q.referenceBackground v d := by ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add near bg)

/-- When the leading child is the next node, the gap after a dependent node is large. -/
theorem gap_of_next_leading (started : Q.start < v) {d e : Fin m} (lead : LeadingChild F d e) {M L : ℝ}
    (gaps : ∀ j, e < j → Real.log (2 * (rowWeight F d + 1) / F.coefficient d e) ≤
      Q.referenceLog e v - Q.referenceLog j v)
    (bg : |Q.referenceBackground v d| ≤ M)
    (large : expLevel (F.coefficient d e / 2) M L ≤ Q.referenceLog e v) :
    L ≤ Q.referenceLog d v - Q.referenceLog e v := by
  have cpos := lead.2.2.1
  have near := dependent_near_leading Q started lead gaps bg
  have small : rowWeight F d * Real.exp (Q.referenceLog e v -
      Real.log (2 * (rowWeight F d + 1) / F.coefficient d e)) ≤ F.coefficient d e / 2 * Real.exp (Q.referenceLog e v) := by
    rw [Real.exp_sub, Real.exp_log (by have := rowWeight_nonneg (F := F) d; positivity)]
    have w := rowWeight_nonneg (F := F) d
    have epos := Real.exp_pos (Q.referenceLog e v)
    rw [div_div_eq_mul_div, mul_div_assoc]
    have bound : rowWeight F d / (2 * (rowWeight F d + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc _ = F.coefficient d e * Real.exp (Q.referenceLog e v) * (rowWeight F d / (2 * (rowWeight F d + 1))) := by ring
      _ ≤ F.coefficient d e * Real.exp (Q.referenceLog e v) * (1 / 2) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
      _ = F.coefficient d e / 2 * Real.exp (Q.referenceLog e v) := by ring
  have beat := exp_beats (half_pos cpos) large
  have lower := (abs_le.mp near).1
  linarith

/-- After a dependent node followed by free nodes up to its leading child, with the caps small against the leading
child, the gap is large. -/
theorem gap_of_block_end (started : Q.start < v) {d e s : Fin m} (lead : LeadingChild F d s) {M L : ℝ}
    (gaps : ∀ j, s < j → Real.log (2 * (rowWeight F d + 1) / F.coefficient d s) ≤
      Q.referenceLog s v - Q.referenceLog j v)
    (bg : |Q.referenceBackground v d| ≤ M)
    (capped : Q.referenceLog e v - Q.referenceLog s v ≤ F.coefficient d s / 4 * Real.exp (Q.referenceLog s v))
    (large : expLevel (F.coefficient d s / 4) M L ≤ Q.referenceLog s v) :
    L ≤ Q.referenceLog d v - Q.referenceLog e v := by
  have cpos := lead.2.2.1
  have near := dependent_near_leading Q started lead gaps bg
  have small : rowWeight F d * Real.exp (Q.referenceLog s v -
      Real.log (2 * (rowWeight F d + 1) / F.coefficient d s)) ≤ F.coefficient d s / 2 * Real.exp (Q.referenceLog s v) := by
    rw [Real.exp_sub, Real.exp_log (by have := rowWeight_nonneg (F := F) d; positivity)]
    have w := rowWeight_nonneg (F := F) d
    have epos := Real.exp_pos (Q.referenceLog s v)
    rw [div_div_eq_mul_div, mul_div_assoc]
    have bound : rowWeight F d / (2 * (rowWeight F d + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc _ = F.coefficient d s * Real.exp (Q.referenceLog s v) * (rowWeight F d / (2 * (rowWeight F d + 1))) := by ring
      _ ≤ F.coefficient d s * Real.exp (Q.referenceLog s v) * (1 / 2) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
      _ = F.coefficient d s / 2 * Real.exp (Q.referenceLog s v) := by ring
  have beat := exp_beats (show 0 < F.coefficient d s / 4 by linarith) large
  have lower := (abs_le.mp near).1
  linarith

/-- The difference of the coefficient rows of a node and the next one. -/
def rowDifference (F : FlagSignature m k) (d e : Fin m) (j : Fin m) : ℝ := F.coefficient d j - F.coefficient e j

/-- The gap between two dependent nodes is the exponential sum with the difference of their rows, plus the difference
of their backgrounds. -/
theorem gap_of_dependents (started : Q.start < v) {d e : Fin m} (hd : d ∉ Set.range F.freeNode)
    (he : e ∉ Set.range F.freeNode) :
    Q.referenceLog d v - Q.referenceLog e v = ∑ j, rowDifference F d e j * Real.exp (Q.referenceLog j v) +
      (Q.referenceBackground v d - Q.referenceBackground v e) := by
  rw [Q.dependent_agreement d v started hd, Q.dependent_agreement e v started he]
  simp only [rowDifference, sub_mul, sum_sub_distrib]
  ring

/-- With a positive first nonzero difference of the rows, the gap between two dependent nodes is large. -/
theorem gap_of_positive_difference (started : Q.start < v) {d e p : Fin m} (hd : d ∉ Set.range F.freeNode)
    (he : e ∉ Set.range F.freeNode) (zero : ∀ j, j < p → rowDifference F d e j = 0)
    (positive : 0 < rowDifference F d e p) {M L : ℝ}
    (gaps : ∀ j, p < j → Real.log (2 * (∑ j, |rowDifference F d e j| + 1) / rowDifference F d e p) ≤
      Q.referenceLog p v - Q.referenceLog j v)
    (bgd : |Q.referenceBackground v d| ≤ M) (bge : |Q.referenceBackground v e| ≤ M)
    (large : expLevel (rowDifference F d e p / 2) (2 * M) L ≤ Q.referenceLog p v) :
    L ≤ Q.referenceLog d v - Q.referenceLog e v := by
  rw [gap_of_dependents Q started hd he]
  set S := ∑ j, |rowDifference F d e j|
  have Snn : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have near := expSum_near_leading (rowDifference F d e) (fun j => Q.referenceLog j v) p zero gaps
  have small : S * Real.exp (Q.referenceLog p v - Real.log (2 * (S + 1) / rowDifference F d e p)) ≤
      rowDifference F d e p / 2 * Real.exp (Q.referenceLog p v) := by
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    have epos := Real.exp_pos (Q.referenceLog p v)
    rw [div_div_eq_mul_div, mul_div_assoc]
    have bound : S / (2 * (S + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc _ = rowDifference F d e p * Real.exp (Q.referenceLog p v) * (S / (2 * (S + 1))) := by ring
      _ ≤ rowDifference F d e p * Real.exp (Q.referenceLog p v) * (1 / 2) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
      _ = rowDifference F d e p / 2 * Real.exp (Q.referenceLog p v) := by ring
  have beat := exp_beats (half_pos positive) large
  have lower := (abs_le.mp near).1
  have bgs : -(2 * M) ≤ Q.referenceBackground v d - Q.referenceBackground v e := by
    have := abs_le.mp bgd
    have := abs_le.mp bge
    linarith
  have X0 : 0 ≤ Q.referenceLog p v := by
    have : (0 : ℝ) ≤ expLevel (rowDifference F d e p / 2) (2 * M) L := by
      unfold expLevel
      have : 0 < rowDifference F d e p / 2 := half_pos positive
      positivity
    linarith
  linarith

/-- With a negative first nonzero difference of the rows, the gap between two dependent nodes is negative. -/
theorem gap_of_negative_difference (started : Q.start < v) {d e p : Fin m} (hd : d ∉ Set.range F.freeNode)
    (he : e ∉ Set.range F.freeNode) (zero : ∀ j, j < p → rowDifference F d e j = 0)
    (negative : rowDifference F d e p < 0) {M : ℝ}
    (gaps : ∀ j, p < j → Real.log (2 * (∑ j, |rowDifference F d e j| + 1) / -rowDifference F d e p) ≤
      Q.referenceLog p v - Q.referenceLog j v)
    (bgd : |Q.referenceBackground v d| ≤ M) (bge : |Q.referenceBackground v e| ≤ M)
    (large : expLevel (-rowDifference F d e p / 2) (2 * M) 1 ≤ Q.referenceLog p v) :
    Q.referenceLog d v - Q.referenceLog e v < 0 := by
  rw [gap_of_dependents Q started hd he]
  set S := ∑ j, |rowDifference F d e j|
  have Snn : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 < -rowDifference F d e p := neg_pos.mpr negative
  have near := expSum_near_leading (rowDifference F d e) (fun j => Q.referenceLog j v) p zero gaps
  have small : S * Real.exp (Q.referenceLog p v - Real.log (2 * (S + 1) / -rowDifference F d e p)) ≤
      -rowDifference F d e p / 2 * Real.exp (Q.referenceLog p v) := by
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    have epos := Real.exp_pos (Q.referenceLog p v)
    rw [div_div_eq_mul_div, mul_div_assoc]
    have bound : S / (2 * (S + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc _ = -rowDifference F d e p * Real.exp (Q.referenceLog p v) * (S / (2 * (S + 1))) := by ring
      _ ≤ -rowDifference F d e p * Real.exp (Q.referenceLog p v) * (1 / 2) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
      _ = -rowDifference F d e p / 2 * Real.exp (Q.referenceLog p v) := by ring
  have beat := exp_beats (half_pos pos) large
  have upper := (abs_le.mp near).2
  have bgs : Q.referenceBackground v d - Q.referenceBackground v e ≤ 2 * M := by
    have := abs_le.mp bgd
    have := abs_le.mp bge
    linarith
  have X0 : 0 ≤ Q.referenceLog p v := by
    have : (0 : ℝ) ≤ expLevel (-rowDifference F d e p / 2) (2 * M) 1 := by
      unfold expLevel
      have : 0 < -rowDifference F d e p / 2 := half_pos pos
      positivity
    linarith
  linarith

/-- With equal rows, the gap between two dependent nodes is the difference of the backgrounds. -/
theorem gap_of_equal_rows (started : Q.start < v) {d e : Fin m} (hd : d ∉ Set.range F.freeNode)
    (he : e ∉ Set.range F.freeNode) (same : ∀ j, rowDifference F d e j = 0) {M : ℝ}
    (bgd : |Q.referenceBackground v d| ≤ M) (bge : |Q.referenceBackground v e| ≤ M) :
    Q.referenceLog d v - Q.referenceLog e v ≤ 2 * M := by
  rw [gap_of_dependents Q started hd he]
  simp only [same, zero_mul, sum_const_zero, zero_add]
  have := abs_le.mp bgd
  have := abs_le.mp bge
  linarith

#print axioms dependent_near_leading
#print axioms gap_of_next_leading
#print axioms gap_of_block_end
#print axioms gap_of_positive_difference
#print axioms gap_of_negative_difference
#print axioms gap_of_equal_rows

end Hilbert16.CleanRoom.LeftSlack
