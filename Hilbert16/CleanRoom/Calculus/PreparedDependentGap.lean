import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.AngularLeadingMass
import Hilbert16.PackageProofs.BackgroundSensitivity.LeadingDerivative
/-! # Leading terms for the real gaps of prepared dependent paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PackageProofs.BackgroundSensitivity

variable {m k : ℕ} {F : FlagSignature m k}

private theorem leadingSum_remainder
    (coeff term : Fin m → ℝ) (c : Fin m) {δ β M : ℝ} (hδ : 0 ≤ δ)
    (earlier : ∀ l, l < c → coeff l = 0)
    (tail : ∀ l, c < l → |term l| ≤ δ) (bg : |β| ≤ M) :
    |(∑ l, coeff l * term l) + β - coeff c * term c| ≤
      (∑ l, |coeff l|) * δ + M := by
  classical
  have split := Finset.add_sum_erase Finset.univ (fun l => coeff l * term l) (Finset.mem_univ c)
  have changeSum : (∑ l, coeff l * term l) + β - coeff c * term c =
      (∑ l ∈ Finset.univ.erase c, coeff l * term l) + β := by
    rw [← split]
    ring
  rw [changeSum]
  refine (abs_add_le _ _).trans (add_le_add ?_ bg)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ Finset.univ.erase c, |coeff l| * δ := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with prec | later
      · simp only [earlier l prec, abs_zero, zero_mul]
        exact le_rfl
      · exact mul_le_mul_of_nonneg_left (tail l later) (abs_nonneg _)
    _ ≤ (∑ l, |coeff l|) * δ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)) hδ

private theorem leadingExpRatio (P : FreePath F) (u : ℝ) {c l : Fin m} {ε : ℝ}
    (hε : 0 < ε) (gap : Real.log (1 / ε) ≤ P.referenceLog c u - P.referenceLog l u) :
    Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog c u) := by
  have ratio : Real.exp (P.referenceLog l u - P.referenceLog c u) ≤ ε := by
    calc
      _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv]
  calc
    _ = Real.exp (P.referenceLog l u - P.referenceLog c u) *
        Real.exp (P.referenceLog c u) := by rw [← Real.exp_add, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right ratio (Real.exp_pos _).le

/-- At a prepared real column the difference of two dependent equations
has its first nonzero coefficient at the same later scale in both the
value and the derivative. The next estimates use only the already ordered
later rates and their logarithmic gaps.
Source: `02-flags.tex:366–407,411–423,495–505`. -/
theorem FreePath.dependentGap_remainder (P : FreePath F) {i j c : Fin m} {u ε M N : ℝ}
    (started : P.start < u) (depI : i ∉ Set.range F.freeNode) (depJ : j ∉ Set.range F.freeNode)
    (hε : 0 < ε)
    (earlier : ∀ l, l < c → F.coefficient i l - F.coefficient j l = 0)
    (gaps : ∀ l, c < l → Real.log (1 / ε) ≤ P.referenceLog c u - P.referenceLog l u)
    (speed : 0 ≤ P.rate c u)
    (speeds : ∀ l, c < l → 0 ≤ P.rate l u ∧ P.rate l u ≤ P.rate c u)
    (value : |P.referenceBackground u i - P.referenceBackground u j| ≤ M)
    (derivative : |deriv (fun v => P.referenceBackground v i) u -
      deriv (fun v => P.referenceBackground v j) u| ≤ N) :
    let a := fun l => F.coefficient i l - F.coefficient j l
    let x := Real.exp (P.referenceLog c u)
    let T := ∑ l, |a l|
    |P.referenceLog i u - P.referenceLog j u - a c * x| ≤ T * (ε * x) + M ∧
    |P.rate i u - P.rate j u - a c * (x * P.rate c u)| ≤ T * (ε * (x * P.rate c u)) + N := by
  let a := fun l => F.coefficient i l - F.coefficient j l
  let e := fun l => Real.exp (P.referenceLog l u)
  have sum (x : Fin m → ℝ) :
      ∑ l, a l * x l = (∑ l, F.coefficient i l * x l) - (∑ l, F.coefficient j l * x l) := by
    simp only [a, sub_mul, Finset.sum_sub_distrib]
  have val : P.referenceLog i u - P.referenceLog j u =
      (∑ l, a l * e l) + (P.referenceBackground u i - P.referenceBackground u j) := by
    rw [sum]
    rw [P.dependent_agreement i u started depI, P.dependent_agreement j u started depJ]
    ring
  have rate : P.rate i u - P.rate j u =
      (∑ l, a l * (e l * P.rate l u)) +
        (deriv (fun v => P.referenceBackground v i) u - deriv (fun v => P.referenceBackground v j) u) := by
    rw [sum]
    rw [rate_eq_of_dependent P depI started, rate_eq_of_dependent P depJ started]
    ring
  have mild (l : Fin m) (hl : c < l) : e l ≤ ε * e c := leadingExpRatio P u hε (gaps l hl)
  have positive (l : Fin m) : 0 ≤ e l := (Real.exp_pos _).le
  have valueBound := leadingSum_remainder a e c (mul_nonneg hε.le (positive c)) earlier
    (fun l hl => by rw [abs_of_nonneg (positive l)]; exact mild l hl) value
  have speedBound := leadingSum_remainder a (fun l => e l * P.rate l u) c
    (mul_nonneg hε.le (mul_nonneg (positive c) speed)) earlier (fun l hl => by
      rw [abs_of_nonneg (mul_nonneg (positive l) (speeds l hl).1), ← mul_assoc]
      exact mul_le_mul (mild l hl) (speeds l hl).2 (speeds l hl).1
        (mul_nonneg hε.le (positive c))) derivative
  dsimp only
  constructor
  · rw [val]
    exact valueBound
  · rw [rate]
    exact speedBound

#print axioms FreePath.dependentGap_remainder

/-- Bound the remainder after the leading term of a dependent logarithm
and of its speed. The estimates use the already constructed logarithms
and speeds strictly below that child. Source: `02-flags.tex:366–387,409–424`. -/
theorem FreePath.dependentRow_remainder (P : FreePath F) {d c : Fin m} {u ε M N : ℝ}
    (started : P.start < u) (dep : d ∉ Set.range F.freeNode) (hε : 0 < ε)
    (earlier : ∀ l, l < c → F.coefficient d l = 0)
    (gaps : ∀ l, c < l → Real.log (1 / ε) ≤ P.referenceLog c u - P.referenceLog l u)
    (speed : 0 ≤ P.rate c u)
    (speeds : ∀ l, c < l → 0 ≤ P.rate l u ∧ P.rate l u ≤ P.rate c u)
    (value : |P.referenceBackground u d| ≤ M)
    (derivative : |deriv (fun v => P.referenceBackground v d) u| ≤ N) :
    let a := F.coefficient d
    let x := Real.exp (P.referenceLog c u)
    let T := ∑ l, |a l|
    |P.referenceLog d u - a c * x| ≤ T * (ε * x) + M ∧
    |P.rate d u - a c * (x * P.rate c u)| ≤ T * (ε * (x * P.rate c u)) + N := by
  let e := fun l => Real.exp (P.referenceLog l u)
  have tail (l : Fin m) (hl : c < l) : e l ≤ ε * e c := leadingExpRatio P u hε (gaps l hl)
  have eNonneg (l : Fin m) : 0 ≤ e l := (Real.exp_pos _).le
  constructor
  · rw [P.dependent_agreement d u started dep]
    exact leadingSum_remainder (F.coefficient d) e c (mul_nonneg hε.le (eNonneg c)) earlier
      (fun l hl => by rw [abs_of_nonneg (eNonneg l)]; exact tail l hl) value
  · rw [rate_eq_of_dependent P dep started]
    exact leadingSum_remainder (F.coefficient d) (fun l => e l * P.rate l u) c
      (mul_nonneg hε.le (mul_nonneg (eNonneg c) speed)) earlier (fun l hl => by
        rw [abs_of_nonneg (mul_nonneg (eNonneg l) (speeds l hl).1), ← mul_assoc]
        exact mul_le_mul (tail l hl) (speeds l hl).2 (speeds l hl).1
          (mul_nonneg hε.le (eNonneg c))) derivative

/-- At the dependent-to-free boundary, subtracting the first free row
adds its cap and terminal-logarithm budgets to the dependent remainder.
Source: `02-flags.tex:470–493`. -/
theorem FreePath.dependentToFree_remainder (P : FreePath F) {d e c : Fin m} {u M N δ : ℝ}
    (rowValue : |P.referenceLog d u - F.coefficient d c * P.scale c u| ≤ M)
    (rowRate : |P.rate d u - F.coefficient d c * (P.scale c u * P.rate c u)| ≤ N)
    (freeValue : 0 ≤ P.referenceLog e u ∧ P.referenceLog e u ≤ δ * P.scale c u)
    (freeRate : 0 ≤ P.rate e u ∧ P.rate e u ≤ δ * P.scale c u * P.rate c u) :
    |P.referenceLog d u - P.referenceLog e u - F.coefficient d c * P.scale c u| ≤
      M + δ * P.scale c u ∧
    |P.rate d u - P.rate e u - F.coefficient d c * (P.scale c u * P.rate c u)| ≤
      N + δ * P.scale c u * P.rate c u := by
  have subtract (x y a M' N' : ℝ) (row : |x - a| ≤ M') (small : 0 ≤ y ∧ y ≤ N') :
      |x - y - a| ≤ M' + N' := by
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add row (by simpa only [abs_of_nonneg small.1] using small.2))
  exact ⟨subtract _ _ _ _ _ rowValue freeValue, subtract _ _ _ _ _ rowRate freeRate⟩

/-- Once the value and rate remainders cost at most half their leading
terms, the adjacent real gap is increasing and its logarithmic derivative
is bounded by the first free row's speed. Source: `02-flags.tex:470–493`. -/
theorem FreePath.dependentToFree_rateRatio (P : FreePath F) {d e c : Fin m} {u : ℝ}
    (leading : 0 < F.coefficient d c) (speed : 0 < P.rate c u)
    (ordered : P.rate c u ≤ P.rate e u)
    (value : |P.referenceLog d u - P.referenceLog e u - F.coefficient d c * P.scale c u| ≤
      F.coefficient d c * P.scale c u / 2)
    (rate : |P.rate d u - P.rate e u - F.coefficient d c * (P.scale c u * P.rate c u)| ≤
      F.coefficient d c * (P.scale c u * P.rate c u) / 2) :
    let gap := P.referenceLog d u - P.referenceLog e u
    let speedGap := P.rate d u - P.rate e u
    0 < gap ∧ 0 < speedGap ∧
      P.rate c u / 3 ≤ speedGap / gap ∧ speedGap / gap ≤ 3 * P.rate e u := by
  let gap := P.referenceLog d u - P.referenceLog e u
  let speedGap := P.rate d u - P.rate e u
  let mass := F.coefficient d c * P.scale c u
  have massPositive : 0 < mass := mul_pos leading (Real.exp_pos _)
  change |gap - mass| ≤ mass / 2 at value
  have rate' : |speedGap - mass * P.rate c u| ≤ mass * P.rate c u / 2 := by
    simpa only [gap, speedGap, mass, mul_assoc] using rate
  obtain ⟨valueLower, valueUpper⟩ := abs_le.mp value
  obtain ⟨rateLower, rateUpper⟩ := abs_le.mp rate'
  have gapLower : mass / 2 ≤ gap := by linarith only [valueLower]
  have gapUpper : gap ≤ 3 * mass / 2 := by linarith only [valueUpper]
  have speedLower : mass * P.rate c u / 2 ≤ speedGap := by linarith only [rateLower]
  have speedUpper : speedGap ≤ 3 * (mass * P.rate c u) / 2 := by linarith only [rateUpper]
  have gapPositive := (half_pos massPositive).trans_le gapLower
  have ratePositive := (half_pos (mul_pos massPositive speed)).trans_le speedLower
  refine ⟨gapPositive, ratePositive, (le_div_iff₀ gapPositive).mpr ?_, ?_⟩
  · have scaled := mul_le_mul_of_nonneg_right gapUpper speed.le
    nlinarith only [scaled, speedLower]
  · apply (div_le_iff₀ gapPositive).mpr
    calc
      speedGap ≤ (3 * P.rate c u) * gap := by
        have scaled := mul_le_mul_of_nonneg_right gapLower speed.le
        nlinarith only [scaled, speedUpper]
      _ ≤ (3 * P.rate e u) * gap :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ordered (by norm_num)) gapPositive.le

#print axioms FreePath.dependentRow_remainder
#print axioms FreePath.dependentToFree_remainder
#print axioms FreePath.dependentToFree_rateRatio

end Hilbert16.CleanRoom
