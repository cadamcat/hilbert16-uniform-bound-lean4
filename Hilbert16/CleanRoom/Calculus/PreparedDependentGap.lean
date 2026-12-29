import Hilbert16.CleanRoom.Calculus.AngularLeadingMass
/-! # Leading terms for the real gaps of prepared dependent paths -/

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

end Hilbert16.CleanRoom
