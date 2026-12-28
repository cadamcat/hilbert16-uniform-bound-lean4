import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.LeadingDifference
/-! # Lower bounds for dependent logarithms and their differences -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- A common leading-log floor and later gap floor suffice for the value
estimate of an affine row. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialAffine_log_floor_exists {m : ℕ} (c : Fin m → ℝ) (lead : Fin m)
    (before : ∀ l, l < lead → c l = 0) (positive : 0 < c lead) (M target : ℝ) :
    ∃ floor : ℝ, ∀ (f : Fin m → ℝ) (β : ℝ), floor ≤ f lead →
      (∀ l, lead < l → floor ≤ f lead - f l) → |β| ≤ M →
      target ≤ (∑ l, c l * Real.exp (f l)) + β := by
  let budget := max 1 (max M target)
  have budgetPositive : 0 < budget := zero_lt_one.trans_le (le_max_left _ _)
  let valueFloor := Real.log (8 * budget / c lead)
  let separation := -Real.log (affRatio c lead)
  refine ⟨max valueFloor separation, ?_⟩
  intro f β value gaps background
  have expFloor := Real.exp_le_exp.mpr ((le_max_left valueFloor separation).trans value)
  rw [show Real.exp valueFloor = 8 * budget / c lead from Real.exp_log (by positivity)] at expFloor
  have funded : budget ≤ c lead / 8 * Real.exp (f lead) := by
    have bound := (div_le_iff₀ positive).mp expFloor
    linarith only [bound]
  have control : AffineHyp c (fun l _ => f l) (fun _ => β) lead 0 := by
    refine ⟨before, positive, ?_, ?_, ?_, ?_, ?_⟩
    · intro l later
      have sep := (le_max_right valueFloor separation).trans (gaps l later)
      have logs : f l ≤ f lead + Real.log (affRatio c lead) := by
        dsimp only [separation] at sep
        linarith only [sep]
      simpa only [Real.exp_add, Real.exp_log (affRatio_pos positive), mul_comm] using
        Real.exp_le_exp.mpr logs
    · simp only [deriv_const, implies_true, le_refl]
    · simp only [deriv_const, implies_true, le_refl]
    · exact background.trans ((le_max_left M target).trans ((le_max_right 1 _).trans funded))
    · simp only [deriv_const, abs_zero, mul_zero, le_refl]
  have lower := (affSum_bounds control).1
  change 3 / 4 * c lead * Real.exp (f lead) ≤ (∑ l, c l * Real.exp (f l)) + β at lower
  have pay := (le_max_right M target).trans ((le_max_right 1 _).trans funded)
  have nonnegative := mul_nonneg positive.le (Real.exp_pos (f lead)).le
  linarith only [lower, pay, nonnegative]

/-- A dependent logarithm has a common lower bound once the leading child
and its later gaps are sufficiently large. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialDependent_log_floor_exists {m k : ℕ} {F : FlagSignature m k} {i : Fin m}
    (dependent : i ∉ Set.range F.freeNode) (M target : ℝ) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      |P.referenceBackground u i| ≤ M → target ≤ P.referenceLog i u := by
  obtain ⟨lead, earlier, positive, before⟩ := F.leading i dependent
  obtain ⟨floor, bound⟩ := initialAffine_log_floor_exists (F.coefficient i) lead before positive M target
  refine ⟨floor, ?_⟩
  intro P u past logs gaps background
  rw [P.dependent_agreement i u past dependent]
  exact bound (fun l => P.referenceLog l u) (P.referenceBackground u i)
    (logs lead earlier) (fun l later => gaps lead l earlier later) background

/-- For two dependent nodes only the logs after the earlier node enter the
lower bound for their difference. Source: `02-flags.tex:366–387,409–424`. -/
theorem initialDependent_pair_log_floor_exists {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (order : i < j)
    (left : i ∉ Set.range F.freeNode) (right : j ∉ Set.range F.freeNode) (M target : ℝ) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      |P.referenceBackground u i| ≤ M → |P.referenceBackground u j| ≤ M →
      target ≤ P.referenceLog i u - P.referenceLog j u := by
  obtain ⟨lead, before, positive⟩ := exists_leading_difference A left right order
  have earlier : i < lead := by
    by_contra! h
    rw [F.triangular i lead h, F.triangular j lead (h.trans order.le), sub_self] at positive
    exact (lt_irrefl 0) positive
  let c (l : Fin m) := F.coefficient i l - F.coefficient j l
  obtain ⟨floor, bound⟩ := initialAffine_log_floor_exists c lead before positive (M + M) target
  refine ⟨floor, ?_⟩
  intro P u past logs gaps bgLeft bgRight
  rw [P.dependent_agreement i u past left, P.dependent_agreement j u past right]
  have estimate := bound (fun l => P.referenceLog l u)
    (P.referenceBackground u i - P.referenceBackground u j) (logs lead earlier)
    (fun l later => gaps lead l earlier later) ((abs_sub _ _).trans (add_le_add bgLeft bgRight))
  simp only [c, sub_mul, Finset.sum_sub_distrib] at estimate
  linarith only [estimate]

#print axioms initialAffine_log_floor_exists
#print axioms initialDependent_log_floor_exists
#print axioms initialDependent_pair_log_floor_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
