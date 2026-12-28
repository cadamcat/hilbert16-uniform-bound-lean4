import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialDependentFreeRelativeGap
import Hilbert16.ChartRoomContinuation.InitialFreeDependentLogFloor
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
/-! # Comparisons of mixed adjacent gaps with their left logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At a free-to-dependent transition, the leading chain of the dependent
successor is dominated by the squared free tower. Source: `02-flags.tex:323–336,409–424`. -/
theorem initialFreeDependent_gap_comparison_exists {m k : ℕ} (F : FlagSignature m k)
    (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      ∀ (l : Fin k) (j : Fin m), j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
      (∀ s, F.freeNode l < s → floor ≤ P.referenceLog s u) →
      (∀ s t, F.freeNode l < s → s < t → floor ≤ P.referenceLog s u - P.referenceLog t u) →
      (∀ s, F.freeNode l < s → |P.referenceBackground u s| ≤ M) →
      1 ≤ P.referenceLog j u →
      (1 / 2 : ℝ) * P.referenceLog (F.freeNode l) u ≤
        P.referenceLog (F.freeNode l) u - P.referenceLog j u := by
  obtain ⟨floor, controls⟩ := initialFreeDependent_boundary_control_exists F M backgroundCap
  refine ⟨floor, ?_⟩
  intro P rules u past l j adjacent dependent logs gaps background one
  obtain ⟨n, terminal, x, _, xPositive, formula, bracket⟩ :=
    controls P rules u past l j adjacent dependent logs gaps background
  let T := (Real.exp^[n + 1]) (2 * P.referenceLog (F.freeNode terminal) u)
  have value : P.referenceLog (F.freeNode l) u = T ^ 2 + x * Real.exp (u - P.anchor) := formula u past
  have bound : P.referenceLog j u ≤ T / 2 := bracket
  have TOne : 1 ≤ T := by linarith only [one, bound]
  have tower : T ≤ T ^ 2 := by
    have product := mul_nonneg (sub_nonneg.mpr TOne) (zero_le_one.trans TOne)
    nlinarith only [product]
  have slow := mul_nonneg xPositive.le (Real.exp_pos (u - P.anchor)).le
  linarith only [value, bound, tower, slow]

/-- At a dependent-to-free transition, the lower affine bound for the gap
and the cap comparison bound the free logarithm by a multiple of that gap.
Source: `02-flags.tex:419–424,470–492`. -/
theorem initialDependentFree_gap_comparison_exists
    {m k : ℕ} {F : FlagSignature m k} {i j lead : Fin m}
    (child : LeadingChild F i lead) (successor : i < j) (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ floor η fraction : ℝ, 0 < η ∧ 0 < fraction ∧ fraction ≤ 1 ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
      (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
      |P.referenceBackground u i| ≤ M → |deriv (fun v => P.referenceBackground v i) u| ≤ M →
      P.referenceLog j u - P.referenceLog lead u ≤ η * P.scale lead u →
      P.rate j u - P.rate lead u ≤ η * P.scale lead u * P.rate lead u →
      fraction * P.referenceLog i u ≤ P.referenceLog i u - P.referenceLog j u := by
  obtain ⟨floor, η, ηPositive, controls⟩ :=
    initialPath_dependent_free_affine_control_exists (j := j) child M backgroundCap
  let a := 3 / 4 * F.coefficient i lead
  let b := 1 + η
  have aPositive : 0 < a := mul_pos (by norm_num) child.2.2.1
  have bPositive : 0 < b := add_pos one_pos ηPositive
  have sumPositive := add_pos aPositive bPositive
  refine ⟨max 2 floor, η, a / (a + b), ηPositive, div_pos aPositive sumPositive,
    (div_le_one sumPositive).mpr (le_add_of_nonneg_right bPositive.le), ?_⟩
  intro P u past logs gaps rates ordered background slope capValue capRate
  have rateOne (l : Fin m) (after : i < l) : 1 ≤ P.rate l u := by
    have big := (le_max_left 2 floor).trans (logs l after)
    linarith only [rates l after, big]
  have freeNonnegative : 0 ≤ P.referenceLog j u :=
    (by norm_num : (0 : ℝ) ≤ 2).trans ((le_max_left 2 floor).trans (logs j successor))
  obtain ⟨β, _, gap, control⟩ := controls P u past
    ((le_max_right _ _).trans (logs lead child.2.1))
    (fun s lt => (le_max_right _ _).trans (gaps lead s child.2.1 lt))
    (rateOne lead child.2.1) (rateOne j successor)
    (fun s lt => ordered lead s child.2.1 lt.le)
    (fun s after => zero_le_one.trans (rateOne s (child.2.1.trans_le after)))
    freeNonnegative background slope capValue capRate
  have lower : a * P.scale lead u ≤ P.referenceLog i u - P.referenceLog j u := by
    exact (affSum_bounds control).1.trans_eq gap.eq_of_nhds.symm
  have freeBound : P.referenceLog j u ≤ b * P.scale lead u := by
    have logBound : P.referenceLog lead u ≤ P.scale lead u := by
      change P.referenceLog lead u ≤ Real.exp (P.referenceLog lead u)
      linarith only [Real.add_one_le_exp (P.referenceLog lead u)]
    dsimp only [b]
    linarith only [logBound, capValue]
  have financed : a * P.referenceLog j u ≤ b * (P.referenceLog i u - P.referenceLog j u) := by
    calc
      _ ≤ a * (b * P.scale lead u) := mul_le_mul_of_nonneg_left freeBound aPositive.le
      _ = b * (a * P.scale lead u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower bPositive.le
  rw [div_mul_eq_mul_div, div_le_iff₀ sumPositive]
  nlinarith only [financed]

#print axioms initialFreeDependent_gap_comparison_exists
#print axioms initialDependentFree_gap_comparison_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
