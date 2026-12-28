import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialAffineGapSpeed
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealCalc
/-! # The relative speed between consecutive dependent nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- For two consecutive dependent nodes the positive leading coefficient
of the row difference permits a common floor for the relative gap speed.
Source `02-flags.tex:366–385,409–424,493–501`. -/
theorem initialPath_dependent_relative_gap_exists
    {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) (i j : Fin m)
    (adjacent : i.val + 1 = j.val) (leftDependent : i ∉ Set.range F.freeNode)
    (rightDependent : j ∉ Set.range F.freeNode) (M : ℝ) (cap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, floor ≤ P.referenceLog l u) →
      (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, 1 ≤ P.rate l u) → (∀ l s, l ≤ s → P.rate s u ≤ P.rate l u) →
      (∀ l, |P.referenceBackground u l| ≤ M) →
      (∀ l, |deriv (fun v => P.referenceBackground v l) u| ≤ M) →
      (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ 2 * P.rate j u := by
  have lt : i < j := by rw [Fin.lt_def]; omega
  obtain ⟨lead, before, leadPositive⟩ := exists_leading_difference A leftDependent rightDependent lt
  let c (l : Fin m) := F.coefficient i l - F.coefficient j l
  have leadOrder : j ≤ lead := by
    by_contra! h
    have left : lead ≤ i := by
      rw [Fin.lt_def] at h
      rw [Fin.le_def]
      omega
    rw [F.triangular i lead left, F.triangular j lead h.le, sub_zero] at leadPositive
    exact (lt_irrefl 0) leadPositive
  have cPositive : 0 < c lead := leadPositive
  have ratioPositive := affRatio_pos (c := c) cPositive
  let logFloor := Real.log (16 * (M + 1) / c lead)
  let gapFloor := -(Real.log (affRatio c lead))
  refine ⟨max logFloor gapFloor, ?_⟩
  intro P u late references gaps rates ordered background backgroundRate
  let β (v : ℝ) := P.referenceBackground v i - P.referenceBackground v j
  have smoothBg (l : Fin m) : Smooth (fun v => P.referenceBackground v l) := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
  have smoothβ : Smooth β := (smoothBg i).sub (smoothBg j)
  have gap : (fun v => P.referenceLog i v - P.referenceLog j v) =ᶠ[𝓝 u]
      affSum c P.referenceLog β := by
    filter_upwards [Ioi_mem_nhds late] with v hv
    rw [P.dependent_agreement i v hv leftDependent, P.dependent_agreement j v hv rightDependent]
    simp only [affSum, c, β, sub_mul, Finset.sum_sub_distrib]
    ring
  have scaleBound : 16 * (M + 1) / c lead ≤ Real.exp (P.referenceLog lead u) := by
    have h := Real.exp_le_exp.mpr ((le_max_left logFloor gapFloor).trans (references lead))
    rwa [show Real.exp logFloor = 16 * (M + 1) / c lead from Real.exp_log (by positivity)] at h
  have remainderBudget : 2 * M ≤ c lead / 8 * Real.exp (P.referenceLog lead u) := by
    have h := mul_le_mul_of_nonneg_left scaleBound (show 0 ≤ c lead / 8 by positivity)
    rw [show c lead / 8 * (16 * (M + 1) / c lead) = 2 * (M + 1) by
      field_simp [cPositive.ne']
      ring] at h
    linarith
  have control : AffineHyp c P.referenceLog β lead u := by
    refine ⟨before, cPositive, ?_, fun l h => ordered _ _ h.le, fun l _ => zero_le_one.trans (rates l),
      ?_, ?_⟩
    · intro l hl
      have threshold := (le_max_right logFloor gapFloor).trans (gaps lead l hl)
      have h := Real.exp_le_exp.mpr (show P.referenceLog l u - P.referenceLog lead u ≤
        Real.log (affRatio c lead) by dsimp [gapFloor] at threshold; linarith)
      rw [Real.exp_sub, Real.exp_log ratioPositive] at h
      exact (div_le_iff₀ (Real.exp_pos _)).mp h
    · exact ((abs_sub _ _).trans (add_le_add (background i) (background j))).trans
        (by linarith only [remainderBudget])
    · have diff : deriv β u = deriv (fun v => P.referenceBackground v i) u -
          deriv (fun v => P.referenceBackground v j) u :=
        deriv_sub (((smoothBg i) 1).differentiable (by norm_num) u)
          (((smoothBg j) 1).differentiable (by norm_num) u)
      rw [diff, ← mul_assoc]
      calc
        _ ≤ M + M := (abs_sub _ _).trans (add_le_add (backgroundRate i) (backgroundRate j))
        _ ≤ c lead / 8 * Real.exp (P.referenceLog lead u) := by linarith only [remainderBudget]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (rates lead)
  exact (initialPath_affine_relative_gap P i j lead smoothβ gap control).trans
    (mul_le_mul_of_nonneg_left (ordered _ _ leadOrder) (by norm_num))

#print axioms initialPath_dependent_relative_gap_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
