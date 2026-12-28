import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialAffineGapSpeed
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
/-! # The relative speed at a dependent-to-free transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- If the free span from the successor to the leading child has the two
cap comparisons, its value and rate fit in the affine remainder. The floor
and required cap tolerance depend only on the coefficient row and common
background bound. Source `02-flags.tex:419–424,470–492`. -/
theorem initialPath_dependent_free_affine_control_exists
    {m k : ℕ} {F : FlagSignature m k} {i j lead : Fin m}
    (child : LeadingChild F i lead) (M : ℝ) (cap : 0 ≤ M) :
    ∃ floor η : ℝ, 0 < η ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
      floor ≤ P.referenceLog lead u →
      (∀ l, lead < l → floor ≤ P.referenceLog lead u - P.referenceLog l u) →
      1 ≤ P.rate lead u → 1 ≤ P.rate j u →
      (∀ l, lead < l → P.rate l u ≤ P.rate lead u) → (∀ l, lead ≤ l → 0 ≤ P.rate l u) →
      0 ≤ P.referenceLog j u →
      |P.referenceBackground u i| ≤ M → |deriv (fun v => P.referenceBackground v i) u| ≤ M →
      P.referenceLog j u - P.referenceLog lead u ≤ η * P.scale lead u →
      P.rate j u - P.rate lead u ≤ η * P.scale lead u * P.rate lead u →
      ∃ β : ℝ → ℝ, Smooth β ∧
        (fun v => P.referenceLog i v - P.referenceLog j v) =ᶠ[𝓝 u]
          affSum (F.coefficient i) P.referenceLog β ∧
        AffineHyp (F.coefficient i) P.referenceLog β lead u := by
  let c := F.coefficient i
  have leadPositive : 0 < c lead := child.2.2.1
  let η := c lead / 32
  have ηPositive : 0 < η := by dsimp [η]; positivity
  have ratioPositive := affRatio_pos (c := c) leadPositive
  obtain ⟨linearFloor, linear⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (1 / η) 1)
  let expFloor := Real.log ((M + 1) / η)
  let gapFloor := -(Real.log (affRatio c lead))
  refine ⟨max (max expFloor linearFloor) gapFloor, η, ηPositive, ?_⟩
  intro P u late reference gaps leadRate jRate ordered nonnegative freeNonnegative bg bgRate freeGap freeSpeed
  let β (v : ℝ) := P.referenceBackground v i - P.referenceLog j v
  have smoothBg : Smooth (fun v => P.referenceBackground v i) := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth i).of_le (by exact_mod_cast le_top)
  have smoothFree : Smooth (P.referenceLog j) := fun r =>
    (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  have smoothβ : Smooth β := smoothBg.sub smoothFree
  have gap : (fun v => P.referenceLog i v - P.referenceLog j v) =ᶠ[𝓝 u]
      affSum c P.referenceLog β := by
    filter_upwards [Ioi_mem_nhds late] with v hv
    rw [P.dependent_agreement i v hv child.1]
    simp only [affSum, c, β]
    ring
  have pay : M + 1 ≤ η * P.scale lead u := by
    have h := Real.exp_le_exp.mpr ((le_max_left expFloor linearFloor).trans
      ((le_max_left _ gapFloor).trans reference))
    rw [show Real.exp expFloor = (M + 1) / η from Real.exp_log (by positivity)] at h
    simpa only [FreePath.scale, mul_comm] using (div_le_iff₀ ηPositive).mp h
  have linearPay : P.referenceLog lead u ≤ η * P.scale lead u := by
    have h := linear (P.referenceLog lead u)
      ((le_max_right expFloor linearFloor).trans ((le_max_left _ gapFloor).trans reference))
    rw [pow_one, one_div, ← div_eq_inv_mul] at h
    have bound := (div_le_iff₀ ηPositive).mp h
    change P.referenceLog lead u ≤ η * Real.exp (P.referenceLog lead u)
    linarith only [bound]
  have valueFree : |P.referenceLog j u| ≤ 2 * (η * P.scale lead u) := by
    rw [abs_of_nonneg freeNonnegative]
    linarith only [freeGap, linearPay]
  have speedFree : |P.rate j u| ≤ 2 * (η * P.scale lead u * P.rate lead u) := by
    rw [abs_of_nonneg (zero_le_one.trans jRate)]
    have h := mul_le_mul_of_nonneg_right pay (zero_le_one.trans leadRate)
    have h' := mul_le_mul_of_nonneg_right cap (zero_le_one.trans leadRate)
    nlinarith only [freeSpeed, h, h']
  have scaleNonnegative : 0 ≤ P.scale lead u := (Real.exp_pos _).le
  have rateNonnegative : 0 ≤ P.rate lead u := zero_le_one.trans leadRate
  have control : AffineHyp c P.referenceLog β lead u := by
    refine ⟨child.2.2.2, leadPositive, ?_, ordered, nonnegative, ?_, ?_⟩
    · intro l hl
      have threshold := (le_max_right _ gapFloor).trans (gaps l hl)
      have h := Real.exp_le_exp.mpr (show P.referenceLog l u - P.referenceLog lead u ≤
        Real.log (affRatio c lead) by dsimp [gapFloor] at threshold; linarith)
      rw [Real.exp_sub, Real.exp_log ratioPositive] at h
      exact (div_le_iff₀ (Real.exp_pos _)).mp h
    · have h := (abs_sub _ _).trans (add_le_add bg valueFree)
      change |β u| ≤ M + 2 * (η * P.scale lead u) at h
      change |β u| ≤ c lead / 8 * P.scale lead u
      dsimp only [η] at h pay
      nlinarith only [h, pay, mul_nonneg leadPositive.le scaleNonnegative]
    · have diff : deriv β u = deriv (fun v => P.referenceBackground v i) u - P.rate j u :=
        deriv_sub ((smoothBg 1).differentiable (by norm_num) u)
          ((smoothFree 1).differentiable (by norm_num) u)
      rw [diff]
      have h := (abs_sub _ _).trans (add_le_add bgRate speedFree)
      have payM : M ≤ η * P.scale lead u * P.rate lead u :=
        (show M ≤ η * P.scale lead u by linarith only [pay]).trans
          (le_mul_of_one_le_right (mul_nonneg ηPositive.le scaleNonnegative) leadRate)
      change _ ≤ c lead / 8 * (P.scale lead u * P.rate lead u)
      dsimp only [η] at h payM
      nlinarith only [h, payM, mul_nonneg leadPositive.le (mul_nonneg scaleNonnegative rateNonnegative)]
  exact ⟨β, smoothβ, gap, control⟩

/-- The gap to a free successor has controlled relative speed when the
original cap comparison bounds the intervening free gaps.
Source: `02-flags.tex:419–424,470–492`. -/
theorem initialPath_dependent_free_relative_gap_exists
    {m k : ℕ} {F : FlagSignature m k} {i j lead : Fin m}
    (child : LeadingChild F i lead) (leadOrder : j ≤ lead) (M : ℝ) (cap : 0 ≤ M) :
    ∃ floor η : ℝ, 0 < η ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, floor ≤ P.referenceLog l u) →
      (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, 1 ≤ P.rate l u) → (∀ l s, l ≤ s → P.rate s u ≤ P.rate l u) →
      0 ≤ P.referenceLog j u →
      |P.referenceBackground u i| ≤ M → |deriv (fun v => P.referenceBackground v i) u| ≤ M →
      P.referenceLog j u - P.referenceLog lead u ≤ η * P.scale lead u →
      P.rate j u - P.rate lead u ≤ η * P.scale lead u * P.rate lead u →
      (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ 2 * P.rate j u := by
  obtain ⟨floor, η, positive, estimate⟩ := initialPath_dependent_free_affine_control_exists (j := j) child M cap
  refine ⟨floor, η, positive, ?_⟩
  intro P u late references gaps rates ordered freeNonnegative bg bgRate freeGap freeSpeed
  obtain ⟨β, smooth, gap, control⟩ := estimate P u late (references lead) (gaps lead) (rates lead) (rates j)
    (fun s order => ordered lead s order.le) (fun s _ => zero_le_one.trans (rates s))
    freeNonnegative bg bgRate freeGap freeSpeed
  exact (initialPath_affine_relative_gap P i j lead smooth gap control).trans
    (mul_le_mul_of_nonneg_left (ordered _ _ leadOrder) (by norm_num))

#print axioms initialPath_dependent_free_affine_control_exists
#print axioms initialPath_dependent_free_relative_gap_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
