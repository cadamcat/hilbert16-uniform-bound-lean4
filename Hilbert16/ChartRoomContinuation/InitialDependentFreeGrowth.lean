import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialAffineGrowth
import Hilbert16.ChartRoomContinuation.InitialDependentFreeRelativeGap
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
/-! # Lower real growth across a dependent-to-free transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The cap comparisons place the free successor in the affine remainder.
The leading child then supplies half-gap growth.
Source: `02-flags.tex:419–424,470–492`. -/
theorem initialDependentFree_growth_exists
    {m k : ℕ} {F : FlagSignature m k} {i j lead : Fin m}
    (child : LeadingChild F i lead) (successor : i < j) (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ floor η : ℝ, 0 < η ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
      (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
      |P.referenceBackground u i| ≤ M → |deriv (fun v => P.referenceBackground v i) u| ≤ M →
      P.referenceLog j u - P.referenceLog lead u ≤ η * P.scale lead u →
      P.rate j u - P.rate lead u ≤ η * P.scale lead u * P.rate lead u →
      (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u := by
  obtain ⟨floor, η, positive, controls⟩ :=
    initialPath_dependent_free_affine_control_exists (j := j) child M backgroundCap
  let cost := 4 * coeffMass (F.coefficient i) / (3 * F.coefficient i lead)
  let rateFloor := max 2 (2 * cost)
  refine ⟨max floor rateFloor, η, positive, ?_⟩
  intro P u past logs gaps rates ordered bg bgRate freeGap freeSpeed
  have rateOne (l : Fin m) (after : i < l) : 1 ≤ P.rate l u := by
    have big := (le_max_left 2 _).trans ((le_max_right floor rateFloor).trans (logs l after))
    linarith only [rates l after, big]
  have costPaid : cost ≤ P.rate lead u := by
    have big := (le_max_right 2 _).trans ((le_max_right floor rateFloor).trans (logs lead child.2.1))
    linarith only [rates lead child.2.1, big]
  have freeNonnegative : 0 ≤ P.referenceLog j u :=
    (by norm_num : (0 : ℝ) ≤ 2).trans
      ((le_max_left 2 _).trans ((le_max_right floor rateFloor).trans (logs j successor)))
  obtain ⟨β, smooth, gap, control⟩ := controls P u past ((le_max_left _ _).trans (logs lead child.2.1))
    (fun s order => (le_max_left _ _).trans (gaps lead s child.2.1 order))
    (rateOne lead child.2.1) (rateOne j successor)
    (fun s order => ordered lead s child.2.1 order.le)
    (fun s order => zero_le_one.trans (rateOne s (child.2.1.trans_le order)))
    freeNonnegative bg bgRate freeGap freeSpeed
  have smoothLog (l : Fin m) : Smooth (P.referenceLog l) := fun r =>
    (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  have value : P.referenceLog i u - P.referenceLog j u = affSum (F.coefficient i) P.referenceLog β u :=
    gap.eq_of_nhds
  have rate : P.rate i u - P.rate j u = deriv (affSum (F.coefficient i) P.referenceLog β) u :=
    (deriv_sub (((smoothLog i) 1).differentiable (by norm_num) u)
      (((smoothLog j) 1).differentiable (by norm_num) u)).symm.trans gap.deriv_eq
  rw [value, rate]
  exact initialAffine_half_growth smoothLog smooth control costPaid

#print axioms initialDependentFree_growth_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
