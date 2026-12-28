import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialDependentLogFloors
import Hilbert16.FlagPaths.TowerCompare
/-! # A lower bound from a dependent node to its free successor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The gap to the free successor is large when the excess above the leading
child is a sufficiently small fraction of that child's scale.
Source: `02-flags.tex:419–424,470–492`. -/
theorem initialDependentFree_log_floor_exists
    {m k : ℕ} {F : FlagSignature m k} {i j lead : Fin m}
    (child : LeadingChild F i lead) (M target : ℝ) :
    ∃ (floor η : ℝ), 0 < η ∧ ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ l, i < l → floor ≤ P.referenceLog l u) →
      (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
      |P.referenceBackground u i| ≤ M →
      P.referenceLog j u - P.referenceLog lead u ≤ η * P.scale lead u →
      target ≤ P.referenceLog i u - P.referenceLog j u := by
  classical
  let c := F.coefficient i
  let η := c lead / 4
  have cPositive : 0 < c lead := child.2.2.1
  have ηPositive : 0 < η := by dsimp [η]; positivity
  let c' (l : Fin m) := c l - if l = lead then c lead / 2 else 0
  have before (l : Fin m) (earlier : l < lead) : c' l = 0 := by
    simp only [c', ite_eq_right earlier.ne, sub_zero, c, child.2.2.2 l earlier]
  have positive : 0 < c' lead := by
    change 0 < c lead - (if lead = lead then c lead / 2 else 0)
    rw [ite_eq_left rfl]
    linarith only [cPositive]
  obtain ⟨floor, affine⟩ := initialAffine_log_floor_exists c' lead before positive M target
  obtain ⟨linearFloor, linear⟩ := eventually_atTop.mp (eventually_poly_le_exp (1 / η) 1)
  refine ⟨max floor linearFloor, η, ηPositive, ?_⟩
  intro P u past logs gaps background cap
  have value := affine (fun l => P.referenceLog l u) (P.referenceBackground u i)
    ((le_max_left _ _).trans (logs lead child.2.1))
    (fun l later => (le_max_left _ _).trans (gaps lead l child.2.1 later)) background
  have split : (∑ l, c' l * Real.exp (P.referenceLog l u)) =
      (∑ l, c l * Real.exp (P.referenceLog l u)) - c lead / 2 * P.scale lead u := by
    simp only [c', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, FreePath.scale]
  rw [split] at value
  have growth := linear (P.referenceLog lead u) ((le_max_right _ _).trans (logs lead child.2.1))
  rw [pow_one, one_div, ← div_eq_inv_mul] at growth
  have small : P.referenceLog lead u ≤ η * P.scale lead u := by
    change P.referenceLog lead u ≤ η * Real.exp (P.referenceLog lead u)
    linarith only [(div_le_iff₀ ηPositive).mp growth]
  rw [P.dependent_agreement i u past child.1]
  have freeBound : P.referenceLog j u ≤ c lead / 2 * P.scale lead u := by
    dsimp only [η] at cap small
    linarith only [cap, small]
  change target ≤ (∑ l, c l * Real.exp (P.referenceLog l u)) +
    P.referenceBackground u i - P.referenceLog j u
  linarith only [value, freeBound]

#print axioms initialDependentFree_log_floor_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
