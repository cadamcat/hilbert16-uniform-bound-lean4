import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialFreeDependentLogFloor
import Hilbert16.ChartRoomContinuation.InitialFreeRateFloor
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
/-! # Lower real growth across a free-to-dependent boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The squared free tower dominates the polylogarithmic rate of the
successor's leading chain. This gives a lower rate for the gap.
Source: `02-flags.tex:323–336,366–387,409–424`. -/
theorem initialFreeDependent_growth_exists {m k : ℕ} (F : FlagSignature m k)
    (M C : ℝ) (backgroundCap : 0 ≤ M) (p : ℕ) :
    ∃ floor : ℝ, ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      ∀ (l : Fin k) (j : Fin m), j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
      (∀ a : Fin k, 1 ≤ P.referenceLog (F.freeNode a) u) →
      (∀ s, F.freeNode l < s → floor ≤ P.referenceLog s u) →
      (∀ s t, F.freeNode l < s → s < t → floor ≤ P.referenceLog s u - P.referenceLog t u) →
      (∀ s, F.freeNode l < s → |P.referenceBackground u s| ≤ M) →
      P.rate j u ≤ C * P.referenceLog j u * plog p (P.referenceLog j u) →
      (P.referenceLog (F.freeNode l) u - P.referenceLog j u) / 2 ≤
        P.rate (F.freeNode l) u - P.rate j u := by
  obtain ⟨chainFloor, controls⟩ := initialFreeDependent_boundary_control_exists F M backgroundCap
  obtain ⟨powerFloor, power⟩ := eventually_atTop.mp (eventually_poly_le_exp C p)
  refine ⟨max chainFloor (Real.exp powerFloor), ?_⟩
  intro P rules u past l j adjacent dependent freeLogs logs gaps background upper
  obtain ⟨n, terminal, x, terminalAfter, xPositive, formula, bracket⟩ :=
    controls P rules u past l j adjacent dependent
      (fun s later => (le_max_left _ _).trans (logs s later))
      (fun s t later order => (le_max_left _ _).trans (gaps s t later order)) background
  have jAfter : F.freeNode l < j := by rw [Fin.lt_def, adjacent]; omega
  let f := P.referenceLog j u
  let T := (Real.exp^[n + 1]) (2 * P.referenceLog (F.freeNode terminal) u)
  have fPositive : 0 < f := (Real.exp_pos _).trans_le ((le_max_right _ _).trans (logs j jAfter))
  have leLog : powerFloor ≤ Real.log f := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log fPositive]
    exact (le_max_right _ _).trans (logs j jAfter)
  have polyBound : C * plog p f ≤ f := by
    simpa only [plog, Real.exp_log fPositive] using power (Real.log f) leLog
  have rateBound : P.rate j u ≤ f ^ 2 := by
    refine upper.trans ?_
    change C * f * plog p f ≤ f ^ 2
    rw [mul_comm C f, mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left polyBound fPositive.le
  have bracket' : f ≤ T / 2 := bracket
  have squareBound : f ^ 2 ≤ T ^ 2 / 4 := by
    have bound := pow_le_pow_left₀ fPositive.le bracket' 2
    nlinarith only [bound]
  have freeRate := initialPath_free_rate_ge_log P rules past freeLogs terminal
  have rateFloor := initialPath_tower_rate_ge_log P (F.freeNode l) terminal n x past
    (zero_le_one.trans (freeLogs terminal)) ((freeLogs terminal).trans freeRate) formula
  have value : P.referenceLog (F.freeNode l) u = T ^ 2 + x * Real.exp (u - P.anchor) := formula u past
  have slow := mul_nonneg xPositive.le (Real.exp_pos (u - P.anchor)).le
  change (P.referenceLog (F.freeNode l) u - f) / 2 ≤ P.rate (F.freeNode l) u - P.rate j u
  linarith only [value, slow, sq_nonneg T, fPositive, rateBound, squareBound, rateFloor]

#print axioms initialFreeDependent_growth_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
