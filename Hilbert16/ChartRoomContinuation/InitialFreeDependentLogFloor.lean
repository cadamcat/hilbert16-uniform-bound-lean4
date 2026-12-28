import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialBoundaryChainBounds
import Hilbert16.ChartRoomContinuation.InitialBoundaryLinkBounds
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryGap
import Hilbert16.ChartRoomContinuation.InitialFreeBoundarySupply
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
/-! # A logarithm-gap floor at the start of a dependent block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The free boundary formula and the upper bound along the leading chain
come from the same boundary rule. Source: `02-flags.tex:323–336,409–424`. -/
theorem initialFreeDependent_boundary_control_exists {m k : ℕ} (F : FlagSignature m k)
    (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      ∀ (l : Fin k) (j : Fin m), j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
      (∀ s, F.freeNode l < s → floor ≤ P.referenceLog s u) →
      (∀ s t, F.freeNode l < s → s < t → floor ≤ P.referenceLog s u - P.referenceLog t u) →
      (∀ s, F.freeNode l < s → |P.referenceBackground u s| ≤ M) →
      ∃ (n : ℕ) (terminal : Fin k) (x : ℝ), F.freeNode l < F.freeNode terminal ∧ 0 < x ∧
        (∀ v, P.start < v → P.referenceLog (F.freeNode l) v =
          ((Real.exp^[n + 1]) (2 * P.referenceLog (F.freeNode terminal) v)) ^ 2 +
            x * Real.exp (v - P.anchor)) ∧
        P.referenceLog j u ≤ (Real.exp^[n + 1]) (2 * P.referenceLog (F.freeNode terminal) u) / 2 := by
  obtain ⟨a, b, linkFloor, aPositive, bNonnegative, linkBound⟩ :=
    initialPath_leading_link_later_bounds_exists F M backgroundCap
  obtain ⟨chainFloor, chainBound⟩ := initialBoundary_chain_bounds aPositive bNonnegative
  let floor := max linkFloor chainFloor
  refine ⟨floor, ?_⟩
  intro P rules u past l j adjacent dependent logs gaps background
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  obtain ⟨length, chain, terminal, boundary⟩ := rule_boundary
    (GlobalFreeNodeRule.on_domain A q P B tuning l (rule l)) adjacent dependent
  have lengthPositive := boundary.length_pos
  obtain ⟨n, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero lengthPositive.ne'
  subst length
  have chainZero : chain 0 = j := Fin.ext (boundary.chain_zero.trans adjacent.symm)
  have afterZero : F.freeNode l < chain 0 := by
    rw [chainZero, Fin.lt_def, adjacent]
    omega
  have ordered : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun r => (boundary.links r).2.1
  have after (r : Fin (n + 1 + 1)) : F.freeNode l < chain r :=
    afterZero.trans_le (ordered.monotone (Fin.zero_le r))
  have terminalAfter : F.freeNode l < F.freeNode terminal := boundary.chain_last ▸ after (Fin.last (n + 1))
  let f := P.referenceLog (F.freeNode terminal) u
  let x := Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[n]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  have xPositive : 0 < x := by
    simpa only [x, Nat.succ_eq_add_one, Nat.add_sub_cancel] using boundary.input_pos
  let s (r : ℕ) := P.referenceLog (chain ⟨min r (n + 1), by omega⟩) u
  have sZero : s 0 = P.referenceLog j u := by simp [s, chainZero]
  have sEnd : s (n + 1) = f := by
    simpa only [s, min_self, Fin.last, f] using congrArg (fun r => P.referenceLog r u) boundary.chain_last
  have link (r : ℕ) (hr : r < n + 1) : a * Real.exp (s (r + 1)) ≤ s r ∧
      s r ≤ b * Real.exp (s (r + 1)) := by
    let i : Fin (n + 1) := ⟨r, hr⟩
    have bounds := linkBound P u past (chain i.castSucc) (chain i.succ) (boundary.links i)
      ((le_max_left _ _).trans (logs _ (after _)))
      (fun t later => (le_max_left _ _).trans (gaps _ t (after _) later))
      (background _ (after _))
    simpa only [i, s, min_eq_left (show r ≤ n + 1 by omega), min_eq_left (show r + 1 ≤ n + 1 by omega),
      Fin.castSucc_mk, Fin.succ_mk, FreePath.scale] using bounds
  have chainReady : chainFloor ≤ s (n + 1) := by
    rw [sEnd]
    exact (le_max_right _ _).trans (logs _ terminalAfter)
  have bracket := (chainBound s (n + 1) chainReady link (n + 1) le_rfl).2
  rw [Nat.sub_self, sZero, sEnd] at bracket
  exact ⟨n, terminal, x, terminalAfter, xPositive,
    fun _ hv => initialBoundary_referenceLog_formula boundary hv, bracket⟩

/-- The free logarithm at the beginning of a dependent block dominates the
upper exponential estimate for the leading chain of its successor.
Source: `02-flags.tex:323–336,409–424`. -/
theorem initialFreeDependent_log_floor_exists {m k : ℕ} (F : FlagSignature m k)
    (M target : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      ∀ (l : Fin k) (j : Fin m), j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
      (∀ s, F.freeNode l < s → floor ≤ P.referenceLog s u) →
      (∀ s t, F.freeNode l < s → s < t → floor ≤ P.referenceLog s u - P.referenceLog t u) →
      (∀ s, F.freeNode l < s → |P.referenceBackground u s| ≤ M) →
      target ≤ P.referenceLog (F.freeNode l) u - P.referenceLog j u := by
  obtain ⟨chainFloor, controls⟩ := initialFreeDependent_boundary_control_exists F M backgroundCap
  refine ⟨max chainFloor (max 1 target), ?_⟩
  intro P rules u past l j adjacent dependent logs gaps background
  obtain ⟨n, terminal, x, terminalAfter, xPositive, formula, bracket⟩ :=
    controls P rules u past l j adjacent dependent
      (fun s later => (le_max_left _ _).trans (logs s later))
      (fun s t later order => (le_max_left _ _).trans (gaps s t later order)) background
  let f := P.referenceLog (F.freeNode terminal) u
  let T := (Real.exp^[n + 1]) (2 * f)
  have value : P.referenceLog (F.freeNode l) u = T ^ 2 + x * Real.exp (u - P.anchor) := formula u past
  have towerLarge : 2 * f ≤ T := exp_iter_ge _ _
  have fOne : 1 ≤ f := (le_max_left _ _).trans ((le_max_right _ _).trans (logs _ terminalAfter))
  have fTarget : target ≤ f := (le_max_right _ _).trans ((le_max_right _ _).trans (logs _ terminalAfter))
  have towerOne : 1 ≤ T := by linarith only [towerLarge, fOne]
  have towerSq : T ≤ T ^ 2 := by
    simpa only [one_mul, pow_two] using (mul_le_mul_of_nonneg_right towerOne (zero_le_one.trans towerOne))
  have slow := mul_nonneg xPositive.le (Real.exp_pos (u - P.anchor)).le
  change P.referenceLog j u ≤ T / 2 at bracket
  linarith only [bracket, value, slow, towerLarge, towerSq, fTarget]

#print axioms initialFreeDependent_boundary_control_exists
#print axioms initialFreeDependent_log_floor_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
