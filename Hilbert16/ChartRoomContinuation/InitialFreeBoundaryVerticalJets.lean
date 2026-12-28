import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryGap
import Hilbert16.ChartRoomContinuation.InitialFreeBoundarySupply
import Hilbert16.ChartRoomContinuation.InitialVerticalTowerJets
import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets at the start of a dependent block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The selected free boundary logarithm satisfies the vertical jet bound
on its own slice. The finite leading chain makes the constants independent
of the witness in the free rule.
Source: `02-flags.tex:323–336,366–407`. -/
theorem initialFreeBoundary_vertical_jets_exists {m k : ℕ} (F : FlagSignature m k)
    {K : ℝ} (cap : 0 ≤ K) (N p : ℕ) (order : 1 ≤ N) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      ∀ (D : BandDetermination P) (l : Fin k) (j : Fin m),
        j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
        let i := F.freeNode l
        let U := initialVerticalSegment P i u
        (∀ w ∈ U, (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain) →
        (∀ s, i < s → floor ≤ P.referenceLog s u) →
        P.referenceLog i u / 2 ≤ P.rate i u →
        (∀ s, i < s → initialVerticalLog D s u 0 = (P.referenceLog s u : ℂ)) →
        (∀ s, i < s → VSm (initialVerticalLog D s u) U) →
        (∀ s, i < s → VJ N (K * P.referenceLog s u * plog p (P.referenceLog s u))
          (initialVerticalLog D s u) U) →
        VJ N (C * P.referenceLog i u * plog power (P.referenceLog i u))
          (initialVerticalLog D i u) U := by
  choose constant threshold exponent nonnegative tower using fun a : Fin m =>
    initialVerticalTower_jets_exists cap (by norm_num : (0 : ℝ) ≤ 4) N p (a.val + 1)
      order (Nat.succ_pos a.val)
  obtain ⟨floor, late⟩ := eventually_atTop.mp
    (eventually_all.mpr fun a : Fin m => eventually_ge_atTop (threshold a))
  let C := ∑ a : Fin m, constant a
  let power := ∑ a : Fin m, exponent a
  refine ⟨C, max 2 floor, power, Finset.sum_nonneg (fun a _ => nonnegative a), ?_⟩
  intro P rules u past D l j adjacent dependent i U inDomain floors rate atZero smooth jets
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  obtain ⟨length, chain, terminal, boundary⟩ := rule_boundary
    (GlobalFreeNodeRule.on_domain A q P B tuning l (rule l)) adjacent dependent
  obtain ⟨n, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero boundary.length_pos.ne'
  subst length
  have chainOrdered : StrictMono chain :=
    Fin.strictMono_iff_lt_succ.mpr fun r => (boundary.links r).2.1
  have lengthBound : n + 1 + 1 ≤ m := by
    simpa using Fintype.card_le_of_injective chain chainOrdered.injective
  let a : Fin m := ⟨n, by omega⟩
  have chainAfter : i < chain 0 := by
    change (F.freeNode l).val < (chain 0).val
    rw [boundary.chain_zero]
    exact Nat.lt_succ_self _
  have terminalAfter : i < F.freeNode terminal :=
    boundary.chain_last ▸ chainAfter.trans_le (chainOrdered.monotone (Fin.zero_le _))
  let f := P.referenceLog (F.freeNode terminal) u
  let x := Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[n]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  let T := (Real.exp^[n + 1]) (2 * f)
  let v := initialVerticalLog D (F.freeNode terminal) u
  have fLarge : max 2 floor ≤ f := floors _ terminalAfter
  have fTwo : 2 ≤ f := (le_max_left _ _).trans fLarge
  have xPositive : 0 < x := by
    simpa only [x, Nat.succ_eq_add_one, Nat.add_sub_cancel] using boundary.input_pos
  have reference : P.referenceLog i u = T ^ 2 + x * Real.exp (u - P.anchor) :=
    initialBoundary_referenceLog_formula boundary past
  have TLarge : 2 * f ≤ T := exp_iter_ge _ _
  have TFour : 4 ≤ T := by linarith only [TLarge, fTwo]
  have slow := mul_nonneg xPositive.le (Real.exp_pos (u - P.anchor)).le
  have rateCompare : T ≤ P.rate i u := by
    nlinarith only [reference, rate, TFour, slow,
      mul_nonneg (show 0 ≤ T by linarith only [TFour]) (sub_nonneg.mpr TFour)]
  have ratePositive : 0 < P.rate i u := by linarith only [rateCompare, TFour]
  have zero : (0 : ℝ) ∈ U := by
    change (0 : ℝ) ∈ Ioo (-(4 / P.rate i u)) (4 / P.rate i u)
    exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  have angular (w : ℝ) (hw : w ∈ U) : |w| * T ≤ 4 := by
    have size : |w| ≤ 4 / P.rate i u := (abs_lt.mpr hw).le
    exact (mul_le_mul_of_nonneg_left rateCompare (abs_nonneg _)).trans
      ((le_div_iff₀ ratePositive).mp size)
  have fOne : 1 ≤ f := (by norm_num : (1 : ℝ) ≤ 2).trans fTwo
  have twice : f ≤ 2 * f := by linarith only [fOne]
  have vJets : VJ N (K * (2 * f) * plog p (2 * f)) (fun w => 2 * v w) U := by
    refine ((jets _ terminalAfter).const_mul isOpen_Ioo (smooth _ terminalAfter) 2).mono ?_
    calc
      _ = K * (2 * f) * plog p f := by
        rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (plog_mono fOne twice p) (by positivity)
  have vZero : (fun w => (2 : ℂ) * v w) 0 = ((2 * f : ℝ) : ℂ) := by
    change 2 * initialVerticalLog D (F.freeNode terminal) u 0 = _
    rw [atZero _ terminalAfter]
    push_cast
    rfl
  have small : VJ N (constant a * (T ^ 2 + x * Real.exp (u - P.anchor)) *
      plog (exponent a) (T ^ 2 + x * Real.exp (u - P.anchor)))
      (fun w => ((Complex.exp^[n + 1]) (2 * v w)) ^ 2 + vexp x (u - P.anchor) w) U :=
    tower a (clock := u - P.anchor) zero
      (show threshold a ≤ 2 * f from (late _ ((le_max_right _ _).trans fLarge) a).trans twice)
      xPositive vZero ((smooth _ terminalAfter).const_mul 2) vJets angular
  have same : EqOn (initialVerticalLog D i u)
      (fun w => ((Complex.exp^[n + 1]) (2 * v w)) ^ 2 + vexp x (u - P.anchor) w) U := by
    intro w hw
    let z := (u : ℂ) + Complex.I * w
    have mem := inDomain w hw
    change D.logarithm (F.freeNode l) z = _
    rw [D.free_identity z mem.1 l, boundary.formula z mem.2, cexp_sq_iterate boundary.length_pos]
    have child : P.freeLog z terminal = v w := (D.free_identity z mem.1 terminal).symm
    rw [child]
    have clock : z - (P.anchor : ℂ) = ((u - P.anchor : ℝ) : ℂ) + Complex.I * w := by
      dsimp only [z]
      push_cast
      ring
    rw [clock] <;> rfl
  have bound := VJ.congr isOpen_Ioo same small
  rw [← reference] at bound
  refine bound.mono ?_
  have nodeOne : 1 ≤ P.referenceLog i u := by nlinarith only [reference, TFour, slow]
  have constLe : constant a ≤ C := Finset.single_le_sum (fun b _ => nonnegative b) (Finset.mem_univ _)
  have polyLe : exponent a ≤ power := Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right constLe (zero_le_one.trans nodeOne))
    (plog_mono_pow nodeOne polyLe) (plog_nonneg nodeOne _)
    (mul_nonneg ((nonnegative a).trans constLe) (zero_le_one.trans nodeOne))

#print axioms initialFreeBoundary_vertical_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
