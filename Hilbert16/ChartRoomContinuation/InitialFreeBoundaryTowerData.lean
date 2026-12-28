import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryGap
import Hilbert16.ChartRoomContinuation.InitialFreeBoundarySupply
import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
/-! # The real and vertical tower of a free boundary logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- One finite leading chain describes both the real boundary logarithm
and its chart continuation. Its terminal tower fits the left node's
vertical range. Source: `02-flags.tex:323–336,366–407,449–465`. -/
theorem initialFreeBoundary_tower_data {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (rules : FollowsFreeRules P) (D : BandDetermination P) (l : Fin k) (j : Fin m)
    (adjacent : j.val = (F.freeNode l).val + 1) (dependent : j ∉ Set.range F.freeNode)
    (u : ℝ) (past : P.start < u) (lower : P.referenceLog (F.freeNode l) u / 2 ≤ P.rate (F.freeNode l) u)
    (laterFloors : ∀ s, F.freeNode l < s → 2 ≤ P.referenceLog s u) :
    let i := F.freeNode l
    let U := initialVerticalSegment P i u
    (∀ w ∈ U, (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain) →
    ∃ (a : Fin m) (terminal : Fin k) (x : ℝ), i < F.freeNode terminal ∧ 0 < x ∧
      let f := P.referenceLog (F.freeNode terminal) u
      let T := (Real.exp^[a.val + 1]) (2 * f)
      let L := initialVerticalLog D (F.freeNode terminal) u
      P.referenceLog i u = T ^ 2 + x * Real.exp (u - P.anchor) ∧
      (∀ w ∈ U, |w| * T ≤ 4) ∧ (0 : ℝ) ∈ U ∧
      EqOn (initialVerticalLog D i u)
        (fun w => ((Complex.exp^[a.val + 1]) (2 * L w)) ^ 2 + vexp x (u - P.anchor) w) U := by
  intro i U inDomain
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
  have xPositive : 0 < x := by
    simpa only [x, Nat.succ_eq_add_one, Nat.add_sub_cancel] using boundary.input_pos
  have reference : P.referenceLog i u = T ^ 2 + x * Real.exp (u - P.anchor) :=
    initialBoundary_referenceLog_formula boundary past
  have TLarge : 2 * f ≤ T := exp_iter_ge _ _
  have TFour : 4 ≤ T := by linarith only [TLarge, laterFloors _ terminalAfter]
  have slow := mul_nonneg xPositive.le (Real.exp_pos (u - P.anchor)).le
  have rateCompare : T ≤ P.rate i u := by
    nlinarith only [reference, lower, TFour, slow,
      mul_nonneg (show 0 ≤ T by linarith only [TFour]) (sub_nonneg.mpr TFour)]
  have ratePositive : 0 < P.rate i u := by linarith only [rateCompare, TFour]
  have zero : (0 : ℝ) ∈ U := by
    change (0 : ℝ) ∈ Ioo (-(4 / P.rate i u)) (4 / P.rate i u)
    exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  have angular (w : ℝ) (hw : w ∈ U) : |w| * T ≤ 4 := by
    have size : |w| ≤ 4 / P.rate i u := (abs_lt.mpr hw).le
    exact (mul_le_mul_of_nonneg_left rateCompare (abs_nonneg _)).trans
      ((le_div_iff₀ ratePositive).mp size)
  refine ⟨a, terminal, x, terminalAfter, xPositive, reference, angular, zero, ?_⟩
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

#print axioms initialFreeBoundary_tower_data

end Hilbert16.FramePolynomial.ChartRoomAssembly
