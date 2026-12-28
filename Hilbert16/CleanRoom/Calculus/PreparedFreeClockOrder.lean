import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerRule
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The real free clocks preserve their paid backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

private theorem entireCap_monotone_y (x : ℝ) :
    MonotoneOn (fun y : ℝ => y * (1 - Real.exp (-(x / y)))) (Ioi 0) := by
  let g (y : ℝ) := y * (1 - Real.exp (-(x / y)))
  have derivative (y : ℝ) (positive : 0 < y) : HasDerivAt g
      (1 - Real.exp (-(x / y)) - (x / y) * Real.exp (-(x / y))) y := by
    have d := (hasDerivAt_const y x).div (hasDerivAt_id y) positive.ne'
    change HasDerivAt (fun v : ℝ => x / v) ((0 * y - x * 1) / y ^ 2) y at d
    have ratio : HasDerivAt (fun v => x / v) (-(x / y ^ 2)) y := by
      simpa only [zero_mul, zero_sub, mul_one, neg_div] using d
    have h := (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub ratio.neg.exp)
    change HasDerivAt g (1 * (1 - Real.exp (-(x / y))) +
      y * (0 - Real.exp (-(x / y)) * -(-(x / y ^ 2)))) y at h
    apply h.congr_deriv
    field_simp [positive.ne'] <;> ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun y hy =>
    (derivative y hy).continuousAt.continuousWithinAt) ?_ ?_
  · simpa only [isOpen_Ioi.interior_eq] using
      (show DifferentiableOn ℝ g (Ioi 0) from fun y hy => (derivative y hy).differentiableAt.differentiableWithinAt)
  · intro y hy
    rw [isOpen_Ioi.interior_eq] at hy
    rw [(derivative y hy).deriv]
    have estimate := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x / y)) (Real.exp_pos (-(x / y))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at estimate
    linarith only [estimate]

private theorem entireCap_monotone_x {y x x' : ℝ} (yPositive : 0 < y) (order : x ≤ x') :
    y * (1 - Real.exp (-(x / y))) ≤ y * (1 - Real.exp (-(x' / y))) := by
  have move := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right order yPositive.le))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left move 1) yPositive.le

/-- Each real free reference is increasing on its actual ray, with
no variation of the selected cap constants or the anchor. Consequently
a tested column after the paid backstep has at least that backstep's
terminal logarithm. Source: `02-flags.tex:289–336,426–467`. -/
theorem FreePath.monotoneOn_freeReferenceLog {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) (l : Fin k) :
    MonotoneOn (P.referenceLog (F.freeNode l)) (Ioi P.start) := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  have original : FollowsFreeRules P := ⟨A, q, B, tuning, rule⟩
  suffices all : ∀ depth (i : Fin k), m - (F.freeNode i).val = depth →
      MonotoneOn (P.referenceLog (F.freeNode i)) (Ioi P.start) from all _ l rfl
  intro depth
  induction depth using Nat.strong_induction_on with
  | h depth earlier =>
    intro i hi s hs t ht order
    have later (j : Fin k) (after : F.freeNode i < F.freeNode j) :
        P.referenceLog (F.freeNode j) s ≤ P.referenceLog (F.freeNode j) t := by
      have small : m - (F.freeNode j).val < depth := by
        have := Fin.lt_def.mp after
        have := (F.freeNode j).isLt
        omega
      exact earlier _ small j rfl hs ht order
    have uncapped (x : ℝ) (nonnegative : 0 ≤ x) :
        x * Real.exp (s - P.anchor) ≤ x * Real.exp (t - P.anchor) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_right order _)) nonnegative
    rcases rule i with ⟨last, _⟩ | ⟨next, adjacent, plain | capped⟩ |
      ⟨length, chain, _, lengthPositive, head, _, links, _⟩
    · have eq : F.freeNode i = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
      rw [eq, P.smallest_log s hs, P.smallest_log t ht]
      exact Real.exp_le_exp.mpr order
    · obtain ⟨_, positive, _, formula⟩ := plain
      let x := Real.log (A.scale q (F.freeNode i)) - Real.log (A.scale q (F.freeNode next))
      have positiveX : 0 < x := positive
      have nodeReal (u : ℝ) (past : P.start < u) : P.referenceLog (F.freeNode i) u =
          P.referenceLog (F.freeNode next) u + x * Real.exp (u - P.anchor) := by
        apply Complex.ofReal_injective
        simpa only [FreePath.freeLog_ofReal P past i, FreePath.freeLog_ofReal P past next, Complex.ofReal_add,
          Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, x] using formula (u : ℂ)
      rw [nodeReal s hs, nodeReal t ht]
      exact add_le_add (later next (Fin.lt_def.mpr (by omega))) (uncapped x positiveX.le)
    · obtain ⟨d, child, owner, ηPositive, _, _, _, _, xPositive, formula⟩ := capped
      let x₀ := (tuning i * A.scale q (F.freeNode child)) *
        Real.log ((tuning i * A.scale q (F.freeNode child)) /
          (tuning i * A.scale q (F.freeNode child) -
            (Real.log (A.scale q (F.freeNode i)) - Real.log (A.scale q (F.freeNode next)))))
      let x (u : ℝ) := x₀ * Real.exp (u - P.anchor)
      let y (u : ℝ) := tuning i * Real.exp (P.referenceLog (F.freeNode child) u)
      have cap (u : ℝ) (past : P.start < u) :
          P.referenceLog (F.freeNode i) u - P.referenceLog (F.freeNode next) u =
            y u * (1 - Real.exp (-(x u / y u))) :=
        (FreePath.cap_formula_at P i next child past (x₀ := x₀) (η := tuning i) formula).2
      have yt : 0 < y t := mul_pos ηPositive (Real.exp_pos _)
      have ys : 0 < y s := mul_pos ηPositive (Real.exp_pos _)
      have orderY : y s ≤ y t := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (later child owner.2.2.1)) ηPositive.le
      have orderX := uncapped x₀ (show 0 ≤ x₀ from xPositive.le)
      have compare : y s * (1 - Real.exp (-(x s / y s))) ≤ y t * (1 - Real.exp (-(x t / y t))) :=
        (entireCap_monotone_y (x s) ys yt orderY).trans (entireCap_monotone_x yt orderX)
      linarith only [cap s hs, cap t ht, compare, later next (Fin.lt_def.mpr (by omega))]
    · let j := chain 0
      let first : Fin length := ⟨0, lengthPositive⟩
      have dep : j ∉ range F.freeNode := (links first).1
      obtain ⟨d, chain, terminal, x, nonzero, headEq, tailEq, follows, xPositive, actual⟩ :=
        FreePath.boundaryTower_of_followsFreeRules P original head dep
      have chainOrder (q : ℕ) (valid : q ≤ d) : F.freeNode i < chain ⟨q, by omega⟩ := by
        induction q with
        | zero => rw [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 by rfl, headEq]
                  exact Fin.lt_def.mpr (by have : j.val = (F.freeNode i).val + 1 := head; omega)
        | succ q ih => exact (ih (by omega)).trans (follows ⟨q, by omega⟩).2.1
      have terminalOrder := chainOrder d le_rfl
      rw [show (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d by rfl, tailEq] at terminalOrder
      let z (u : ℝ) := P.scale (F.freeNode terminal) u
      let T (u : ℝ) := (Real.exp^[d - 1]) (z u ^ 2)
      have zMono : z s ≤ z t := Real.exp_le_exp.mpr (later terminal terminalOrder)
      have Tmono : T s ≤ T t := Real.exp_monotone.iterate _ (pow_le_pow_left₀ (Real.exp_pos _).le zMono 2)
      have Tnonnegative : 0 ≤ T s := by
        dsimp only [T]
        generalize d - 1 = e
        induction e with
        | zero => simpa only [Function.iterate_zero, id_eq] using sq_nonneg (z s)
        | succ e ih => rw [Function.iterate_succ_apply']; exact (Real.exp_pos _).le
      rw [(actual s hs).1, (actual t ht).1]
      exact add_le_add (pow_le_pow_left₀ Tnonnegative Tmono 2) (uncapped x xPositive.le)

#print axioms FreePath.monotoneOn_freeReferenceLog

end Hilbert16.CleanRoom
