import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackGrowth
import Hilbert16.CleanRoom.Calculus.LeftSlackRules
/-! # Backward estimates for the explicitly tuned free gaps

The lower bound of the tuning at its comparison column controls the
second argument of the cap throughout the forward domain.
Source: `02-flags.tex:289–336,389–404`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The cap is bounded below using the gap at the later column and the
child logarithm at the reading column. -/
theorem cap_gap_back_of_tuning {l next child : Fin k} {x₀ t column s u : ℝ} (tpos : 0 < t) (xpos : 0 < x₀)
    (tuning : Real.rpow (P.scale (F.freeNode child) column) (-(1 / 4 : ℝ)) ≤ t)
    (log : P.referenceLog (F.freeNode child) column ≤ P.referenceLog (F.freeNode child) s)
    (rule : ∀ z : ℂ, P.freeLog z l = P.freeLog z next + ((t : ℂ) * Complex.exp (P.freeLog z child)) *
      (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) /
        ((t : ℂ) * Complex.exp (P.freeLog z child))))))
    (start : P.start < s) (later : s ≤ u) :
    (1 - Real.exp (-1)) * min (Real.exp (-(u - s)) *
        (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u))
      (Real.exp (3 / 4 * P.referenceLog (F.freeNode child) s)) ≤
    P.referenceLog (F.freeNode l) s - P.referenceLog (F.freeNode next) s := by
  let y (v : ℝ) := t * Real.exp (P.referenceLog (F.freeNode child) v)
  let x (v : ℝ) := x₀ * Real.exp (v - P.anchor)
  have atColumn (v : ℝ) (hv : P.start < v) :
      P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode next) v =
        y v * (1 - Real.exp (-(x v / y v))) := by
    rw [cap_real P hv rule]
    dsimp [x, y]
    ring
  have ypos (v : ℝ) : 0 < y v := mul_pos tpos (Real.exp_pos _)
  have power : Real.exp (-(P.referenceLog (F.freeNode child) s / 4)) ≤ t := by
    have low := Real.exp_le_exp.mpr (show -(P.referenceLog (F.freeNode child) s / 4) ≤
      P.referenceLog (F.freeNode child) column * (-(1 / 4 : ℝ)) by linarith)
    change Real.exp (P.referenceLog (F.freeNode child) column) ^ (-(1 / 4 : ℝ)) ≤ t at tuning
    rw [Real.exp_mul] at low
    exact low.trans tuning
  have leastY : Real.exp (3 / 4 * P.referenceLog (F.freeNode child) s) ≤ y s := by
    rw [show 3 / 4 * P.referenceLog (F.freeNode child) s =
      -(P.referenceLog (F.freeNode child) s / 4) + P.referenceLog (F.freeNode child) s by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right power (Real.exp_pos _).le
  have earlierX : x s = Real.exp (-(u - s)) * x u := by
    simp only [x]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have leastX : Real.exp (-(u - s)) *
      (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u) ≤ x s := by
    rw [atColumn u (start.trans_le later), earlierX]
    exact mul_le_mul_of_nonneg_left (cap_le_left (ypos u)) (Real.exp_pos _).le
  rw [atColumn s start]
  have fraction : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  exact (mul_le_mul_of_nonneg_left (min_le_min leastX leastY) fraction).trans
    (cap_ge_min (mul_pos xpos (Real.exp_pos _)).le (ypos s))

/-- With a free successor, the explicit rule is a chain or a cap at the
recorded tuning. In the cap case its child is a later free node. -/
theorem adjacentRuleCases {A₀ : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ} {l next : Fin k}
    (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    (rule : GlobalFreeNodeRule A₀ q P B tuning l) :
    ChainAt P l next ∨ ∃ child : Fin k, ∃ x₀ : ℝ,
      F.freeNode l < F.freeNode child ∧ 0 < tuning l ∧ 0 < x₀ ∧
      Real.rpow (P.scale (F.freeNode child) (P.anchor - B)) (-(1 / 4 : ℝ)) ≤ tuning l ∧
      ∀ z : ℂ, P.freeLog z l = P.freeLog z next +
        ((tuning l : ℂ) * Complex.exp (P.freeLog z child)) *
        (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) /
          ((tuning l : ℂ) * Complex.exp (P.freeLog z child))))) := by
  unfold GlobalFreeNodeRule at rule
  rcases rule with ⟨last, _⟩ | ⟨next', adj, rest⟩ | ⟨length, chain, terminal, lenpos, chain0, _, links, _⟩
  · have := (F.freeNode next).isLt
    omega
  · have same : next' = next := F.freeNode.injective (Fin.ext (by rw [adj, adjacent]))
    subst next'
    dsimp only at rest
    rcases rest with ⟨_, _, _, chain⟩ | ⟨_, child, owner, tpos, _, lower, _, _, xpos, cap⟩
    · exact Or.inl ⟨_, chain⟩
    · exact Or.inr ⟨child, _, owner.2.2.1, tpos, xpos, lower, cap⟩
  · have first := (links ⟨0, lenpos⟩).1
    have same : chain (Fin.castSucc ⟨0, lenpos⟩) = F.freeNode next :=
      Fin.ext (by
        change (chain 0).val = (F.freeNode next).val
        rw [chain0, adjacent])
    rw [same] at first
    exact (first ⟨next, rfl⟩).elim

#print axioms cap_gap_back_of_tuning
#print axioms adjacentRuleCases

end Hilbert16.CleanRoom.LeftSlack
