import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedAdjacentFreeGap
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The real exceptional offset of two successive free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- An uncapped adjacent increment contributes exactly its value to
the elapsed rate and the logarithmic gap.
Source: `02-flags.tex:289–304,426–429`. -/
theorem FreePath.uncapped_adjacent_value_rate (P : FreePath F) (l next : Fin k) (x₀ : ℝ)
    (formula : ∀ z : ℂ, P.freeLog z l = P.freeLog z next +
      (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) {t : ℝ} (started : P.start < t) :
    let x := x₀ * Real.exp (t - P.anchor)
    P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t = x ∧
      P.rate (F.freeNode l) t - P.rate (F.freeNode next) t = x := by
  intro x
  let value := fun u : ℝ => x₀ * Real.exp (u - P.anchor)
  have scalar (u : ℝ) (past : P.start < u) :
      P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u = value u := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, ← FreePath.freeLog_ofReal P past l, ← FreePath.freeLog_ofReal P past next, formula]
    simp only [value, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub]
    ring
  have realDerivative (j : Fin k) : HasDerivAt (P.referenceLog (F.freeNode j)) (P.rate (F.freeNode j) t) t :=
    (((P.referenceLog_smooth _).differentiable (by simp)) t).hasDerivAt
  have derivative := (realDerivative l).sub (realDerivative next)
  have germ : (fun u => P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u) =ᶠ[𝓝 t]
      value := (show ∀ᶠ u in 𝓝 t, P.start < u from Ioi_mem_nhds started).mono scalar
  have valueDerivative : HasDerivAt value x t := by
    simpa only [id_eq, x, mul_one, one_mul] using
      ((hasDerivAt_id t).sub_const P.anchor).exp.const_mul x₀
  exact ⟨scalar t started, derivative.deriv.symm.trans (germ.deriv_eq.trans valueDerivative.deriv)⟩

/-- Two consecutive free nodes have an exponential rate bound in
the succeeding logarithm plus their selected uncapped offset. The
capped case uses the tunings of the selected tail, bounded by one.
Source: `02-flags.tex:305–322,426–447,793–835`. -/
theorem FreePath.adjacentFree_markedRates (P : FreePath F) (A : FlagSequence F) (q : ℕ) (B : ℝ)
    (η : Fin k → ℝ) (rules : ∀ l, GlobalFreeNodeRule A q P B η l) (tuningSmall : ∀ l, η l ≤ 1)
    {l next : Fin k} (step : (F.freeNode next).val = (F.freeNode l).val + 1)
    {t p : ℝ} (started : P.start < t) (pNonnegative : 0 ≤ p)
    (nextValue : 1 ≤ P.referenceLog (F.freeNode next) t)
    (nextRate : P.rate (F.freeNode next) t ≤ Real.exp (p * P.referenceLog (F.freeNode next) t))
    (rates : ∀ j, 1 ≤ P.rate (F.freeNode j) t)
    (ordering : ∀ j, F.freeNode next ≤ F.freeNode j → P.rate (F.freeNode j) t ≤ P.rate (F.freeNode next) t)
    (logarithms : ∀ j, F.freeNode next ≤ F.freeNode j →
      P.referenceLog (F.freeNode j) t ≤ P.referenceLog (F.freeNode next) t) :
    let x := (P.uncappedAnchor (F.freeNode l)).getD 0 * Real.exp (t - P.anchor)
    x ≤ P.rate (F.freeNode l) t ∧
      P.rate (F.freeNode l) t ≤ 2 * Real.exp ((p + 1) * P.referenceLog (F.freeNode next) t) + x := by
  intro x
  have rules' : FollowsFreeRules P := ⟨A, q, B, η, rules⟩
  let f := P.referenceLog (F.freeNode next) t
  rcases rules l with ⟨last, _⟩ | ⟨successor, adjacent, plain | capped⟩ |
    ⟨length, chain, _, lengthPositive, head, _, links, _⟩
  · have := (F.freeNode next).isLt
    omega
  · have same := F.freeNode.injective (Fin.ext (adjacent.trans step.symm))
    subst successor
    obtain ⟨_, positive, mark, formula⟩ := plain
    let x₀ := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
    have valueRate := FreePath.uncapped_adjacent_value_rate P l next x₀ formula started
    have readX : x = x₀ * Real.exp (t - P.anchor) := by
      dsimp only [x]
      rw [mark]
      rfl
    have expLe : Real.exp (p * f) ≤ Real.exp ((p + 1) * f) :=
      Real.exp_le_exp.mpr (by nlinarith only [show 0 ≤ f from zero_le_one.trans nextValue])
    refine ⟨?_, ?_⟩
    · linarith only [readX, valueRate.2, rates next]
    · linarith only [readX, valueRate.2, nextRate, expLe, Real.exp_pos ((p + 1) * f)]
  · have same := F.freeNode.injective (Fin.ext (adjacent.trans step.symm))
    subst successor
    obtain ⟨d, child, owner, tuningPositive, _, _, mark, _, xPositive, formula⟩ := capped
    let x₀ := (η l * A.scale q (F.freeNode child)) *
      Real.log ((η l * A.scale q (F.freeNode child)) /
        (η l * A.scale q (F.freeNode child) -
          (Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next)))))
    let x' := x₀ * Real.exp (t - P.anchor)
    let y := η l * P.scale (F.freeNode child) t
    have yPos : 0 < y := mul_pos tuningPositive (Real.exp_pos _)
    have realGap := (FreePath.cap_formula_at P l next child started (x₀ := x₀) (η := η l) formula).2
    have cap : P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t ≤ y := by
      change P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t =
        y * (1 - Real.exp (-(x' / y))) at realGap
      rw [realGap]
      nlinarith only [mul_nonneg yPos.le (Real.exp_pos (-(x' / y))).le]
    have childAfter : F.freeNode next ≤ F.freeNode child :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp owner.2.2.1; omega)
    have yLe : y ≤ Real.exp f := calc
      _ ≤ P.scale (F.freeNode child) t := mul_le_of_le_one_left (Real.exp_pos _).le (tuningSmall l)
      _ ≤ _ := Real.exp_le_exp.mpr (logarithms child childAfter)
    have speeds := FreePath.adjacentFreeGap_rateBounds P rules' step started (fun j _ => rates j) ordering
    have previous : P.rate (F.freeNode l) t ≤ P.rate (F.freeNode next) t * (1 + Real.exp f) := by
      have pay := mul_le_mul_of_nonneg_left (cap.trans yLe) (zero_le_one.trans (rates next))
      linarith only [speeds.2.2, pay]
    have expOne : 1 ≤ Real.exp f := Real.one_le_exp (zero_le_one.trans nextValue)
    have enough : P.rate (F.freeNode next) t * (1 + Real.exp f) ≤ 2 * Real.exp ((p + 1) * f) := calc
      _ ≤ Real.exp (p * f) * (2 * Real.exp f) := mul_le_mul nextRate (by linarith only [expOne])
        (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [show (p + 1) * f = p * f + f by ring, Real.exp_add]; ring
    have readX : x = 0 := by simp [x, mark]
    rw [readX, add_zero]
    exact ⟨zero_le_one.trans (rates l), previous.trans enough⟩
  · let zero : Fin length := ⟨0, lengthPositive⟩
    have initial : zero.castSucc = 0 := Fin.ext rfl
    have matchNode : chain 0 = F.freeNode next := Fin.ext (head.trans step.symm)
    have dep := (links zero).1
    rw [initial, matchNode] at dep
    exact (dep (mem_range_self next)).elim

#print axioms FreePath.uncapped_adjacent_value_rate
#print axioms FreePath.adjacentFree_markedRates

end Hilbert16.CleanRoom
