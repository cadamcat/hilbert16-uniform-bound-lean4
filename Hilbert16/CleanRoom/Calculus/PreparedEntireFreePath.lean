import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
/-! # Holomorphic continuation of the retained free rules -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

private theorem leadingChain_terminal_after {l : Fin k} {length : ℕ}
    (chain : Fin (length + 1) → Fin m) (first : (chain 0).val = (F.freeNode l).val + 1)
    (links : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    F.freeNode l < chain (Fin.last length) := by
  have after (j : ℕ) (bound : j ≤ length) : F.freeNode l < chain ⟨j, by omega⟩ := by
    induction j with
    | zero =>
      have zero : (⟨0, by omega⟩ : Fin (length + 1)) = 0 := Fin.ext rfl
      rw [zero]
      exact Fin.lt_def.mpr (by omega)
    | succ j ih =>
      exact (ih (by omega)).trans (links ⟨j, by omega⟩).2.1
  exact after length le_rfl

/-- Each selected free rule in its entire cap realization defines a
holomorphic function on the complex plane. In a cap its only divisor
is a positive tuning constant times an exponential. The same chosen
free logarithms therefore extend across the initial test domain.
Source: `02-flags.tex:289–336,389–392`. -/
theorem FreePath.analytic_freeLog_of_followsFreeRules (P : FreePath F) (rules : FollowsFreeRules P) :
    AnalyticOnNhd ℂ P.freeLog (Set.univ : Set ℂ) := by
  obtain ⟨A, q, B, tuning, rules⟩ := rules
  intro z _
  apply analyticAt_pi_iff.mpr
  have offset (x : ℝ) :
      AnalyticAt ℂ (fun w : ℂ => (x : ℂ) * Complex.exp (w - (P.anchor : ℂ))) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).cexp')
  suffices all : ∀ distance (l : Fin k), m - (F.freeNode l).val = distance →
      AnalyticAt ℂ (fun w => P.freeLog w l) z from
    fun l => all _ l rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro l depth
    have later (j : Fin k) (after : F.freeNode l < F.freeNode j) :
        AnalyticAt ℂ (fun w => P.freeLog w j) z :=
      earlier _ (by have := Fin.lt_def.mp after; have := (F.freeNode j).isLt; omega) j rfl
    rcases rules l with ⟨_, smallest⟩ | ⟨next, adjacent, uncapped | capped⟩ |
      ⟨length, chain, terminal, _, first, last, links, _, _, tower⟩
    · rw [show (fun w => P.freeLog w l) = Complex.exp from funext fun w => (smallest w).1]
      exact analyticAt_id.cexp'
    · obtain ⟨_, _, _, formula⟩ := uncapped
      let gap := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
      have form : (fun w => P.freeLog w l) =
          fun w => P.freeLog w next + (gap : ℂ) * Complex.exp (w - (P.anchor : ℂ)) := funext formula
      rw [form]
      exact (later next (Fin.lt_def.mpr (by omega))).add (offset gap)
    · obtain ⟨d, child, owner, tuningPositive, _, _, _, _, _, formula⟩ := capped
      let gap := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
      let y₀ := tuning l * A.scale q (F.freeNode child)
      let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
      let x (w : ℂ) := (x₀ : ℂ) * Complex.exp (w - (P.anchor : ℂ))
      let y (w : ℂ) := (tuning l : ℂ) * Complex.exp (P.freeLog w child)
      have form : (fun w => P.freeLog w l) =
          fun w => P.freeLog w next + y w * (1 - Complex.exp (-(x w / y w))) := funext formula
      have analyticY : AnalyticAt ℂ y z := analyticAt_const.mul (later child owner.2.2.1).cexp'
      have yNe : y z ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr tuningPositive.ne') (Complex.exp_ne_zero _)
      rw [form]
      exact (later next (Fin.lt_def.mpr (by omega))).add
        (analyticY.mul (analyticAt_const.sub (((offset x₀).div analyticY yNe).neg.cexp')))
    · let tower₀ := (Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)
      let x := Real.log (A.scale q (F.freeNode l)) - tower₀ ^ 2
      have terminalAfter : F.freeNode l < F.freeNode terminal :=
        last ▸ leadingChain_terminal_after chain first links
      have base : AnalyticAt ℂ (fun w => Complex.exp (P.freeLog w terminal) ^ 2) z :=
        (later terminal terminalAfter).cexp'.pow 2
      have iterated (d : ℕ) :
          AnalyticAt ℂ (fun w => (Complex.exp^[d]) (Complex.exp (P.freeLog w terminal) ^ 2)) z := by
        induction d with
        | zero => exact base
        | succ d ih =>
          simpa only [Function.iterate_succ_apply'] using ih.cexp'
      have form : (fun w => P.freeLog w l) = fun w =>
          ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog w terminal) ^ 2)) ^ 2 +
            (x : ℂ) * Complex.exp (w - (P.anchor : ℂ)) := funext tower
      rw [form]
      exact ((iterated (length - 1)).pow 2).add (offset x)

/-- Enlarge the domain using analyticity of the same selected free functions.
The tuning, numerical real reference and complex independent inputs are
the given ones. Source: `02-flags.tex:289–336,389–392,508–529`. -/
def FreePath.entireContinuation (P : FreePath F) (rules : FollowsFreeRules P) : FreePath F :=
  { P with
    domain := univ
    domain_open := isOpen_univ
    ray := fun _ _ => mem_univ _
    freeLog_analytic := FreePath.analytic_freeLog_of_followsFreeRules P rules }

/-- The enlarged analytic domain uses exactly the original free rules.
Source: `02-flags.tex:289–336,389–392`. -/
theorem FreePath.entireContinuation_followsFreeRules (P : FreePath F) (rules : FollowsFreeRules P) :
    FollowsFreeRules (FreePath.entireContinuation P rules) := rules

#print axioms FreePath.analytic_freeLog_of_followsFreeRules
#print axioms FreePath.entireContinuation_followsFreeRules

end Hilbert16.CleanRoom
