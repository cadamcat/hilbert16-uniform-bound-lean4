import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Recomputing real flag logarithms after changing the ordinary background -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open scoped Classical ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

private def referenceLogWithBackground (P : FreePath F) (background : ℝ → Space m)
    (i : Fin m) (t : ℝ) : ℝ :=
  if i ∈ Set.range F.freeNode then P.referenceLog i t
  else
    (∑ j : Fin m, if later : i < j then
      F.coefficient i j * Real.exp (referenceLogWithBackground P background j t) else 0) +
      background t i
termination_by m - i.val
decreasing_by
  have lt := Fin.lt_def.mp later
  omega

private theorem referenceLogWithBackground_free (P : FreePath F) (background : ℝ → Space m)
    {i : Fin m} (free : i ∈ Set.range F.freeNode) :
    referenceLogWithBackground P background i = P.referenceLog i := by
  funext t
  rw [referenceLogWithBackground, if_pos free]

private theorem referenceLogWithBackground_smooth (P : FreePath F) {background : ℝ → Space m}
    (smooth : ContDiff ℝ (⊤ : ℕ∞) background) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (referenceLogWithBackground P background i) := by
  suffices all : ∀ d (j : Fin m), m - j.val = d →
      ContDiff ℝ (⊤ : ℕ∞) (referenceLogWithBackground P background j) from all _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j depth
    by_cases hj : j ∈ Set.range F.freeNode
    · rw [referenceLogWithBackground_free P background hj]
      exact P.referenceLog_smooth j
    have formula : referenceLogWithBackground P background j = fun t =>
        (∑ l : Fin m, if j < l then
          F.coefficient j l * Real.exp (referenceLogWithBackground P background l t) else 0) +
          background t j := by
      funext t
      rw [referenceLogWithBackground, if_neg hj] <;> simp only [dite_eq_ite]
    rw [formula]
    apply (ContDiff.sum fun l _ => ?_).add (contDiff_pi.mp smooth j)
    by_cases jl : j < l
    · have lt := Fin.lt_def.mp jl
      simpa only [if_pos jl, Function.comp_apply] using
        contDiff_const.mul (Real.contDiff_exp.comp (ih (m - l.val) (by omega) l rfl))
    · simp only [if_neg jl]
      exact contDiff_const

/-- Recompute the dependent real logarithms from the new smooth real
backgrounds, on the same independent free path. See `02-flags.tex:288–364`
and `04-calculus.tex:695–709,795–812`. -/
def FreePath.withReferenceBackground (P : FreePath F) (background : ℝ → Space m)
    (smooth : ContDiff ℝ (⊤ : ℕ∞) background) : FreePath F :=
  { P with
    referenceBackground := background
    referenceBackground_smooth := smooth
    referenceLog := referenceLogWithBackground P background
    referenceLog_smooth := referenceLogWithBackground_smooth P smooth
    free_agreement := by
      intro l t past
      rw [referenceLogWithBackground_free P background (Set.mem_range_self l)]
      exact P.free_agreement l t past
    dependent_agreement := by
      intro i t _ dep
      rw [referenceLogWithBackground, if_neg dep]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases later : i < l
      · simp only [dite_eq_ite, if_pos later]
      · simp only [dite_eq_ite, if_neg later, F.triangular i l (le_of_not_gt later), zero_mul]
    smallest_log := by
      intro t past
      rw [referenceLogWithBackground_free P background P.smallest_free]
      exact P.smallest_log t past }

/-- The recomputed reference retains the free-node logarithm as a function
on the full real path, hence also its rate. -/
theorem FreePath.withReferenceBackground_log_eq (P : FreePath F) (background : ℝ → Space m)
    (smooth : ContDiff ℝ (⊤ : ℕ∞) background) {i : Fin m} (free : i ∈ Set.range F.freeNode) :
    (FreePath.withReferenceBackground P background smooth).referenceLog i = P.referenceLog i :=
  referenceLogWithBackground_free P background free

/-- The anchor formulas and cap tunings still use the same free clocks.
See `02-flags.tex:288–336,429–487` and `04-calculus.tex:785–812`. -/
theorem FreePath.withReferenceBackground_followsFreeRules (P : FreePath F)
    (background : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) background)
    (rules : FollowsFreeRules P) : FollowsFreeRules (FreePath.withReferenceBackground P background smooth) := by
  have free l : referenceLogWithBackground P background (F.freeNode l) = P.referenceLog (F.freeNode l) :=
    referenceLogWithBackground_free P background (Set.mem_range_self l)
  simpa only [FollowsFreeRules, GlobalFreeNodeRule, FreePath.scale, FreePath.withReferenceBackground,
    free] using rules

#print axioms FreePath.withReferenceBackground
#print axioms FreePath.withReferenceBackground_log_eq
#print axioms FreePath.withReferenceBackground_followsFreeRules

end Hilbert16.CleanRoom
