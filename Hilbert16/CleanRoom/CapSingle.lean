import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.CapUniform
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
/-! # A single capped gap and its logarithmic speed -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cap

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

variable {X : ExplicitFlagPaths A B} {l n c : Fin k} {d : Fin m}

private theorem real_log (P : FreePath F) (i : Fin k) (t : ℝ) (ht : P.start < t) :
    P.freeLog t i = (P.referenceLog (F.freeNode i) t : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (P.free_agreement i t ht).symm
  · rw [Complex.ofReal_im]
    exact P.freeLog_real t ht i

private def x₀ (X : ExplicitFlagPaths A B) (l n c : Fin k) (q : ℕ) :=
  capInput (gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode n))
    (X.tuning q l * A.scale (X.subsequence q) (F.freeNode c))

private theorem real_step (next : (F.freeNode n).val = (F.freeNode l).val + 1)
    (owner : CapOwner A (F.freeNode l) d c) (q : ℕ) (u : ℝ) (hu : (X.path q).start < u) :
    (X.path q).referenceLog (F.freeNode l) u = (X.path q).referenceLog (F.freeNode n) u +
      capFun (x₀ X l n c q) (X.path q).anchor (X.tuning q l)
        ((X.path q).referenceLog (F.freeNode c)) u := by
  have eq := (rule_capped (X.rules q l) next owner).formula u ((X.path q).ray u hu)
  rw [real_log _ l u hu,real_log _ n u hu,real_log _ c u hu] at eq
  apply Complex.ofReal_injective
  rw [eq]
  unfold capFun expGap x₀ capInput
  push_cast
  ring

/-- A common real threshold, valid for every path from its
own start. The chain is measured relative to the single free
child, in both the value and the derivative.
Source: `02-flags.tex:305–322,470–487`. -/
def estimate {c : Fin k} (X : ExplicitFlagPaths A B) (e j : Fin m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ q, (X.path q).start < u →
    (X.path q).referenceLog e u - (X.path q).referenceLog j u ≤
      ε * Real.exp ((X.path q).referenceLog (F.freeNode c) u) ∧
    (X.path q).rate e u - (X.path q).rate j u ≤
      ε * Real.exp ((X.path q).referenceLog (F.freeNode c) u) * (X.path q).rate (F.freeNode c) u

theorem single (next : (F.freeNode n).val = (F.freeNode l).val + 1)
    (owner : CapOwner A (F.freeNode l) d c)
    (lower : ∀ q u, Real.exp u ≤ (X.path q).referenceLog (F.freeNode c) u)
    (rate : ∀ q u, 0 ≤ u → 1 ≤ (X.path q).rate (F.freeNode c) u) :
    estimate (c := c) X (F.freeNode l) (F.freeNode n) := by
  intro ε pos
  have rule := fun q => rule_capped (X.rules q l) next owner
  have hx : ∀ q, 0 < x₀ X l n c q := fun q => (rule q).input_pos
  have limit := uniform (X.tuning_zero l) (fun q => (rule q).tuning_pos)
    (x₀ X l n c) (fun q => (X.path q).anchor) hx
    (fun q => (X.path q).referenceLog (F.freeNode c)) lower pos
  filter_upwards [limit,eventually_ge_atTop (0 : ℝ)] with u h hu
  intro q start
  let P := X.path q
  let g := capFun (x₀ X l n c q) P.anchor (X.tuning q l) (P.referenceLog (F.freeNode c))
  have eq := real_step (X := X) next owner q
  have sm (i) : Smooth (P.referenceLog i) :=
    fun r => (P.referenceLog_smooth i).of_le (by exact_mod_cast le_top)
  have gs : Smooth g := capFun_smooth (hx q) (rule q).tuning_pos (sm _)
  have slope : 1 ≤ deriv (P.referenceLog (F.freeNode c)) u := rate q u hu
  have upper : deriv g u ≤ ε * Real.exp (P.referenceLog (F.freeNode c) u) *
      deriv (P.referenceLog (F.freeNode c)) u :=
    (capFun_deriv_bounds (hx q) (rule q).tuning_pos (sm _) slope).2.trans
      (mul_le_mul_of_nonneg_right (h q) (zero_le_one.trans slope))
  constructor
  · rw [eq u start,add_sub_cancel_left]
    exact h q
  · unfold FreePath.rate
    rw [deriv_eq_of_eqOn eq start,deriv_add_smooth (sm _) gs,add_sub_cancel_left]
    exact upper

#print axioms single

end Hilbert16.CleanRoom.Cap
