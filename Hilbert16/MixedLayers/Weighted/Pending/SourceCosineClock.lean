import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.UnbalancedMechanism
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
/-! # The primary clock associated with a cosine source -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {S : MixedSpec} {K : ScalarKernel a}
  {C : MixedCertificate K S}

/- Proof sketch. Split the two branches of g.sourceMechanism. A cosine source can only be the first
branch, so l is the other clock's leading node. Take its primaryIndex and use primary_eq,
leading_pos and leading_before. For the reserve use the always-valid FastSlot.shift at charge one:
its exponent is fastOmega S times the other clockRow. Cancel the positive multiplier in each ratio,
bound the omitted diagonal by zero, and select the leading denominator and then this slot from the
nonnegative sums defining fastExtraWeight. The same proof works for either dominant clock. -/
/-- The shift slot at charge one is a positive multiple of the other clock row, so four times the
ratios of that row, with the leading diagonal omitted, is at most the presentation weight.
Source: `08-mixed.tex:105–127,438–517`. -/
private theorem cosineSource_shiftReserve
    {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedGeometry A dominant) :
    4 * ∑ l : Fin m, |if l = g.leadingNode (otherMixedClock dominant) then 0
        else g.clockRow (otherMixedClock dominant) l /
          g.clockRow (otherMixedClock dominant) (g.leadingNode (otherMixedClock dominant))|
      ≤ fastExtraWeight g := by
  classical
  let s₀ : FastSlotIndex g := ⟨.shift, trivial⟩
  have hterm : ∀ l l' : Fin m,
      |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'|
        = |g.clockRow (otherMixedClock dominant) l| /
            |g.clockRow (otherMixedClock dominant) l'| := by
    intro l l'
    have hs : fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1
        = (fastOmega S : ℝ) • g.clockRow (otherMixedClock dominant) := by
      simp [s₀, fastSlotExponent]
    rw [hs, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul,
      abs_of_pos (fastOmega_pos S)]
    exact mul_div_mul_left _ _ (fastOmega_pos S).ne'
  have hA : ∑ l : Fin m, |if l = g.leadingNode (otherMixedClock dominant) then 0
        else g.clockRow (otherMixedClock dominant) l /
          g.clockRow (otherMixedClock dominant) (g.leadingNode (otherMixedClock dominant))|
      ≤ ∑ l : Fin m, |g.clockRow (otherMixedClock dominant) l| /
          |g.clockRow (otherMixedClock dominant) (g.leadingNode (otherMixedClock dominant))| := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h : l = g.leadingNode (otherMixedClock dominant)
    · simp only [h, ite_true, abs_zero]
      exact div_nonneg (abs_nonneg _) (abs_nonneg _)
    · rw [ite_eq_right h, abs_div]
  have hB : ∑ l : Fin m, |g.clockRow (otherMixedClock dominant) l| /
          |g.clockRow (otherMixedClock dominant) (g.leadingNode (otherMixedClock dominant))|
      ≤ ∑ l : Fin m, ∑ l' : Fin m, |g.clockRow (otherMixedClock dominant) l| /
          |g.clockRow (otherMixedClock dominant) l'| := by
    refine Finset.sum_le_sum fun l _ => ?_
    exact Finset.single_le_sum
      (f := fun l' : Fin m => |g.clockRow (otherMixedClock dominant) l| /
        |g.clockRow (otherMixedClock dominant) l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ (g.leadingNode (otherMixedClock dominant)))
  have hC : ∑ l : Fin m, ∑ l' : Fin m, |g.clockRow (otherMixedClock dominant) l| /
          |g.clockRow (otherMixedClock dominant) l'|
      ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    have hnn : ∀ s ∈ (Finset.univ : Finset (FastSlotIndex g)),
        0 ≤ ∑ l : Fin m, ∑ l' : Fin m, |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro s _
      exact Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsingle := Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) hnn (Finset.mem_univ s₀)
    refine (le_of_eq ?_).trans hsingle
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun l' _ => ?_
    exact (hterm l l').symm
  have hmain : ∑ l : Fin m, |if l = g.leadingNode (otherMixedClock dominant) then 0
        else g.clockRow (otherMixedClock dominant) l /
          g.clockRow (otherMixedClock dominant) (g.leadingNode (otherMixedClock dominant))|
      ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := hA.trans (hB.trans hC)
  have hmul := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 4)
  unfold fastExtraWeight
  simpa [mul_assoc] using hmul

/-- A cosine source uses the actual other primary clock, with its leading node and a side reserve
already covered by the presentation weight. Source: `08-mixed.tex:105–127,438–517,1185–1188`. -/
theorem MixedUnbalancedGeometry.source_cos_clock
    {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedGeometry A dominant) :
    ∀ (j node l : Fin m), g.sourceMechanism j.val = some (node, some l) →
      ∃ p : Fin A.primaryCount,
        A.clockExpression (otherMixedClock dominant) = .primary p ∧
        0 < (A.primary p).coefficient l ∧
        (∀ s, s < l → (A.primary p).coefficient s = 0) ∧
        4 * ∑ s, |if s = l then 0 else
          (A.primary p).coefficient s / (A.primary p).coefficient l| ≤ fastExtraWeight g := by
  intro j node l hsrc
  unfold MixedUnbalancedGeometry.sourceMechanism at hsrc
  split at hsrc
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    refine ⟨g.primaryIndex (otherMixedClock dominant), g.primary_eq _, g.leading_pos _,
      g.leading_before _, cosineSource_shiftReserve g⟩
  · split at hsrc
    · simp at hsrc
    · simp at hsrc

end Hilbert16.MixedLayers
