import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliarySequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
/-! # Actual slope alternatives and auxiliary graphs when both clocks diverge -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def MixedFiniteSlopeRateBounds (r : ℝ) : Prop :=
  (S.damped = false → r ≤ C.maxSlope) ∧
    (∀ j, 0 ≤ S.left.rate r j) ∧ (∀ j, 0 ≤ S.right.rate r j) ∧
    (∀ j ∈ S.left.fast, S.fastLower / 2 ≤ S.left.rate r j) ∧
    (∀ j ∈ S.right.fast, S.fastLower / 2 ≤ S.right.rate r j)

/-- The selected slope is its actual finite limit or infinity. An
unbalanced alternative already contains the positive regular auxiliary
graph and its divergent coordinate, chosen from the original inputs. -/
def MixedBothLargeRatioData (sequence : ℕ → Space a) : Prop :=
  Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∧
  Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∧
  ((∃ r : ℝ, 0 < r ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r) ∧
      MixedFiniteSlopeRateBounds C r ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1 - (r/2) * (C.layout (sequence n)).1) atTop atTop ∧
      Tendsto (fun n => (r+1) * (C.layout (sequence n)).1 - (C.layout (sequence n)).2.1) atTop atTop) ∨
    (Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 0) ∧
      MixedFiniteSlopeRateBounds C 0 ∧ Nonempty (MixedUnbalancedAuxiliary C sequence true)) ∨
    (Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop ∧
      S.damped = true ∧ Nonempty (MixedUnbalancedAuxiliary C sequence false)))

/-- Both original large clocks and the selected ratio construct all
three actual slope alternatives. The unbalanced cases produce their
auxiliary graph internally; the finite case retains precisely the rate
bounds supplied by original independent admission.
Source: 08-mixed.tex:3–65; 10-terminal.tex:232–256,973–1047;
11-counting.tex:724–750. -/
theorem mixed_both_large_original_ratio_data (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
        Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop)) :
    MixedBothLargeRatioData C sequence := by
  have positive (n : ℕ) : 0 < (C.layout (sequence n)).1 ∧ 0 < (C.layout (sequence n)).2.1 :=
    ⟨((C.admitted _).mp (admitted n)).1,((C.admitted _).mp (admitted n)).2.1⟩
  refine ⟨largeL,largeW,?_⟩
  rcases ratioLimit with ⟨r,hr,ratio⟩ | ratio
  · have rates := mixed_original_finite_ratio_rates C sequence admitted r ratio
    rcases eq_or_lt_of_le hr with hzero | hpositive
    · subst r
      apply Or.inr ∘ Or.inl
      refine ⟨ratio,rates,?_⟩
      apply mixed_unbalanced_auxiliary_exists C sequence admitted true
      simpa [mixedAuxiliaryExpression_eval] using
        mixed_zero_ratio_reciprocal _ _ positive ratio
    · obtain ⟨lower,upper⟩ := mixed_positive_ratio_cone _ _ (fun n => (positive n).1)
        largeL r hpositive ratio
      exact Or.inl ⟨r,hpositive,ratio,rates,lower,upper⟩
  · apply Or.inr ∘ Or.inr
    refine ⟨ratio,mixed_original_infinite_ratio_damped C sequence admitted ratio,?_⟩
    apply mixed_unbalanced_auxiliary_exists C sequence admitted false
    simpa [mixedAuxiliaryExpression_eval] using ratio

end Hilbert16.RawPackets
