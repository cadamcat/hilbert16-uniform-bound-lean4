import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.InfiniteData
import Hilbert16.AdditiveA.InfiniteReplacement
import Hilbert16.AdditiveA.Pending.InfiniteFields
import Hilbert16.AdditiveA.Pending.InfiniteSoft
import Hilbert16.AdditiveA.Pending.InnerOfReplacement
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.CanonicalInfinitePrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Canonical infinite-anchor primitive jets

The jets built by residual integration from infinity are continuous,
analytic, independent of the positive-profile inputs, solve the
differentiated triangular equations and are normalized at infinity against
every admissible formal truncation. Their inner bounds and Gevrey remainders
are inherited from the finite outer normalizations, which they approximate to
arbitrary power accuracy in the outer anchor.
Source: `06-additive.tex:978–1002`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Set Filter Elimination Hilbert16.AdditiveA

/-- Construct the canonical zero-positive-profile primitive jets.
Source: `06-additive.tex:978–1002`. -/
theorem additive_canonical_infinite_primitives_proof {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    {C : RadialSlowCoefficients A B D} (T : InfiniteRadialCoefficientJets C)
    (Y : NormalizedRadialPrimitives C) : Nonempty (CanonicalInfinitePrimitives T Y) := by
  have hsoft := infiniteValue_soft T
  have hfields := fun (e : Fin length) (k : ℕ) (hek : e.val < k) (hk : k ≤ length)
      (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D) (q : ℝ)
      (hq : C.threshold < q) =>
    infinite_fields_of_data T e hek hk hword hq (infinite_integrand_data T e hek hk hword hq)
  have hrep := infinite_replacement T Y
  obtain ⟨hinner, hrem⟩ := inner_of_replacement Y (infiniteValue T) hrep
  have hconst : ∀ i word q w, infiniteValue T i i word q w =
      fun _ => if word = [] then 1 else 0 := fun i word q w =>
    funext fun z => hsoft.2.1 i word q w z
  refine ⟨{
    value := infiniteValue T
    independent := hsoft.2.2
    continuous := ?_
    analytic := ?_
    empty_word := fun i word q w z _ _ _ _ _ => hsoft.2.1 i word q w z
    equation := fun e k word q w z hek hk hword hq hw hz =>
      (hfields e k hek hk word hword q hq).2.2.1 w z hw hz
    normalization := fun e k word q z J hek hk hword hq hz hJ =>
      (hfields e k hek hk word hword q hq).2.2.2 z J hz hJ
    constant := Y.constant
    constant_positive := Y.constant_positive
    cutoff := min T.cutoff Y.cutoff
    cutoff_positive := lt_min T.cutoff_positive Y.cutoff_positive
    cutoff_small := le_rfl
    inner_bound := hinner
    inner_remainder := fun i k word q J z hik hk hword hq hJ hcut hz =>
      hrem i k word q J z hik hk hword hq hJ
        (hcut.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (le_of_lt (lt_trans (by linarith [C.threshold_large]) hq)))) hz
    replacement := hrep }⟩
  · intro i k word q hik hk hword hq
    rcases Nat.lt_or_ge i k with h | h
    · exact (hfields ⟨i, lt_of_lt_of_le h hk⟩ k h hk word hword q hq).1
    · have : i = k := le_antisymm hik h
      subst this
      simp only [hconst]
      exact continuousOn_const
  · intro i k word q w hik hk hword hq hw
    rcases Nat.lt_or_ge i k with h | h
    · exact (hfields ⟨i, lt_of_lt_of_le h hk⟩ k h hk word hword q hq).2.1 w hw
    · have : i = k := le_antisymm hik h
      subst this
      rw [hconst]
      exact analyticOnNhd_const

#print axioms additive_canonical_infinite_primitives_proof

end Hilbert16.Blueprint.Packages
