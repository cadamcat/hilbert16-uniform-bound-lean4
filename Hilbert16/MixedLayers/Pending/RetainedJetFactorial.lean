import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:562–565,664–675`.

Split the q-th power into(r+1)^q and max(4,delta inverse)^q. hpoly absorbs the event polynomial into2^r. Together with productBase^(r+1) this is bounded by residueBase^(r+1), leaving exactly JetPrefactor.
Constants: same event base2*max(1,8/fastLower); q changes only the pole/polynomial prefactor. -/
theorem mixedRetained_outerJet_factorial_bound {S : MixedSpec} (hraw : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta → ∀ q,
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤ mixedRetainedWeakPrefactor S ν delta *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) *
        (((T.eventCount + 1 : ℕ) : ℝ) * max 4 delta⁻¹) ^ q)
    (hpoly : ∀ q r : ℕ, (1 + (r : ℝ)) ^ q ≤ mixedPolynomialLoss q * (2 : ℝ) ^ r) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta → ∀ q,
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤ mixedRetainedJetPrefactor S ν delta q *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  intro ν hν T B h delta hdelta hsector hmargin q
  have hM : 0 ≤ max 4 delta⁻¹ := le_trans (by norm_num) (le_max_left _ _)
  have hP : 0 ≤ mixedSmallProductBase S := by
    unfold mixedSmallProductBase pairProductBase
    exact le_trans (by norm_num) (le_max_left _ _)
  have hW : 0 ≤ mixedRetainedWeakPrefactor S ν delta := by
    unfold mixedRetainedWeakPrefactor pairProductPrefactor
    positivity
  have hL : 1 ≤ mixedPolynomialLoss q := by
    simpa using hpoly q 0
  have hq :
      (((T.eventCount + 1 : ℕ) : ℝ) * max 4 delta⁻¹) ^ q ≤
        mixedPolynomialLoss q * (2 : ℝ) ^ T.eventCount * (max 4 delta⁻¹) ^ q := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hM q)
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using hpoly q T.eventCount
  have h2pos : 0 < (2 : ℝ) ^ T.eventCount := pow_pos (by norm_num) _
  have h2 : (2 : ℝ) ^ T.eventCount ≤ (2 : ℝ) ^ (T.eventCount + 1) := by
    rw [pow_succ]
    nlinarith
  have hbase :
      (2 : ℝ) ^ T.eventCount * mixedSmallProductBase S ^ (T.eventCount + 1) ≤
        mixedSmallResidueBase S ^ (T.eventCount + 1) := by
    rw [mixedSmallResidueBase, mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hP _)
  have hfactor_nonneg :
      0 ≤ mixedRetainedWeakPrefactor S ν delta *
        (mixedSmallProductBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := by
    apply mul_nonneg hW
    exact div_nonneg (pow_nonneg hP _) (Nat.cast_nonneg _)
  have hscale_nonneg :
      0 ≤ mixedRetainedWeakPrefactor S ν delta *
        (mixedPolynomialLoss q * (max 4 delta⁻¹) ^ q) := by
    apply mul_nonneg hW
    exact mul_nonneg (le_trans (by norm_num) hL) (pow_nonneg hM _)
  calc
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤
        mixedRetainedWeakPrefactor S ν delta *
          (mixedSmallProductBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) *
          (((T.eventCount + 1 : ℕ) : ℝ) * max 4 delta⁻¹) ^ q :=
      hraw ν hν T B h delta hdelta hsector hmargin q
    _ ≤ mixedRetainedWeakPrefactor S ν delta *
          (mixedSmallProductBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) *
          (mixedPolynomialLoss q * (2 : ℝ) ^ T.eventCount *
            (max 4 delta⁻¹) ^ q) :=
      mul_le_mul_of_nonneg_left hq hfactor_nonneg
    _ = mixedRetainedWeakPrefactor S ν delta *
          (mixedPolynomialLoss q * (max 4 delta⁻¹) ^ q) *
          ((2 : ℝ) ^ T.eventCount * mixedSmallProductBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) := by
      ring
    _ ≤ mixedRetainedWeakPrefactor S ν delta *
          (mixedPolynomialLoss q * (max 4 delta⁻¹) ^ q) *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · exact div_le_div_of_nonneg_right hbase (Nat.cast_nonneg _)
      · exact hscale_nonneg
    _ = mixedRetainedJetPrefactor S ν delta q *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) := by
      unfold mixedRetainedJetPrefactor
      ring

end Hilbert16.MixedLayers
