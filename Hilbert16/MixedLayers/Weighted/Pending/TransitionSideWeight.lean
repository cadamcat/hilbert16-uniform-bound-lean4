import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.InitialUses
/-!
# The side weight a weighted plan reserves for each transition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem transitionBudget_le_fold (l : List (TransitionRequest m)) {t : TransitionRequest m}
    (ht : t ∈ l) :
    max 0 t.budget ≤ l.foldr (fun t s => max (max 0 t.budget) s) 0 := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
      simp only [List.mem_cons] at ht
      simp only [List.foldr]
      rcases ht with rfl | ht
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih ht)

/-- The plans reserve for each requested transition the side weight of the leading expansion at its depth: eight times
the budget plus one, times the chart's own weight beyond the base. With the cutoff `N = (max 0 budget + 1) / A` and the
slack `ε = 1 / (8 A)` this is `max 1 (N / ε) (2 + extraWeight)`, the side weight the leading transition asks.
Source: `02-flags.tex:602–615`; `08-mixed.tex:918–928,1138–1225`; `03-separation.tex:91–205`. -/
theorem MixedWeightedChart.transition_sideWeight (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ (X.plan array R').working.transitions) :
    8 * (max 0 t.budget + 1) * (2 + X.extraWeight) ≤ (X.plan array R').working.minimumSideWeight := by
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have htW : t ∈ W.transitions := by
    change t ∈ (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working.transitions
    exact ht
  have hbudget : max 0 t.budget ≤ maxTransitionBudget W := by
    unfold maxTransitionBudget
    exact transitionBudget_le_fold W.transitions htW
  have hB := maxTransitionBudget_nonneg W
  have hP := maxPrefixMass_nonneg W
  have hD : (1 : ℝ) ≤ 1 + (maxDerivativeLength W : ℝ) := by
    have : (0 : ℝ) ≤ (maxDerivativeLength W : ℝ) := Nat.cast_nonneg _
    linarith
  have hM : (4 : ℝ) ≤ (m : ℝ) + 3 := by
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr X.nodes_pos.ne'
    exact_mod_cast (show 4 ≤ m + 3 by omega)
  have hbudgetFactor : 4 * (2 + 2 * max 0 t.budget) ≤
      ((m : ℝ) + 3) * (2 + 2 * maxTransitionBudget W) := by
    calc
      4 * (2 + 2 * max 0 t.budget) ≤ 4 * (2 + 2 * maxTransitionBudget W) := by
        gcongr
      _ ≤ ((m : ℝ) + 3) * (2 + 2 * maxTransitionBudget W) :=
        mul_le_mul_of_nonneg_right hM (by linarith)
  have hFactors : (1 : ℝ) ≤
      (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) :=
        mul_le_mul hD (by linarith [hP]) (by norm_num) (by linarith [hD])
  have hbase : 8 * (max 0 t.budget + 1) ≤
      (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) *
        (1 + maxPrefixMass W) * ((m : ℝ) + 3) := by
    calc
      8 * (max 0 t.budget + 1) = 4 * (2 + 2 * max 0 t.budget) := by ring
      _ ≤ ((m : ℝ) + 3) * (2 + 2 * maxTransitionBudget W) := hbudgetFactor
      _ = (2 + 2 * maxTransitionBudget W) * ((m : ℝ) + 3) := by ring
      _ ≤ ((2 + 2 * maxTransitionBudget W) * ((m : ℝ) + 3)) *
          ((1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W)) :=
        le_mul_of_one_le_right (by positivity) hFactors
      _ = (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) *
          (1 + maxPrefixMass W) * ((m : ℝ) + 3) := by ring
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hweight : 2 + X.extraWeight ≤
      2 + X.extraWeight + ∑ l ∈ requestedMainLabels W, X.labelWeight l := by
    linarith
  have hweight_nonneg : 0 ≤ 2 + X.extraWeight := by
    linarith [X.extraWeight_nonneg]
  have hbase_nonneg : 0 ≤
      (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) *
        (1 + maxPrefixMass W) * ((m : ℝ) + 3) := by
    positivity
  have hside : 8 * (max 0 t.budget + 1) * (2 + X.extraWeight) ≤ X.sideWeight W := by
    unfold sideWeight
    refine le_add_of_le_of_nonneg ?_ (X.finalDegreeSideWeight_nonneg W)
    refine le_add_of_le_of_nonneg ?_ (X.binDegreeSideWeight_nonneg W)
    calc
      8 * (max 0 t.budget + 1) * (2 + X.extraWeight) ≤
          ((2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) *
            (1 + maxPrefixMass W) * ((m : ℝ) + 3)) * (2 + X.extraWeight) :=
        mul_le_mul_of_nonneg_right hbase hweight_nonneg
      _ ≤ ((2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) *
            (1 + maxPrefixMass W) * ((m : ℝ) + 3)) *
            (2 + X.extraWeight + ∑ l ∈ requestedMainLabels W, X.labelWeight l) :=
        mul_le_mul_of_nonneg_left hweight hbase_nonneg
  exact le_trans hside (X.plan_sideWeight array R')

end Hilbert16.MixedLayers
