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
# The side weight a weighted plan reserves for each bin transition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem binDegreeWeight_le_foldr (X : MixedWeightedChart word A) (l : List (TransitionRequest m))
    {t : TransitionRequest m} (ht : t ∈ l) :
    X.binDegreeWeight t ≤ l.foldr (fun t s => max (X.binDegreeWeight t) s) 0 := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
      simp only [List.mem_cons] at ht
      simp only [List.foldr]
      rcases ht with rfl | ht
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih ht)

/-- The plans reserve for each requested transition its bin-transition weight.
Source: `02-flags.tex:602–615`; `08-mixed.tex:1138–1225`. -/
theorem MixedWeightedChart.bin_sideWeight (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ (X.plan array R').working.transitions) :
    X.binDegreeWeight t ≤ (X.plan array R').working.minimumSideWeight := by
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have htW : t ∈ W.transitions := by
    change t ∈ (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working.transitions
    exact ht
  have hbase := binDegreeWeight_le_foldr X W.transitions htW
  have hbase0 : 0 ≤ W.transitions.foldr (fun t s => max (X.binDegreeWeight t) s) 0 :=
    (X.binDegreeWeight_nonneg t).trans hbase
  have hfactor : (1 : ℝ) ≤ 4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ)) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ maxDerivativeLength W := Nat.cast_nonneg _
    nlinarith [mul_nonneg hm hd]
  have hbin : X.binDegreeWeight t ≤ X.binDegreeSideWeight W :=
    hbase.trans (le_mul_of_one_le_left hbase0 hfactor)
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hside : X.binDegreeWeight t ≤ X.sideWeight W := by
    unfold sideWeight
    refine le_add_of_le_of_nonneg ?_ (X.finalDegreeSideWeight_nonneg W)
    refine hbin.trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [maxTransitionBudget_nonneg W])
      (by positivity)) (by linarith [maxPrefixMass_nonneg W])) (by positivity))
      (by linarith [X.extraWeight_nonneg])
  exact le_trans hside (X.plan_sideWeight array R')

end Hilbert16.MixedLayers
