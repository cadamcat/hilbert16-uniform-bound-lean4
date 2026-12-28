import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ControlledFamilySum
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Evaluation over a disjoint union of reference families
Source: 04-calculus.tex:36–77,795–812,839–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {B : ControlledPacketTests F b R κ}
  {oldSource : Set (Space (n + k))} {oldFree : Set (Space k)} {farA farB : RateThreshold m}

/-- The chosen evaluation preserves the comparison functions on the
reference ray. It can therefore read additional numerical comparisons
at every ready reference column. -/
structure GraphEvaluationFamily.KeepsComparisons
    (V : GraphEvaluationFamily oldSource oldFree A farA) : Prop where
  threshold : V.actual.threshold = A.threshold
  eval_eq : ∀ i (e : RateExpression m), EqOn (e.eval (V.actual.test i).path) (e.eval (A.test i).path)
    (Ici ((A.test i).workingAnchor - R.backstep))

/-- Add another list of comparisons at the reference targets without
changing the selected tests. -/
def GraphEvaluationFamily.appendFar (V : GraphEvaluationFamily oldSource oldFree A farA)
    (keeps : V.KeepsComparisons) (farB : RateThreshold m) :
    GraphEvaluationFamily oldSource oldFree A ⟨farA.comparisons ++ farB.comparisons⟩ :=
  { V with
    ready := fun i z target => by
      obtain ⟨paidA, paidB⟩ := (RateThreshold.ready_append farA farB).mp target.1.2.2
      obtain ⟨start, rates, far⟩ := V.ready i z ⟨⟨target.1.1, target.1.2.1, paidA⟩, target.2⟩
      refine ⟨start, rates, (RateThreshold.ready_append farA farB).mpr ⟨far, fun e he => ?_⟩⟩
      rw [keeps.eval_eq i e.1 target.1.1]
      exact paidB e he }

/-- The selected tests of two evaluation families cover every target of
their disjoint union under the appended threshold. -/
def GraphEvaluationFamily.sum (V : GraphEvaluationFamily oldSource oldFree A farA)
    (Y : GraphEvaluationFamily oldSource oldFree B farB) (threshold : B.threshold = A.threshold)
    (keepsV : V.KeepsComparisons) (keepsY : Y.KeepsComparisons) :
    GraphEvaluationFamily oldSource oldFree (sumControlledFamilies A B threshold)
      ⟨farA.comparisons ++ farB.comparisons⟩ where
  actual := sumControlledFamilies V.actual Y.actual (keepsY.threshold.trans (threshold.trans keepsV.threshold.symm))
  free_log_eq i := by
    cases i with
    | inl i => exact V.free_log_eq i
    | inr i => exact Y.free_log_eq i
  ordinary_eq i := by
    cases i with
    | inl i => exact V.ordinary_eq i
    | inr i => exact Y.ordinary_eq i
  free_anchor_eq i := by
    cases i with
    | inl i => exact V.free_anchor_eq i
    | inr i => exact Y.free_anchor_eq i
  uncapped_anchor_eq i := by
    cases i with
    | inl i => exact V.uncapped_anchor_eq i
    | inr i => exact Y.uncapped_anchor_eq i
  anchor_le i := by
    cases i with
    | inl i => exact V.anchor_le i
    | inr i => exact Y.anchor_le i
  real_background_eq i := by
    cases i with
    | inl i => exact V.real_background_eq i
    | inr i => exact Y.real_background_eq i
  ready i z target := by
    obtain ⟨paidA, paidB⟩ := (RateThreshold.ready_append farA farB).mp target.1.2.2
    cases i with
    | inl i =>
      have refTarget : ChartTarget oldFree A farA i z :=
        ⟨⟨target.1.1, target.1.2.1, paidA⟩, target.2⟩
      obtain ⟨start, rates, far⟩ := V.ready i z refTarget
      refine ⟨start, rates, (RateThreshold.ready_append farA farB).mpr ⟨far, fun e he => ?_⟩⟩
      change e.2 ≤ e.1.eval (V.actual.test i).path z.re
      rw [keepsV.eval_eq i e.1 refTarget.1.1]
      exact paidB e he
    | inr i =>
      have refTarget : ChartTarget oldFree B farB i z :=
        ⟨⟨target.1.1, threshold ▸ target.1.2.1, paidB⟩, target.2⟩
      obtain ⟨start, rates, far⟩ := Y.ready i z refTarget
      refine ⟨start, ?_, (RateThreshold.ready_append farA farB).mpr ⟨fun e he => ?_, far⟩⟩
      · change RateReady V.actual.threshold (Y.actual.test i).path z.re
        rw [keepsV.threshold, ← threshold, ← keepsY.threshold]
        exact rates
      · change e.2 ≤ e.1.eval (Y.actual.test i).path z.re
        rw [keepsY.eval_eq i e.1 refTarget.1.1]
        exact paidA e he

/-- Select evaluations for a reference family with the same tests and
numerical threshold under the given index map. -/
def GraphEvaluationFamily.reindexOn (V : GraphEvaluationFamily oldSource oldFree A farA)
    (index : κ → ι) (tests : ∀ i, B.test i = A.test (index i)) (threshold : B.threshold = A.threshold) :
    GraphEvaluationFamily oldSource oldFree B farA where
  actual := V.actual.reindex index
  free_log_eq i := by rw [tests i]; exact V.free_log_eq (index i)
  ordinary_eq i := by rw [tests i]; exact V.ordinary_eq (index i)
  free_anchor_eq i := by rw [tests i]; exact V.free_anchor_eq (index i)
  uncapped_anchor_eq i := by rw [tests i]; exact V.uncapped_anchor_eq (index i)
  anchor_le i := by rw [tests i]; exact V.anchor_le (index i)
  real_background_eq i := by rw [tests i]; exact V.real_background_eq (index i)
  ready i z target := V.ready (index i) z (by
    unfold ChartTarget ForwardTarget at target ⊢
    simpa only [threshold, tests i] using target)

#print axioms GraphEvaluationFamily.appendFar
#print axioms GraphEvaluationFamily.sum
#print axioms GraphEvaluationFamily.reindexOn

end Hilbert16.CleanRoom
