import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Fixed finite coherence from common comparison tubes

The old stack fixes the comparison order before later packet requests.
Its geometric construction returns actual lifted equations and convex
rooms containing both tested roots. The common-tube uniqueness theorem
then gives the intrinsic sheet coherence used by packet construction.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q}

/-- The precise geometric construction needed for fixed-order sheet
coherence. Orders precede every later derivative/transition request;
family thresholds and the comparison constant precede every tested pair.
The conclusion retains actual common equations and full convex tubes.
Their construction from lower-jet interpolation is a separate obligation.
Source: 04-calculus.tex:795–855,927–939. -/
structure SheetComparisonTubeConstruction (P : OrdinaryImplicitProblem Tag F n q b root)
    (branch : Space (n + k) → Space q) where
  previousOrder : ℕ
  order : ℕ
  tubeOrder : ℕ
  tubeOrder_positive : 0 < tubeOrder
  interpolation_room : previousOrder + 2 < tubeOrder
  order_covers_tube : tubeOrder ≤ order
  plan : ∀ R : PacketRequest m n k b, QuantitativePacketPlan R
  comparison : ∀ (R R' : PacketRequest m n k b) (ι ι' : Type)
    (A : ControlledPacketTests F b (plan R).working ι)
    (A' : ControlledPacketTests F b (plan R').working ι'),
    A.Covers (plan R).comparisons → A'.Covers (plan R').comparisons →
    ∃ (H H' : RateThreshold m) (C : ℝ), 0 < C ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' sign band z
        (S : TestedSheet P sign band ((A.test i).input z))
        (S' : TestedSheet P sign band ((A'.test i').input z)),
      order ≤ (plan R).working.jetOrder → order ≤ (plan R').working.jetOrder →
      TestsJetEquivalent order (A.test i) (A'.test i') z → S.lift = S'.lift →
      z ∈ ((A.test i).geometry.room sign band).domain →
      z ∈ ((A'.test i').geometry.room sign band).domain →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      InComparisonTube branch (A.test i) sign band z S tubeOrder C →
      InComparisonTube branch (A'.test i') sign band z S' tubeOrder C →
        Nonempty (CommonSheetComparisonTube S S')

/-- Actual common convex comparison tubes discharge the exact shared
SheetCoherence interface, preserving its order and all request/family
quantifiers. No additional coherence package is used.
Source: 04-calculus.tex:927–939. -/
def sheetCoherenceOfComparisonTubes {P : OrdinaryImplicitProblem Tag F n q b root}
    {branch : Space (n + k) → Space q} (K : SheetComparisonTubeConstruction P branch) :
    SheetCoherence P branch where
  previousOrder := K.previousOrder
  order := K.order
  tubeOrder := K.tubeOrder
  tubeOrder_positive := K.tubeOrder_positive
  interpolation_room := K.interpolation_room
  order_covers_tube := K.order_covers_tube
  plan := K.plan
  coherence := by
    intro R R' ι ι' A A' hA hA'
    obtain ⟨H, H', C, hC, hH, hH', hcompare⟩ := K.comparison R R' ι ι' A A' hA hA'
    refine ⟨H, H', C, hC, hH, hH', ?_⟩
    intro i i' sign band z S S' horder horder' hjets hlift hroom hroom' hready hready' hT hT'
    exact (hcompare i i' sign band z S S' horder horder' hjets hlift hroom hroom'
      hready hready' hT hT').some.same_germ

/-- Existence of the actual comparison construction implies existence of
the intrinsic coherence record, without changing the real branch. -/
theorem sheet_coherence_from_comparison_tubes
    {P : OrdinaryImplicitProblem Tag F n q b root} {branch : Space (n + k) → Space q}
    (K : SheetComparisonTubeConstruction P branch) : Nonempty (SheetCoherence P branch) :=
  ⟨sheetCoherenceOfComparisonTubes K⟩

#print axioms sheetCoherenceOfComparisonTubes
#print axioms sheet_coherence_from_comparison_tubes

end Hilbert16.Blueprint
