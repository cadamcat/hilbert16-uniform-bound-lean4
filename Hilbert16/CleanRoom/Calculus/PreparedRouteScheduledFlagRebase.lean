import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetainedCopy
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Tools.PrimitiveFlagRebase
import Hilbert16.FlagSequences.FlagOperations
/-! # The same added coordinates on the current and primitive flags -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open PreparedRetainedFlagChart
open scoped Topology

variable {m n k l : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}

/-- The current expansion and the test over an earlier reference have
the same additional independent values and row germs. Retained scales
are read separately in the two charts.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–269,387–400`. -/
structure ScheduledFlagRebase (S : FlagSaturation O) (f : Fin k ↪o Fin S.freeCount)
    (earlier : OrdinaryFlag F l) (clock : ℕ → ℕ) where
  selected : ℕ → ℕ
  strict : StrictMono selected
  test : FlagSaturation earlier
  free : Fin k ↪o Fin test.freeCount
  size : test.ordinaryCount = (S.ordinaryCount - n) + l
  scales : test.scaleCount = S.scaleCount
  frees : test.freeCount = S.freeCount
  signature : HEq test.signature S.signature
  nodes : HEq test.oldNode S.oldNode
  inputs : HEq free f
  sequence : test.subsequence = clock ∘ selected
  legal : FloorPlan.eligible test free
  retained : PreparedRetainedFlagChart test
  insertedOrdinary : ∀ a (j : Fin test.ordinaryCount) (i : Fin S.ordinaryCount),
    j.val = i.val → j.val < S.ordinaryCount - n → test.flag.ordinary a j = S.flag.ordinary (selected a) i
  insertedFree : ∀ a (j : Fin test.freeCount) (i : Fin S.freeCount), j.val = i.val → i ∉ range f →
    test.flag.sequence.scale a (test.signature.freeNode j) =
      S.flag.sequence.scale (selected a) (S.signature.freeNode i)
  rows : ∀ (i : Fin S.scaleCount) (j : Fin test.scaleCount),
    i ∉ range S.oldNode → i ∉ range S.signature.freeNode → j.val = i.val → j ∉ range test.oldNode →
    ∃ h : Space (S.ordinaryCount - n) → ℝ, AnalyticAt ℝ h 0 ∧
      (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
        S.flag.backgroundValue i (Fin.append u z) = h (FloorPlan.additions S u)) ∧
      (∀ᶠ a in atTop, S.flag.sequence.background a i = h (FloorPlan.additions S (S.flag.ordinary a))) ∧
      ∀ᶠ u in 𝓝 test.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ test.flag.chart →
        test.flag.backgroundValue j (Fin.append u z) =
          h (fun t : Fin (S.ordinaryCount - n) => u ⟨t.val, by omega⟩)

/-- Select before forming the new primitive test. The changed free
positions need only have vanishing absolute displacements. -/
theorem scheduled_flag_rebase (S : FlagSaturation O) (f : Fin k ↪o Fin S.freeCount)
    (legal : FloorPlan.eligible S f) (earlier : OrdinaryFlag F l)
    (clock : ℕ → ℕ) (grows : StrictMono clock)
    (near : ∀ i, Tendsto (fun q => earlier.sequence.scale (clock q) (F.freeNode i) -
      S.flag.sequence.scale q (S.signature.freeNode (f i))) atTop (𝓝 0)) :
    Nonempty (ScheduledFlagRebase S f earlier clock) := by
  obtain ⟨s, W, g, size, strict, scales, frees, signature, nodes, inputs, seq, ok, ord, free, rows⟩ :=
    FloorPlan.reference_rebase S earlier f legal clock grows near
  refine ⟨⟨s, strict, retainedCopy ok, g, size, scales, frees, signature, nodes, inputs, seq,
    retainedCopy_eligible ok, retainedCopy_retained ok, ord, free, ?_⟩⟩
  intro i j fresh dep same unused
  obtain ⟨h, an, current, previous⟩ := rows i fresh dep
  refine ⟨h, an, current, ?_, ?_⟩
  · filter_upwards [S.flag.ordinary_converges.eventually current] with a ha
    rw [S.flag.background_identity a i dep]
    exact ha _ (S.flag.selected_inside a)
  · filter_upwards [previous j same] with u hu z hz
    exact (retainedCopy_fresh ok j unused _).trans (hu z hz.1)

#print axioms scheduled_flag_rebase

end Hilbert16.CleanRoom.Route
