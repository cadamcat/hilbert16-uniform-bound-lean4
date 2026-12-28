import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.ParentChamberRoom
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineLinearForms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearRealChart
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The forward chamber of a normalized terminal graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.FlagSequences Hilbert16.RawPackets
open Set Filter
open scoped Topology

/-- Select one closed ordinary ball and the full open free room of its
normalized call inequalities. The selected room admits a tail of the
original references and every continued real free path on its own tail.
Source: 02-flags.tex:197–259,288–337; 10-terminal.tex:973–1029;
11-counting.tex:838–871. -/
theorem normalizedGraph_maximalChamber_with_forwardFreeSet
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (full : C.freeDomain = positiveFreeDomain E.freeCount)
    (dependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (logs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (hit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q)))
    (ordinaryRoom : Set (Space E.ordinaryCount)) (openRoom : IsOpen ordinaryRoom)
    (memRoom : E.flag.ordinaryLimit ∈ ordinaryRoom) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall E.flag.ordinaryLimit r ⊆ C.ordinaryDomain ∩ ordinaryRoom ∧
      ∃ U : Set (Space E.freeCount), IsOpen U ∧ U ⊆ C.freeDomain ∧
        (∀ᶠ q in atTop,
          (fun j => C.reference q (Fin.castAdd E.freeCount j)) ∈ Metric.ball E.flag.ordinaryLimit r ∧
          (fun j => C.reference q (Fin.natAdd E.ordinaryCount j)) ∈ U) ∧
        (∀ t ∈ Metric.closedBall E.flag.ordinaryLimit r, ∀ s ∈ U, ∀ j,
          ∀ i : Fin (callChamberCount (N.calls j)),
            callChamberLower (N.calls j) i <
              callChamberLinear (N.calls j) i (retainedAffineMap D E C (Fin.append t s))) ∧
        ForwardFreeSet E.signature E.flag.ordinaryLimit U := by
  classical
  obtain ⟨r, radius, closedInside, V, _, sub, covered, inequalities⟩ :=
    normalized_graph_clock_chamber_room N D E C dependent logs hit ordinaryRoom openRoom memRoom
  let I := Σ j : Fin N.graph.callCount, Fin (callChamberCount (N.calls j))
  let f : I → Space (E.ordinaryCount + E.freeCount) → ℝ := fun i x =>
    callChamberLinear (N.calls i.1) i.2 (retainedAffineMap D E C x)
  let lower : I → ℝ := fun i => callChamberLower (N.calls i.1) i.2
  let O := Metric.closedBall E.flag.ordinaryLimit r
  let U := parentChamberFreeRoom C O f lower
  have ordinary (t : Space E.ordinaryCount) (ht : t ∈ O) : t ∈ C.ordinaryDomain :=
    (closedInside ht).1
  have continuous (i : I) : ContinuousOn (f i) C.domain :=
    (callChamberLinear (N.calls i.1) i.2).continuous.comp_continuousOn
      (retainedAffineMap_continuous D E C)
  have openU : IsOpen U :=
    isOpen_parentChamberFreeRoom C (isCompact_closedBall _ _) ordinary f lower continuous
  have inside : V ⊆ U := fun v hv =>
    ⟨sub hv, fun t ht i => inequalities t ht v hv i.1 i.2⟩
  have tail : ∀ᶠ q in atTop,
      (fun j => C.reference q (Fin.castAdd E.freeCount j)) ∈ Metric.ball E.flag.ordinaryLimit r ∧
      (fun j => C.reference q (Fin.natAdd E.ordinaryCount j)) ∈ U :=
    covered.mono fun q hq => ⟨hq.1, inside hq.2⟩
  refine ⟨r, radius, closedInside, U, openU, fun _ hv => hv.1, tail, ?_, ?_⟩
  · intro t ht s hs j i
    exact hs.2 t ht ⟨j, i⟩
  · have positive (v : Space E.freeCount) (hv : ∀ j, 0 < v j) : v ∈ C.freeDomain :=
      full.symm ▸ hv
    have affine (i : I) : FlagAffine C (f i) :=
      retainedAffineMap_linear_affine D E C dependent logs (callChamberLinear (N.calls i.1) i.2)
    exact forwardFreeSet_of_maximalChamber C radius ordinary positive f lower affine
      (tail.mono fun _ hq => hq.2)

/-- Read the selected chamber law on any core of that same room. -/
theorem normalizedGraph_maximalChamber
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (full : C.freeDomain = positiveFreeDomain E.freeCount)
    (dependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (logs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (hit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q)))
    (ordinaryRoom : Set (Space E.ordinaryCount)) (openRoom : IsOpen ordinaryRoom)
    (memRoom : E.flag.ordinaryLimit ∈ ordinaryRoom) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall E.flag.ordinaryLimit r ⊆ C.ordinaryDomain ∩ ordinaryRoom ∧
      ∃ U : Set (Space E.freeCount), IsOpen U ∧ U ⊆ C.freeDomain ∧
        (∀ᶠ q in atTop,
          (fun j => C.reference q (Fin.castAdd E.freeCount j)) ∈ Metric.ball E.flag.ordinaryLimit r ∧
          (fun j => C.reference q (Fin.natAdd E.ordinaryCount j)) ∈ U) ∧
        (∀ t ∈ Metric.closedBall E.flag.ordinaryLimit r, ∀ s ∈ U, ∀ j,
          ∀ i : Fin (callChamberCount (N.calls j)),
            callChamberLower (N.calls j) i <
              callChamberLinear (N.calls j) i (retainedAffineMap D E C (Fin.append t s))) ∧
        ∀ {Tag : Type} (K : PacketCore Tag E.signature E.ordinaryCount E.flag.ordinaryLimit),
          K.freeDomain = U → RootForwardFreeRoom K := by
  obtain ⟨r, pos, inside, U, openU, subsetU, tail, chambers, forward⟩ :=
    normalizedGraph_maximalChamber_with_forwardFreeSet N D E C full dependent logs hit
      ordinaryRoom openRoom memRoom
  refine ⟨r, pos, inside, U, openU, subsetU, tail, chambers, ?_⟩
  intro Tag K room
  change ForwardFreeSet _ _ K.freeDomain
  rwa [room]

#print axioms normalizedGraph_maximalChamber_with_forwardFreeSet
#print axioms normalizedGraph_maximalChamber

end Hilbert16.LocalElimination
