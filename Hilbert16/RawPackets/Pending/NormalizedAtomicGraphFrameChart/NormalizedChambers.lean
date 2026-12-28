import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineLinearForms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.FiniteAffineRooms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ModelLinearReadings
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The actual normalized call chambers on one flag product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Ordinary calls impose no clock chamber; large calls retain their actual
finite chamber from normalization. -/
def callChamberCount {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : ℕ :=
  match R with
  | .ordinary .. => 0
  | .large room => room.constraintCount

def callChamberLinear {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : Fin (callChamberCount R) → (Space d →L[ℝ] ℝ) :=
  match R with
  | .ordinary .. => fun i => Fin.elim0 i
  | .large room => fun i =>
      (∑ j, room.coefficient i j • primitiveClockLinear P.primitive.model j).comp
        (primitiveArgumentLinear P)

def callChamberLower {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : Fin (callChamberCount R) → ℝ :=
  match R with
  | .ordinary .. => fun i => Fin.elim0 i
  | .large room => room.lower

/-- The same normalized chamber forms keep their original positive margin
along the actual enlarged sequence. Source: 10-terminal.tex:973–1029. -/
theorem callChamber_margin {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) (i : Fin (callChamberCount R)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop,
      callChamberLower R i + ε ≤ callChamberLinear R i (z q) := by
  cases R with
  | ordinary => exact Fin.elim0 i
  | large room =>
    simpa [callChamberLower, callChamberLinear, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply] using room.margin i

/-- The actual normalized large-call inequalities share one fixed product
room for the same retained affine chart. No chamber, margin or scale
comparison is supplied in addition to the original normalized graph data.
Source: 02-flags.tex:197–259; 10-terminal.tex:973–1029;
11-counting.tex:838–871. -/
theorem normalized_graph_clock_chamber_room
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q)))
    (ordinaryRoom : Set (Space E.ordinaryCount)) (hroom : IsOpen ordinaryRoom)
    (hb : E.flag.ordinaryLimit ∈ ordinaryRoom) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.closedBall E.flag.ordinaryLimit radius ⊆ C.ordinaryDomain ∩ ordinaryRoom ∧
      ∃ U : Set (Space E.freeCount), IsOpen U ∧ U ⊆ C.freeDomain ∧
        (∀ᶠ q in atTop,
          (fun j => C.reference q (Fin.castAdd E.freeCount j)) ∈ Metric.ball E.flag.ordinaryLimit radius ∧
          (fun j => C.reference q (Fin.natAdd E.ordinaryCount j)) ∈ U) ∧
        ∀ t ∈ Metric.closedBall E.flag.ordinaryLimit radius, ∀ s ∈ U, ∀ j,
          ∀ i : Fin (callChamberCount (N.calls j)),
            callChamberLower (N.calls j) i <
              callChamberLinear (N.calls j) i (retainedAffineMap D E C (Fin.append t s)) := by
  classical
  let I := Σ j : Fin N.graph.callCount, Fin (callChamberCount (N.calls j))
  let f : I → Space (E.ordinaryCount + E.freeCount) → ℝ := fun i x =>
    callChamberLinear (N.calls i.1) i.2 (retainedAffineMap D E C x)
  let lower : I → ℝ := fun i => callChamberLower (N.calls i.1) i.2
  have haffine : ∀ i, FlagAffine C (f i) := fun i =>
    retainedAffineMap_linear_affine D E C hdependent hlogs (callChamberLinear (N.calls i.1) i.2)
  have hcontinuous : ∀ i, ContinuousOn (f i) C.domain := fun i =>
    (callChamberLinear (N.calls i.1) i.2).continuous.comp_continuousOn
      (retainedAffineMap_continuous D E C)
  have hmargin : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, lower i + ε ≤ f i (C.reference q) := by
    intro i
    obtain ⟨ε, hε, hmargin⟩ := callChamber_margin (N.calls i.1) i.2
    refine ⟨ε, hε, ?_⟩
    filter_upwards [(D.strictMono.comp E.strictMono).tendsto_atTop.eventually hmargin] with q hq
    change callChamberLower (N.calls i.1) i.2 + ε ≤
      callChamberLinear (N.calls i.1) i.2 (retainedAffineMap D E C (C.reference q))
    rw [hhit q]
    exact hq
  obtain ⟨radius, hpositive, hinside, U, hopen, hsubset, hcovered, hconditions⟩ :=
    finite_affine_margin_product_room C ordinaryRoom hroom hb f lower haffine hcontinuous hmargin
  exact ⟨radius, hpositive, hinside, U, hopen, hsubset, hcovered,
    fun t ht s hs j i => hconditions t ht s hs ⟨j, i⟩⟩

end Hilbert16.RawPackets
