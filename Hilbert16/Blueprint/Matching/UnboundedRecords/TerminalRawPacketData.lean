import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `TerminalRawPacketData`

One declaration of `Hilbert16.Blueprint.Matching.UnboundedRecords`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

/-- Raw terminal packets are chosen TOGETHER with their compatible flag
chart and independent primitive inputs. The shared actual backgrounds and
free domain are explicit, so finite normalization and sum-of-squares
calculus can be applied without aligning arbitrary prior packet selectors.
Source: 11-counting.tex:838–871; 04-calculus.tex:245–354,623–652. -/
structure TerminalRawPacketData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  coordinates : RealFlagCoordinates signature ordinaryCount point
  Tag : Type
  context : RealPacketField Tag signature ordinaryCount point
  context_flag : FieldFlagIdentity context coordinates
  raw : Fin T.equationCount → RealPacketField Tag signature ordinaryCount point
  raw_flag : ∀ j, FieldFlagIdentity (raw j) coordinates
  /-- The raw packets are evaluated from the context by full maps, or they are packets of a frame
  library over the context (the chart route). Source: 04-calculus.tex:95–158,245–313;
  11-counting.tex:838–871. -/
  raw_source : ContextPacketSource context.core context.data (fun j => (raw j).core)
  backgroundAtlas : ∀ j, (raw j).core.backgroundAtlas = context.core.backgroundAtlas
  background : ∀ j, (raw j).core.background = context.core.background
  logarithm : ∀ j, (raw j).core.logarithm = context.core.logarithm
  lift : ∀ j, (raw j).core.realLift = context.core.realLift
  free_domain : ∀ j, (raw j).core.freeDomain = context.core.freeDomain
  map : Space (ordinaryCount + freeCount) → Space ((a + n + extra) + T.added)
  map_continuous : ContinuousOn map coordinates.domain
  input : ∀ j, TerminalCallFlagInput (T.call j) coordinates map
  /-- The union of the anchors' graph-uniqueness, strict-domain and recovery neighbourhoods,
  chosen separately for every anchor; the graph domain, the residual identities and the recovery
  are asked on it only. Source: 11-counting.tex:670–702,911–923. -/
  selected : Set (Space (ordinaryCount + freeCount)) := Set.univ
  selected_open : IsOpen selected := by exact isOpen_univ
  reference_selected : ∀ q, coordinates.reference q ∈ selected := by
    exact fun _ => Set.mem_univ _
  raw_identity : ∀ j x, x ∈ (raw j).core.realDomain → x ∈ selected →
    (raw j).value x = (T.equation j).eval (map x)
  target_room : ∀ x ∈ context.core.realDomain, x ∈ selected → map x ∈ T.domain
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  hit : ∀ q, map (coordinates.reference q) =
    Fin.append (sequence (T.subsequence (subsequence q)))
      (T.graph.branch (sequence (T.subsequence (subsequence q))))
  retainedFree : Fin freeCount
  /-- The recovery of the retained old free input at each anchor, by that anchor's locally
  invertible affine and lifted logarithmic flag changes. It is asked only near that anchor's
  reference point; anchors are not compared. Source: 11-counting.tex:683–697,911–923. -/
  recover : ℕ → Space (a + n + extra) → ℝ
  free_recovery : ∀ q, ∀ᶠ x in 𝓝 (coordinates.reference q),
    x ∈ context.core.realDomain → x ∈ selected →
    (∀ j, x ∈ (raw j).core.realDomain ∧ (raw j).value x = 0) →
      recover q (fun j => map x (Fin.castAdd T.added j)) =
        x (Fin.natAdd ordinaryCount retainedFree)
