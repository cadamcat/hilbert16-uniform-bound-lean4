import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Retest.PrefixSupport

/-!
# `CommonFlagPacketSystem`

One declaration of `Hilbert16.Blueprint.Matching.UnboundedRecords`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

/-- Every residual is an actual packet on one saturated independent flag.
Current nonzero exponential factors normalize its two formal sign trees;
the scalar equation is the sum of their real squares. The retained original
tuple recovers a specified free input whenever that scalar equation vanishes.
Source: 11-counting.tex:838–879,911–930. -/
structure CommonFlagPacketSystem {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  coordinates : RealFlagCoordinates signature ordinaryCount point
  Tag : Type
  raw : Fin T.equationCount → RealPacketField Tag signature ordinaryCount point
  raw_flag : ∀ j, FieldFlagIdentity (raw j) coordinates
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
  normalized : Fin T.equationCount → RealPacketField Tag signature ordinaryCount point
  exponent : Fin T.equationCount → Retest.FlagExponent scaleCount
  positive : ∀ j, (normalized j).Positive
  normalized_flag : ∀ j, FieldFlagIdentity (normalized j) coordinates
  raw_room : ∀ j, (normalized j).core.realDomain ⊆ (raw j).core.realDomain
  normalization : ∀ j x, x ∈ (normalized j).core.realDomain →
    (raw j).value x = (normalized j).monomial (exponent j) x * (normalized j).value x
  scalar : RealPacketField Tag signature ordinaryCount point
  scalar_flag : FieldFlagIdentity scalar coordinates
  scalar_positive : scalar.Positive
  scalar_room : ∀ j, scalar.core.realDomain ⊆ (normalized j).core.realDomain
  sum_squares : ∀ x ∈ scalar.core.realDomain,
    scalar.value x = ∑ j, (normalized j).value x ^ 2
  target_room : ∀ x ∈ scalar.core.realDomain, x ∈ selected → map x ∈ T.domain
  anchors : PacketRegimeWitness scalar.core
  reference : ∀ q, anchors.point q = coordinates.reference q
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  hit : ∀ q, map (anchors.point q) =
    Fin.append (sequence (T.subsequence (subsequence q)))
      (T.graph.branch (sequence (T.subsequence (subsequence q))))
  retainedFree : Fin freeCount
  /-- The recovery of the retained old free input at each anchor, by that anchor's locally
  invertible affine and lifted logarithmic flag changes. It is asked only near that anchor's
  reference point; anchors are not compared. Source: 11-counting.tex:683–697,911–923. -/
  recover : ℕ → Space (a + n + extra) → ℝ
  free_recovery : ∀ q, ∀ᶠ x in 𝓝 (coordinates.reference q),
    x ∈ scalar.core.realDomain → x ∈ selected → scalar.value x = 0 →
    recover q (fun j => map x (Fin.castAdd T.added j)) =
      x (Fin.natAdd ordinaryCount retainedFree)
