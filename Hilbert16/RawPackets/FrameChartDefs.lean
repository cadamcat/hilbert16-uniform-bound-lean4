import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.ChartFrameCohortSource
/-!
# Atomic frame charts of divergent enlarged terminal tuples: the chart record

After the finite terminal reductions, the enlarged divergent tuple is
written on one saturated real flag chart. Large coordinates are affine
in the current scales with ordinary analytic remainders. The initial affine
form is retained until the atomic packets are built. Every call is a bounded-clock ordinary input or an
admitted large-clock flag input. A common open product room carries the
graph domain and the recovery of one old free input.
Source: 11-counting.tex:704–778,838–871; 02-flags.tex:92–188;
10-terminal.tex:9–47,846–946.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/-- A chart function in elementary flag form: a linear combination of the
current dependent scales and an ordinary analytic remainder, plus an
ordinary analytic multiple of one current exponential monomial. Large
coordinates use the first part, since the initial basis scales have been
converted to dependent logarithmic nodes; a promoted ordinary coordinate
uses the second.
Source: 02-flags.tex:109–118,159–188; 11-counting.tex:840–849. -/
def FlagElementary {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (f : Space (n + k) → ℝ) : Prop :=
  ∃ (c ν : Fin m → ℝ) (r g : Space n → ℝ),
    (∀ l, c l ≠ 0 → l ∉ Set.range F.freeNode) ∧
    AnalyticOnNhd ℝ r C.ordinaryDomain ∧ AnalyticOnNhd ℝ g C.ordinaryDomain ∧
      ∀ x ∈ C.domain, f x = ∑ l, c l * C.scale x l + r (fun j => x (Fin.castAdd k j)) +
        g (fun j => x (Fin.castAdd k j)) * Real.exp (-(∑ l, ν l * C.scale x l))

/-- An enlarged coordinate before ordinary promotion: an affine combination of
converted dependent scales and an ordinary analytic remainder. Logarithmic
insertion keeps the old scale values, so this form survives finite saturation.
Source: 11-counting.tex:838–849; 02-flags.tex:109–133. -/
def FlagAffine {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (f : Space (n + k) → ℝ) : Prop :=
  ∃ (c : Fin m → ℝ) (r : Space n → ℝ),
    (∀ l, c l ≠ 0 → l ∉ Set.range F.freeNode) ∧
    AnalyticOnNhd ℝ r C.ordinaryDomain ∧
      ∀ x ∈ C.domain, f x = ∑ l, c l * C.scale x l + r (fun j => x (Fin.castAdd k j))

/-- The flag chart, call inputs and common room selected jointly with a
divergent enlarged graph and its atomic presentation. The room is an open
product of an ordinary neighborhood of the chart point and an open free
set; it contains a tail of the chart reference. On the union `selected` of
neighbourhoods chosen separately for every anchor it maps into the graph domain;
near each anchor it recovers one old free input wherever the presented residuals vanish.
Source: 11-counting.tex:704–778,838–871; 02-flags.tex:92–188;
10-terminal.tex:9–47,846–946. -/
structure AtomicFrameChart {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (A : TerminalAtomicPresentation T) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  coordinates : RealFlagCoordinates signature ordinaryCount point
  roomOrdinary : Set (Space ordinaryCount)
  roomOrdinary_open : IsOpen roomOrdinary
  roomOrdinary_contains : point ∈ roomOrdinary
  roomOrdinary_subset : roomOrdinary ⊆ coordinates.ordinaryDomain
  roomFree : Set (Space freeCount)
  roomFree_open : IsOpen roomFree
  roomFree_subset : roomFree ⊆ coordinates.freeDomain
  map : Space (ordinaryCount + freeCount) → Space ((a + n + extra) + T.added)
  map_continuous : ContinuousOn map coordinates.domain
  elementary : ∀ i, FlagElementary coordinates (fun x => map x i)
  /-- The initial affine reduction is retained until the atomic packets are built.
  Source: 11-counting.tex:838–849; 02-flags.tex:109–133. -/
  affine : ∀ i, FlagAffine coordinates (fun x => map x i)
  input : ∀ j, TerminalCallFlagInput (T.call j) coordinates map
  /-- On each actual large-clock input, select the derivative packets with
  their concrete raw determinations and common-response recipe on the same
  canonical array. The extension and free room may depend on the input and
  derivative word; restriction retains the source on each selected packet.
  Source: 04-calculus.tex:95–122; 10-terminal.tex:848–858;
  11-counting.tex:864–871. -/
  chart_sources : ∀ j, match input j with
    | .ordinary .. => True
    | .primitive flagMap _ => ∀ word,
        ChartFramedWithCohortSource flagMap word
          ((T.call j).primitive.library.packet scaleCount ordinaryCount freeCount
            signature point coordinates flagMap word).core.tree.array
  ordinary_arguments : ∀ i, match A.atom i with
    | .ordinaryAnalytic arity op slot =>
        ∃ args : Space ordinaryCount → Space arity,
          AnalyticOnNhd ℝ args coordinates.ordinaryDomain ∧
          (∀ x ∈ coordinates.domain, args (fun j => x (Fin.castAdd freeCount j)) =
            fun j => map x (slot j)) ∧
          ∀ t ∈ coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius
    | _ => True
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  hit : ∀ q, map (coordinates.reference q) =
    Fin.append (sequence (T.subsequence (subsequence q)))
      (T.graph.branch (sequence (T.subsequence (subsequence q))))
  covered : ∀ᶠ q in atTop,
    (fun j => coordinates.reference q (Fin.castAdd freeCount j)) ∈ roomOrdinary ∧
      (fun j => coordinates.reference q (Fin.natAdd ordinaryCount j)) ∈ roomFree
  /-- The union of the anchors' graph-uniqueness, strict-domain and recovery neighbourhoods,
  chosen separately for every anchor; the graph domain, the residual identities and the recovery
  are asked on it only. Source: 11-counting.tex:670–702,911–923. -/
  selected : Set (Space (ordinaryCount + freeCount))
  selected_open : IsOpen selected
  reference_selected : ∀ q, coordinates.reference q ∈ selected
  target_room : ∀ x, (fun j => x (Fin.castAdd freeCount j)) ∈ roomOrdinary →
    (fun j => x (Fin.natAdd ordinaryCount j)) ∈ roomFree → x ∈ selected → map x ∈ T.domain
  retainedFree : Fin freeCount
  /-- The recovery of the retained old free input at each anchor, by that anchor's locally
  invertible affine and lifted logarithmic flag changes. It is asked only near that anchor's
  reference point; anchors are not compared. Source: 11-counting.tex:683–697,911–923. -/
  recover : ℕ → Space (a + n + extra) → ℝ
  free_recovery : ∀ q, ∀ᶠ x in 𝓝 (coordinates.reference q),
    (fun j => x (Fin.castAdd freeCount j)) ∈ roomOrdinary →
    (fun j => x (Fin.natAdd ordinaryCount j)) ∈ roomFree → x ∈ selected →
    (∀ j, (A.polynomial j).eval (fun i => (A.atom i).eval (map x)) = 0) →
      recover q (fun j => map x (Fin.castAdd T.added j)) =
        x (Fin.natAdd ordinaryCount retainedFree)

end Hilbert16.RawPackets
