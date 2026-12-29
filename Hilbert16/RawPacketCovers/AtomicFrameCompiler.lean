import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.FrameMaps.Pending.MapRecipe
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.FrameMaps.Pending.MapEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FramePolynomial.Pending.FramePolyRoom
import Hilbert16.FramePolynomial.Pending.FramePolyEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyRecipe
import Hilbert16.FrameMaps.Pending.ExtensionKeepsHeld
/-!
# Polynomial residuals on one atomic packet frame: the chart route

On the chart route the context and the large-clock primitive atoms are chart-frame packets: they have
their own evaluations only on chart tests, so they are base packets of a frame library over the
context, not targets of full maps from it. The other atoms have full maps from the context with the
factor-transport sidecar and join the library by them. Finite polynomials of library packets are
again library packets, so the residuals are raw
terminal packets with the library source.
Source: 11-counting.tex:704–778,838–879; 04-calculus.tex:95–158,245–354,623–652.
-/

noncomputable section

namespace Hilbert16.RawPacketCovers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

section Literal

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One packet on the context chart without a map from the context: the same flag, and the
context's background atlas, logarithms, lift and free domain. -/
structure FrameLiteralLeaf (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b) where
  field : RealPacketField Tag F n b
  flag : FieldFlagIdentity field coordinates
  backgroundAtlas : field.core.backgroundAtlas = context.core.backgroundAtlas
  background : field.core.background = context.core.background
  logarithm : field.core.logarithm = context.core.logarithm
  lift : field.core.realLift = context.core.realLift
  free_domain : field.core.freeDomain = context.core.freeDomain

/-- The leaf as a packet on the context's frame. -/
def FrameLiteralLeaf.atom {coordinates : RealFlagCoordinates F n b}
    {context : RealPacketField Tag F n b} (Q : FrameLiteralLeaf coordinates context) :
    FrameAtom context.core where
  core := Q.field.core
  backgroundAtlas_frame := Q.backgroundAtlas
  background_frame := Q.background
  logarithm_frame := Q.logarithm
  realLift_frame := Q.lift
  freeDomain_frame := Q.free_domain

/-- Leaves with literal common data form a packet tuple on the context core. -/
def frameLiteralTuple {s : ℕ} {coordinates : RealFlagCoordinates F n b}
    {context : RealPacketField Tag F n b}
    (leaf : Fin s → FrameLiteralLeaf coordinates context) :
    PacketTuple context.core s where
  core := fun i => (leaf i).field.core
  data := fun i => (leaf i).field.data
  path_supply := fun i => (leaf i).field.path_supply
  backgroundAtlas := fun i => (leaf i).backgroundAtlas
  background := fun i => (leaf i).background
  logarithm := fun i => (leaf i).logarithm
  lift := fun i => (leaf i).lift
  free_domain := fun i => (leaf i).free_domain

end Literal

/-- **Atomic packets on the chart route.** As `TerminalAtomicPacketData`, but the atoms are not
given full maps from the context: the context's availability states lie at planned requests, a frame
library over the context's packet data is given (its base packets: the chart-frame packets, with the
chart seed condition, and the context), and each atom is a packet of that library or has a full map
from the context with the factor-transport sidecar.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–313,623–652. -/
structure TerminalFrameAtomicPacketData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (P : TerminalAtomicPresentation T) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  coordinates : RealFlagCoordinates signature ordinaryCount point
  Tag : Type
  context : RealPacketField Tag signature ordinaryCount point
  context_flag : FieldFlagIdentity context coordinates
  atomic : Fin P.count → RealPacketField Tag signature ordinaryCount point
  atomic_flag : ∀ i, FieldFlagIdentity (atomic i) coordinates
  /-- Atomic cutoff values do not depend on the chosen representative.
  Source: 04-calculus.tex:95–158,245–313; 11-counting.tex:838–871. -/
  atomic_cutoff_values : ∀ i c r s,
    ((atomic i).core.cutoff c).value r = ((atomic i).core.cutoff c).value s
  input_room : ∀ i, context.core.realDomain ⊆ (atomic i).core.realDomain
  backgroundAtlas : ∀ i, (atomic i).core.backgroundAtlas = context.core.backgroundAtlas
  background : ∀ i, (atomic i).core.background = context.core.background
  logarithm : ∀ i, (atomic i).core.logarithm = context.core.logarithm
  lift : ∀ i, (atomic i).core.realLift = context.core.realLift
  free_domain : ∀ i, (atomic i).core.freeDomain = context.core.freeDomain
  hstates : ∀ h, ∃ R₀ : PacketRequest scaleCount ordinaryCount freeCount point,
    (context.data.availability.state h).request = (context.data.plan R₀).working
  baseIndex : Type
  base : baseIndex → SeededFrameAtom context.core
  prepare : PacketRequest scaleCount ordinaryCount freeCount point →
    PacketRequest scaleCount ordinaryCount freeCount point
  refines : ∀ R : PacketRequest scaleCount ordinaryCount freeCount point, R.Refines (prepare R)
  libraryIndex : Type
  libraryPacket : libraryIndex → FrameAtom context.core
  library : FrameLibraryData context.data base prepare refines libraryPacket
  /-- Each atom is a packet of the library, or has a full map from the context with the
  factor-transport sidecar. Source: 03-separation.tex:174–204; 04-calculus.tex:95–158,245–313. -/
  atomic_source : ∀ i, {c : libraryIndex // (libraryPacket c).core = (atomic i).core} ⊕
    ScaledEvaluationMap context.core (atomic i).core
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
  atomic_identity : ∀ i x, x ∈ context.core.realDomain → x ∈ selected →
    (atomic i).value x = (P.atom i).eval (map x)
  ordinary_arguments : ∀ i, match P.atom i with
    | .ordinaryAnalytic arity op slot =>
        ∃ args : Space ordinaryCount → Space arity,
          AnalyticOnNhd ℝ args coordinates.ordinaryDomain ∧
          (∀ x ∈ coordinates.domain, args (fun j => x (Fin.castAdd freeCount j)) =
            fun j => map x (slot j)) ∧
          ∀ t ∈ coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius
    | _ => True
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
    (∀ j, (P.polynomial j).eval (fun i => (atomic i).value x) = 0) →
      recover q (fun j => map x (Fin.castAdd T.added j)) =
        x (Fin.natAdd ordinaryCount retainedFree)

/-- Each atomic packet as a leaf on the context chart. -/
def TerminalFrameAtomicPacketData.leaf {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalFrameAtomicPacketData P) (i : Fin P.count) :
    FrameLiteralLeaf D.coordinates D.context where
  field := D.atomic i
  flag := D.atomic_flag i
  backgroundAtlas := D.backgroundAtlas i
  background := D.background i
  logarithm := D.logarithm i
  lift := D.lift i
  free_domain := D.free_domain i

end Hilbert16.RawPacketCovers
