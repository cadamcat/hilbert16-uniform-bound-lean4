import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FrameMaps.Pending.FramePolynomialFamily
import Hilbert16.FrameMaps.Pending.LibraryCover
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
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

/-- A real polynomial packet of literal leaves on the frame is a real field on the context chart
with the same core, the same flag, a room inside the context's and the polynomial value (the
argument of `polynomial_literal_packet`, for a frame polynomial packet).
Source: 04-calculus.tex:245–354; 11-counting.tex:854–871. -/
theorem frame_polynomial_literal_field {s : ℕ}
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (leaf : Fin s → FrameLiteralLeaf coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p)
    (poly : FramePolynomialPacket (frameLiteralTuple leaf) p) :
    ∃ Q : FrameLiteralLeaf coordinates context, Q.field.core = poly.core ∧
      Q.field.core.realDomain ⊆ context.core.realDomain ∧
      ∀ x ∈ Q.field.core.realDomain,
        Q.field.value x =
          polynomialRealEval p (fun i => (leaf i).field.value x) := by
  classical
  let tuple : PacketTuple context.core s := frameLiteralTuple leaf
  let f : Space (n + k) → ℝ :=
    fun x => polynomialRealEval p (fun i => (leaf i).field.value x)
  have hargs : ∀ x (hx : x ∈ poly.core.realDomain),
      (fun i => ((tuple.core i).realCentral x (poly.actual.input_room i hx)).value) =
        fun i => ((leaf i).field.value x : ℂ) := by
    intro x hx
    funext i
    exact (leaf i).field.actual x (poly.actual.input_room i hx)
  have hfun_eq : ∀ x ∈ poly.core.realDomain, poly.core.realFunction x = (f x : ℂ) := by
    intro x hx
    rw [← poly.core.realFunction_identity x hx, poly.actual.real_identity x hx,
      hargs x hx, polynomialRealEval_spec p hp]
  have him : ∀ x ∈ poly.core.realDomain, (poly.core.realFunction x).im = 0 := by
    intro x hx
    rw [hfun_eq x hx]
    simp
  let Qfield : RealPacketField Tag F n b :=
    RealPacketField.ofCore poly.core poly.data him
  have hflag : FieldFlagIdentity Qfield coordinates := by
    refine ⟨poly.actual.restriction.real_subset.trans context_flag.domain, ?_, ?_, ?_⟩
    · intro x hx
      funext i
      have hxC : x ∈ context.core.realDomain := poly.actual.restriction.real_subset hx
      have hlog := restriction_realLogarithm_eq poly.actual.restriction hx i
      have hctx := congrFun (context_flag.scales x hxC) i
      have hctxscale : context.scale x i =
          Real.exp ((context.core.realLogarithm x hxC i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hxC]
      rw [hctxscale] at hctx
      have hQ : Qfield.scale x i =
          Real.exp ((Qfield.core.realLogarithm x hx i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hx]
      rw [hQ]
      simp only [Qfield, RealPacketField.ofCore]
      rw [hlog]
      exact hctx
    · intro x hx i
      have hxC : x ∈ context.core.realDomain := poly.actual.restriction.real_subset hx
      have hbg := restriction_realBackground_eq poly.actual.restriction hx i
      simp only [Qfield, RealPacketField.ofCore]
      rw [hbg]
      exact context_flag.backgrounds x hxC i
    · obtain ⟨R⟩ := packet_request_exists m n k b
      exact PacketRestriction.reference_covered context_flag poly.actual.restriction R
  refine ⟨{
    field := Qfield
    flag := hflag
    backgroundAtlas := poly.actual.restriction.backgroundAtlas
    background := poly.actual.restriction.background
    logarithm := poly.actual.restriction.logarithm
    lift := poly.actual.restriction.lift
    free_domain := poly.free_domain
  }, rfl, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ poly.core.realDomain := by
      simpa [Qfield, RealPacketField.ofCore] using hx
    exact poly.actual.restriction.real_subset hx'
  intro x hx
  have hx' : x ∈ poly.core.realDomain := by
    simpa [Qfield, RealPacketField.ofCore] using hx
  have hv := RealPacketField.ofCore_value (C := poly.core) (D := poly.data)
    (real := him) hfun_eq hx'
  simpa [Qfield, f] using hv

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
