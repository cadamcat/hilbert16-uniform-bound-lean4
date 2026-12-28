import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FrameMaps.Pending.LibraryCover
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameLiteralPolynomial
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FramePolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.PolynomialRecipeActual
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Family
/-! # Raw frame residuals retaining their polynomial constructions -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers
open scoped Topology

/-- The literal residuals retain the particular frame polynomial packets
selected from the common library, including their whole real fields.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
structure FrameAtomicRawCompilation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalFrameAtomicPacketData P) where
  polynomial : ∀ j : Fin T.equationCount,
    FramePolynomialPacket (frameLiteralTuple D.leaf) (P.polynomial j).complex
  residual : Fin T.equationCount → FrameLiteralLeaf D.coordinates D.context
  residual_field : ∀ j, (residual j).field =
    framePolynomialRealField D.leaf (P.polynomial j).complex
      (RealPacketPolynomial.isReal (P.polynomial j)) (polynomial j)
  source : ContextPacketSource D.context.core D.context.data
    (fun j => (residual j).field.core)

/-- The actual residual recipe reads the original atomic operands and
the packet data of the selected frame operation.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
def FrameAtomicRawCompilation.recipe {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    {D : TerminalFrameAtomicPacketData P} (C : FrameAtomicRawCompilation D)
    (j : Fin T.equationCount) :
    RealPolynomialRecipe D.context D.atomic (P.polynomial j).complex (C.residual j).field := by
  rw [C.residual_field j]
  exact framePolynomialRealRecipe D.leaf (P.polynomial j).complex
    (RealPacketPolynomial.isReal (P.polynomial j)) (C.polynomial j)

/-- Build the raw-data record from those same residuals and their retained
source, keeping the original chart, call inputs and recovery neighbourhoods.
Source: 11-counting.tex:838–879,911–923. -/
def FrameAtomicRawCompilation.toRawData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    {D : TerminalFrameAtomicPacketData P} (C : FrameAtomicRawCompilation D) :
    TerminalRawPacketData T := by
  have hvalue : ∀ j x, x ∈ (C.residual j).field.core.realDomain →
      (C.residual j).field.value x =
        (P.polynomial j).eval (fun i => (D.atomic i).value x) := by
    intro j x hx
    have h := (C.recipe j).actual_value x hx
    rw [RealPacketPolynomial.complex_eval] at h
    exact Complex.ofReal_injective h
  have hroom : ∀ j, (C.residual j).field.core.realDomain ⊆ D.context.core.realDomain :=
    fun j => (C.recipe j).realization.actual.restriction.real_subset
  have hpoly : ∀ j {x}, x ∈ D.context.core.realDomain → x ∈ D.selected →
      (P.polynomial j).eval (fun i => (D.atomic i).value x) =
        (T.equation j).eval (D.map x) := by
    intro j x hx hsel
    have hargs : (fun i => (D.atomic i).value x) =
        fun i => (P.atom i).eval (D.map x) := by
      funext i
      exact D.atomic_identity i x hx hsel
    rw [hargs, ← RealPacketPolynomial.terminal_eval P.atom (P.polynomial j) (D.map x),
      P.equation j]
  have hidentity : ∀ j x, x ∈ (C.residual j).field.core.realDomain → x ∈ D.selected →
      (C.residual j).field.value x = (T.equation j).eval (D.map x) := by
    intro j x hx hsel
    exact (hvalue j x hx).trans (hpoly j (hroom j hx) hsel)
  have hfree : ∀ q, ∀ᶠ x in 𝓝 (D.coordinates.reference q),
      x ∈ D.context.core.realDomain → x ∈ D.selected →
      (∀ j, x ∈ (C.residual j).field.core.realDomain ∧
        (C.residual j).field.value x = 0) →
      D.recover q (fun t => D.map x (Fin.castAdd T.added t)) =
        x (Fin.natAdd D.ordinaryCount D.retainedFree) := by
    intro q
    refine (D.free_recovery q).mono fun x hD hx hsel hj => ?_
    apply hD hx hsel
    intro j
    rw [← hvalue j x (hj j).1]
    exact (hj j).2
  exact {
    scaleCount := D.scaleCount
    freeCount := D.freeCount
    ordinaryCount := D.ordinaryCount
    signature := D.signature
    point := D.point
    coordinates := D.coordinates
    Tag := D.Tag
    context := D.context
    context_flag := D.context_flag
    raw := fun j => (C.residual j).field
    raw_flag := fun j => (C.residual j).flag
    raw_source := C.source
    backgroundAtlas := fun j => (C.residual j).backgroundAtlas
    background := fun j => (C.residual j).background
    logarithm := fun j => (C.residual j).logarithm
    lift := fun j => (C.residual j).lift
    free_domain := fun j => (C.residual j).free_domain
    map := D.map
    map_continuous := D.map_continuous
    input := D.input
    selected := D.selected
    selected_open := D.selected_open
    reference_selected := D.reference_selected
    raw_identity := hidentity
    target_room := D.target_room
    subsequence := D.subsequence
    strictMono := D.strictMono
    hit := D.hit
    retainedFree := D.retainedFree
    recover := D.recover
    free_recovery := hfree
  }

end Hilbert16.TerminalModels.TerminalRecipe
