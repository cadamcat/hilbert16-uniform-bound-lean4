import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.LiteralPolynomialRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.PolynomialRecipeActual
/-! # Raw terminal residual data with retained polynomial recipes -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers
open scoped Topology

/-- Each literal residual and its polynomial construction use the same output
field and the original atomic operands.
Source: `04-calculus.tex:245–313`; `11-counting.tex:838–879`. -/
structure AtomicRawCompilation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalAtomicPacketData P) where
  residual : Fin T.equationCount → LiteralPacketOn D.coordinates D.context
  recipe : ∀ j, RealPolynomialRecipe D.context D.atomic
    (P.polynomial j).complex (residual j).field

/-- Construct the literal residuals and retain their recipes before selecting
the raw packet family. Source: `11-counting.tex:838–879`. -/
def constructAtomicRawCompilation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalAtomicPacketData P) : AtomicRawCompilation D :=
  let built := fun j => literalPolynomialRecipe D.coordinates D.context
    D.context_flag (atomicLeaf D) (P.polynomial j).complex
    (RealPacketPolynomial.isReal (P.polynomial j))
  { residual := fun j => (built j).1
    recipe := fun j => (built j).2 }

/-- Assemble the original raw-data record from those same residuals. The
original independent map, call inputs and recovery neighbourhoods are retained.
Source: `11-counting.tex:838–879,911–923`. -/
def AtomicRawCompilation.toRawData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    {D : TerminalAtomicPacketData P} (C : AtomicRawCompilation D) :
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
    raw_source := .maps (fun j => (C.residual j).evalMap)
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
    free_recovery := hfree }

end Hilbert16.TerminalModels.TerminalRecipe
