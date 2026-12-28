import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicResidualRawCompilation
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ConstructedScalarOccurrences
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedNormalizationRetention
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # The real and terminal retest on the guarded frame library

The fixed original square determines the raw operand cores. The joint
refined library builds the replayed residual tuple on the actual native
and mapped atoms, before the literal normalization and square.
Source: `04-calculus.tex:95–127,245–354,1107–1137`, `11-counting.tex:838–894,911–923`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open Hilbert16.PacketCalculus Hilbert16.FramePolynomial
open Hilbert16.RawPacketCovers Hilbert16.RawPackets.AtomicResidualPacketData
open Hilbert16.TerminalAtlas Hilbert16.TerminalModels.TerminalRecipe
open Refinement

variable {Tag T β ι : Type} {m n k r s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}

/-- The selected original square and the literal atom tuple of each of
its unshifted residuals. Every replay uses this one old choice. -/
structure FixedFrameSquare (C : RealFlagCoordinates F n b) (P : RealPacketField Tag F n b)
    {r s : ℕ} (p : Fin s → RawPacketCovers.RealPacketPolynomial r) where
  expression : Fin r → RootExpression C
  weights : Fin s → Option (Space m)
  occurrence : Occurrences Tag
    (RootExpression.assemble (fun j => .polynomial (p j).complex expression) weights)
  realizes : RealizesAt
    (RootExpression.assemble (fun j => .polynomial (p j).complex expression) weights) occurrence P.core
  reads : EqOn P.value
    (RootExpression.assemble (fun j => .polynomial (p j).complex expression) weights).eval P.core.realDomain
  atoms : Fin r → PacketCore Tag F n b
  atom_occurrences : ∀ i, Occurrences Tag (expression i)
  raw_joint : ∀ j, RootExpression.joint (p j).complex atoms
    (residualCoreOfShift (f := .polynomial (p j).complex expression)
      (occurrence.1 j) (weights j) (occurrence.2 j))
  raw_occurrences : ∀ j, residualOccurrencesOfShift (f := .polynomial (p j).complex expression)
    (weights j) (occurrence.2 j) = ⟨atoms,atom_occurrences⟩

/-- Fix the framed scalar's starting expression and its actual atomic
operands using the stored recipes, before any choice of extension.
Source: `04-calculus.tex:245–354`, `11-counting.tex:864–894`. -/
theorem exists_fixedFrameSquare_of_constructed_source
    {a n m extra r : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (raw : TerminalRawPacketData T)
    {input : ContextPacketSource raw.context.core raw.context.data (fun j => (raw.raw j).core)}
    (N : ScalarNormalizationSourceData raw input)
    (Y : Fin r → RealPacketField raw.Tag raw.signature raw.ordinaryCount raw.point)
    (p : Fin T.equationCount → RawPacketCovers.RealPacketPolynomial r)
    (recipe : ∀ j, RealPolynomialRecipe raw.context Y (p j).complex (raw.raw j))
    (f : Fin r → RootExpression raw.coordinates) (w : ∀ i, Occurrences raw.Tag (f i))
    (real : ∀ i, (f i).realizes (Y i)) (occurs : ∀ i, RealizesAt (f i) (w i) (Y i).core) :
    ∃ fixed : FixedFrameSquare raw.coordinates N.normalization.scalar p,
      fixed.expression = f ∧ HEq fixed.atom_occurrences w ∧ fixed.atoms = fun i => (Y i).core := by
  obtain ⟨γ,selected,_,realizes,reads,rawOperands⟩ :=
    exists_constructedSourceOccurrences raw N Y (fun j => (p j).complex) recipe f w real occurs
  refine ⟨⟨f,γ,selected,realizes,reads,fun i => (Y i).core,w,?_,fun j => (rawOperands j).2⟩,rfl,HEq.rfl,rfl⟩
  intro j
  rw [(rawOperands j).1]
  have joint := RootAdapter.joint_of_realization (recipe j).realization
  rwa [funext (recipe j).input_core] at joint

#print axioms exists_fixedFrameSquare_of_constructed_source
end Hilbert16.CleanRoom.Joint
