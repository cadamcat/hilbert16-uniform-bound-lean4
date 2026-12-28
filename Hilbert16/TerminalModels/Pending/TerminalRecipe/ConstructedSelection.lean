import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameAtomProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.MapAtomicProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarProvenance
/-!
# Retaining the selected terminal constructions

The raw residuals retain their finite recipes before normalization. Their
common scalar is assembled from that same raw family, with the recipe
transported through the complete scalar metadata identities.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–894,911–923.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets Hilbert16.RawPacketCovers

/-- A field together with the finite construction of that exact field. -/
structure ConstructedField {m n k : ℕ} (Tag : Type)
    (F : FlagSignature m k) (b : Space n) where
  field : RealPacketField Tag F n b
  recipe : FiniteFieldRecipe field

/-- The original raw residual fields retain their actual finite constructions.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
structure ConstructedRawData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  packet : TerminalRawPacketData T
  recipe : ∀ j, FiniteFieldRecipe (packet.raw j)

/-- The selected common system retains the construction of its same scalar.
Source: 04-calculus.tex:245–354; 11-counting.tex:872–894,911–923. -/
structure ConstructedCommonSystem {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  packet : CommonFlagPacketSystem T
  scalar_recipe : FiniteFieldRecipe packet.scalar

/-- Retain the given map compilation and the recipes of its same atomic operands.
Source: 04-calculus.tex:245–313; 11-counting.tex:838–879. -/
def ConstructedRawData.ofAtomicCompilation
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {D : TerminalAtomicPacketData A} (C : AtomicRawCompilation D)
    (atomic : ∀ i, FiniteFieldRecipe (D.atomic i)) : ConstructedRawData T where
  packet := C.toRawData
  recipe := fun j => .realPolynomial (C.recipe j) atomic

/-- Retain the given frame compilation, including its selected common library,
and the recipes of its same atomic operands.
Source: 04-calculus.tex:245–313; 11-counting.tex:838–879. -/
def ConstructedRawData.ofFrameAtomicCompilation
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {D : TerminalFrameAtomicPacketData A} (C : FrameAtomicRawCompilation D)
    (atomic : ∀ i, FiniteFieldRecipe (D.atomic i)) : ConstructedRawData T where
  packet := C.toRawData
  recipe := fun j => .realPolynomial (C.recipe j) atomic

end Hilbert16.TerminalModels.TerminalRecipe
