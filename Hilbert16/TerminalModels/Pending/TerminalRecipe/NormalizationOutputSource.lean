import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # Common sources of normalized residuals and their scalar

The family keeps the original residuals, the selected normalized fields and
that same scalar. Its source is evaluated from the original context data.
Source: 04-calculus.tex:245–354,407–429; 11-counting.tex:838–894.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The original residuals and normalized fields, followed by their scalar.
All fields retain their own selected packet data and path supplies. -/
def normalizationOutputFields {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (raw normalized : Fin s → RealPacketField Tag F n b)
    (scalar : RealPacketField Tag F n b) : Fin (s + s + 1) → RealPacketField Tag F n b :=
  Fin.lastCases scalar (fun j => Sum.elim raw normalized (finSumFinEquiv.symm j))

/-- The prepared maps of the original and normalized residuals, followed
by the scalar map, in the same order as the retained field family. -/
def normalizationOutputMaps {Tag : Type} {m n k r : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (raw normalized : Fin r → RealPacketField Tag F n b)
    (scalar : RealPacketField Tag F n b)
    (rawEval : ∀ j, PreparedPacketEvaluationMap C (raw j).core)
    (normalizedEval : ∀ j, PreparedPacketEvaluationMap C (normalized j).core)
    (scalarEval : PreparedPacketEvaluationMap C scalar.core) :
    ∀ j, PreparedPacketEvaluationMap C
      (normalizationOutputFields raw normalized scalar j).core := by
  intro i
  refine Fin.lastCases ?_ (fun e => ?_) i
  · simp only [normalizationOutputFields, Fin.lastCases_last]
    exact scalarEval
  · simp only [normalizationOutputFields, Fin.lastCases_castSucc]
    rcases finSumFinEquiv.symm e with j | j
    · exact rawEval j
    · exact normalizedEval j

/-- The output maps retain the original raw maps and the chosen normalized
and scalar maps, including after a sourced normalization is selected. -/
structure MapNormalizationPreparationTrace {Tag : Type} {m n k r : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (raw normalized : Fin r → RealPacketField Tag F n b)
    (scalar : RealPacketField Tag F n b)
    (rawEval : ∀ j, PreparedPacketEvaluationMap C (raw j).core)
    (outputEval : ∀ j, PreparedPacketEvaluationMap C
      (normalizationOutputFields raw normalized scalar j).core) : Type 1 where
  normalizedEval : ∀ j, PreparedPacketEvaluationMap C (normalized j).core
  scalarEval : PreparedPacketEvaluationMap C scalar.core
  output_eq : outputEval =
    normalizationOutputMaps raw normalized scalar rawEval normalizedEval scalarEval

/-- The three actual library extensions used by frame normalization.
The final preparation is the one in the output source certificate.
Source: 04-calculus.tex:245–354,407–429. -/
structure FrameNormalizationPreparationTrace {Tag : Type} {m n k r : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (D : PacketData C) {β : Type} (Src : β → SeededFrameAtom C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {raw : Fin r → PacketCore Tag F n b} (inputSource : ContextPacketSource C D raw)
    (finalPrepare : PacketRequest m n k b → PacketRequest m n k b) where
  initialPrepare : PacketRequest m n k b → PacketRequest m n k b
  initialRefines : ∀ R : PacketRequest m n k b, R.Refines (initialPrepare R)
  InitialIndex : Type
  initialAtoms : InitialIndex → FrameAtom C
  initialLibrary : FrameLibraryData D Src initialPrepare initialRefines initialAtoms
  initialIndex : Fin r → InitialIndex
  initialCore : ∀ j, (initialAtoms (initialIndex j)).core = raw j
  initialSource : inputSource = .library hstates Src initialPrepare initialRefines
    initialAtoms initialLibrary initialIndex initialCore
  monomialPrepare : PacketRequest m n k b → PacketRequest m n k b
  monomialRefines : ∀ R : PacketRequest m n k b, R.Refines (monomialPrepare R)
  MonomialIndex : Type
  monomialAtoms : MonomialIndex → FrameAtom C
  monomialLibrary : FrameLibraryData D Src monomialPrepare monomialRefines monomialAtoms
  productPrepare : PacketRequest m n k b → PacketRequest m n k b
  productRefines : ∀ R : PacketRequest m n k b, R.Refines (productPrepare R)
  ProductIndex : Type
  productAtoms : ProductIndex → FrameAtom C
  productLibrary : FrameLibraryData D Src productPrepare productRefines productAtoms
  extendMonomials : ∀ R, (initialPrepare R).Refines (monomialPrepare R)
  extendProducts : ∀ R, (monomialPrepare R).Refines (productPrepare R)
  extendSquares : ∀ R, (productPrepare R).Refines (finalPrepare R)

/-- A map source retains its original raw maps and its selected output
maps. A library source retains its preceding preparations and libraries. -/
def NormalizationPreparationTrace {Tag : Type} {m n k r : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C}
    (raw normalized : Fin r → RealPacketField Tag F n b)
    (scalar : RealPacketField Tag F n b)
    (inputSource : ContextPacketSource C D (fun j => (raw j).core))
    (source : ContextPacketSource C D
      (fun j => (normalizationOutputFields raw normalized scalar j).core)) : Type 1 :=
  match source with
  | .maps outputEval =>
      match inputSource with
      | .maps inputEval =>
          MapNormalizationPreparationTrace raw normalized scalar inputEval outputEval
      | .library _ _ _ _ _ _ _ _ => PEmpty
  | .library hstates Src prepare _ _ _ _ _ =>
      FrameNormalizationPreparationTrace D Src hstates inputSource prepare

/-- A normalization retains the source for its actual raw residuals,
normalized fields and scalar on the same original context. A library source
indexes cores; the normalization and its recipe retain the selected fields,
including their packet data, path supplies and polynomial witnesses.
Source: 04-calculus.tex:245–354,407–429; 11-counting.tex:872–894. -/
structure ScalarNormalizationSourceData {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (inputSource : ContextPacketSource source.context.core source.context.data
      (fun j => (source.raw j).core)) where
  normalization : Hilbert16.RawPackets.ScalarNormalizationData source
  recipe : ResidualScalarRecipe source.context source.raw normalization.normalized
    normalization.exponent normalization.scalar
  outputSource : ContextPacketSource source.context.core source.context.data
    (fun j => (normalizationOutputFields source.raw normalization.normalized
      normalization.scalar j).core)
  preparationTrace : NormalizationPreparationTrace source.raw normalization.normalized
    normalization.scalar inputSource outputSource

/-- Forget the source while retaining exactly the same normalization and recipe. -/
def ScalarNormalizationSourceData.erase {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    {source : TerminalRawPacketData T}
    {inputSource : ContextPacketSource source.context.core source.context.data
      (fun j => (source.raw j).core)} (N : ScalarNormalizationSourceData source inputSource) :
    Σ P : Hilbert16.RawPackets.ScalarNormalizationData source,
      ResidualScalarRecipe source.context source.raw P.normalized P.exponent P.scalar :=
  ⟨N.normalization, N.recipe⟩

end Hilbert16.TerminalModels.TerminalRecipe
