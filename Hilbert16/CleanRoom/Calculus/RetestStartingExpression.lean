import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The original expression at a retained starting chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : RealPacketField Tag F n b} {anchorsX : PacketRegimeWitness X.core}

/-- The original preparation carries its selected expression. At an
expanded origin the same expression is rebuilt with the actual
primitive occurrences and their paid preimages in both charts.
Source: `04-calculus.tex:95–122,1107–1144`. -/
def Origin.retainedExpression (O : Origin source X anchorsX) : Prop :=
  match O with
  | .initial _ _ => Joint.RealizesAt source.expression.1 source.expression.2 P.core
  | .expanded _ S free _ ok =>
    Refinement.Rebuilt source S free ((Refinement.retest source S free).get ok).2.1
      (Refinement.anchors source S free ok)

theorem Origin.has_retainedExpression (O : Origin source X anchorsX) :
    O.retainedExpression := by
  cases O with
  | initial _ _ => exact source.accepts.1
  | expanded _ S free _ ok => exact Refinement.rebuilt source S free ok

/-- Observe the exact primitive rebuild at the start of this history.
Every instruction keeps that starting construction.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58`. -/
def StageChain.retainedStartingExpression {free : Fin k₀ ↪o Fin k} :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Prop
  | _, _, _, _, _, _, .start O _ => O.retainedExpression
  | _, _, _, _, _, _, .absorb H _ _ _ _ _ _ => H.retainedStartingExpression
  | _, _, _, _, _, _, .move H _ _ _ => H.retainedStartingExpression
  | _, _, _, _, _, _, .implicit H _ _ _ _ _ _ _ => H.retainedStartingExpression
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.retainedStartingExpression
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.retainedStartingExpression
  | _, _, _, _, _, _, .subsequence H _ _ => H.retainedStartingExpression

theorem StageChain.has_retainedStartingExpression {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    (H : StageChain source free Y B) : H.retainedStartingExpression := by
  induction H with
  | start O _ => exact O.has_retainedExpression
  | absorb _ _ _ _ _ _ _ ih => exact ih
  | move _ _ _ _ ih => exact ih
  | implicit _ _ _ _ _ _ _ _ ih => exact ih
  | adjust _ _ _ _ _ ih => exact ih
  | narrow _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

#print axioms Origin.has_retainedExpression
#print axioms StageChain.has_retainedStartingExpression

end Hilbert16.CleanRoom
