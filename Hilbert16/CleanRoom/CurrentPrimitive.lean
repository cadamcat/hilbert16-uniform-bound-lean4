import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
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
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRelative
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial expressions of the two actual chart histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d : ℕ} {G : FlagSignature M K} {c : Space l}

/-- The expression carries its original table at each primitive
occurrence and its original tuple at each polynomial node.
Source: `04-calculus.tex:1107–1125`. -/
def InitialExpression (Q : PacketCore Tag G l c) :=
  (D : RealFlagCoordinates G l c) ×
    {e : Joint.Presented Tag D // RootFrame D Q ∧ Joint.RealizesAt e.1 e.2 Q}

def Origin.expression {Q : RealPacketField Tag G l c} {B : PacketRegimeWitness Q.core}
    (O : Origin source Q B) : InitialExpression Q.core := by
  cases O with
  | initial _ _ => exact ⟨source.chart,source.expression,source.frame,source.accepts.1⟩
  | expanded pos S free _ ok =>
    let h := Refinement.rebuilt source S free ok
    let built := h.choose_spec.choose_spec
    let result := built.2.2.2.2.2.2
    exact ⟨h.choose,result.choose,built.2.2.1,result.choose_spec.1⟩

def StageChain.initialExpression {g : Fin k ↪o Fin K} :
    {Tag : Type} → {l d : ℕ} → {c : Space l} →
    {Y : Fin (d+1) → RealPacketField Tag G l c} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source g Y B → Option (InitialExpression (Y 0).core)
  | _,_,_,_,_,_,.start origin _ => some origin.expression
  | _,_,_,_,_,_,.absorb .. => none
  | _,_,_,_,_,_,.move .. => none
  | _,_,_,_,_,_,.implicit .. => none
  | _,_,_,_,_,_,.narrow .. => none
  | _,_,_,_,_,_,.adjust .. => none
  | _,_,_,_,_,_,.subsequence .. => none

def Endpoint.initialExpression (E : Endpoint source) : Option (InitialExpression E.field.core) :=
  E.history.chain.initialExpression

namespace Retention

variable {E J : Endpoint source} (p : Retention E J)

/-- The original root test of a primitive expansion preserves its
full rebuilding receipt. -/
def rootPair (erase : Fin (E.m+1) → J.Tag → E.Tag) : Prop :=
  ∃ (old : E.initialExpression.isSome) (new : J.initialExpression.isSome),
    let U := E.initialExpression.get old
    let V := J.initialExpression.get new
    Joint.rebuild V.1 p.node p.free p.ordinary p.project p.project
      (fun l t => cast U.2.property.1.1 (erase l t))
      U.2.val.1 E.field.core U.2.val.2 J.field.core V.2.val

/-- The current independent charts are compared on their actual
selected reference clocks, including their common real room. -/
def relativePair : Prop :=
  ∃ (old : E.initialExpression.isSome) (new : J.initialExpression.isSome),
    let U := E.initialExpression.get old
    let V := J.initialExpression.get new
    ∃ (s t u v : ℕ → ℕ), StrictMono s ∧ StrictMono t ∧ StrictMono u ∧ StrictMono v ∧
      (∀ a, E.anchors.point (u a) = U.1.reference (s a)) ∧
      (∀ a, J.anchors.point (v a) = V.1.reference (t a)) ∧
      Joint.relativeRebuild V.1 p.node p.free p.ordinary p.project s t
        U.2.val.1 E.field.core U.2.val.2 J.field.core V.2.val

/-- An original root test or a common-room comparison of two
already tested primitive histories retains their actual occurrence trees.
Source: `04-calculus.tex:95–109,1107–1137`, `05-elimination.tex:35–48`. -/
def pair (erase : Fin (E.m+1) → J.Tag → E.Tag) : Prop :=
  p.rootPair erase ∨ p.relativePair

#print axioms rootPair
#print axioms relativePair
#print axioms pair

end Retention

end Hilbert16.CleanRoom
