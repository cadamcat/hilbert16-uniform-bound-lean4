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
import Hilbert16.CleanRoom.Calculus.ChronologyDatumSwap
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
import Hilbert16.CleanRoom.Calculus.RetentionDatumSwap
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRelative
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The finite retest with replaced installed root data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (datum : PacketData P.core) (paths : PacketPathSupply P.core datum)

private theorem StageChain.initialExpression_replaceRootDatum
    {Tag' : Type} {m' n' k' d : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {Y : Fin (d + 1) → RealPacketField Tag' F' n' b'} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin k'} (H : StageChain origin free Y B) :
    (H.replaceRootDatum origin datum paths).initialExpression = H.initialExpression := by
  cases H
  case start O same => cases O <;> rfl
  all_goals rfl

private theorem Endpoint.initialExpression_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).initialExpression = E.initialExpression :=
  E.history.chain.initialExpression_replaceRootDatum datum paths

/-- The two original occurrences and their depth-indexed erasure are read from the
reached histories. Source: `04-calculus.tex:95–109,1107–1144`. -/
theorem Retention.pair_replaceRootDatum {E J : Endpoint origin} (r : Retention E J)
    (erase : Fin (E.m + 1) → J.Tag → E.Tag) : (r.replaceRootDatum datum paths).pair erase ↔ r.pair erase := by
  let compare (u : Option (InitialExpression E.field.core))
      (v : Option (InitialExpression J.field.core)) : Prop :=
    (∃ (old : u.isSome) (new : v.isSome),
      let U := u.get old
      let V := v.get new
      Joint.rebuild V.1 r.node r.free r.ordinary r.project r.project
        (fun l t => cast U.2.property.1.1 (erase l t))
        U.2.val.1 E.field.core U.2.val.2 J.field.core V.2.val) ∨
    (∃ (old : u.isSome) (new : v.isSome),
      let U := u.get old
      let V := v.get new
      ∃ (s t a b : ℕ → ℕ), StrictMono s ∧ StrictMono t ∧ StrictMono a ∧ StrictMono b ∧
        (∀ q, E.anchors.point (a q) = U.1.reference (s q)) ∧
        (∀ q, J.anchors.point (b q) = V.1.reference (t q)) ∧
        Joint.relativeRebuild V.1 r.node r.free r.ordinary r.project s t
          U.2.val.1 E.field.core U.2.val.2 J.field.core V.2.val)
  change compare (E.replaceRootDatum datum paths).initialExpression
    (J.replaceRootDatum datum paths).initialExpression ↔
      compare E.initialExpression J.initialExpression
  rw [Endpoint.initialExpression_replaceRootDatum, Endpoint.initialExpression_replaceRootDatum]

namespace Retention

variable {E J : Endpoint origin}

theorem primitive_replaceRootDatum (r : Retention E J) (sub : ℕ → ℕ) :
    (r.replaceRootDatum datum paths).Primitive sub ↔ r.Primitive sub := by
  unfold Primitive
  erw [Endpoint.path_replaceRootDatum, Endpoint.path_replaceRootDatum, List.map_eq_nil_iff,
    List.map_eq_nil_iff, r.sameStage_replaceRootDatum]
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  apply exists_congr
  intro erase
  exact and_congr Iff.rfl (r.pair_replaceRootDatum datum paths erase)

private def setFirst {I I' J : Endpoint origin} (same : I = I') (r : Retention I J) : Retention I' J :=
  same ▸ r

private theorem setFirst_node {I I' J : Endpoint origin} (same : I = I') (r : Retention I J) :
    HEq (setFirst same r).node r.node := by
  subst I'
  rfl

private theorem setFirst_free {I I' J : Endpoint origin} (same : I = I') (r : Retention I J) :
    HEq (setFirst same r).free r.free := by
  subst I'
  rfl

/-- The selected primitive retention is observed from the actual first
position of the reindexed chronology. Source: `04-calculus.tex:1107–1125`. -/
def replaceRootDatumFirst (r : Retention E.first J) :
    Retention (E.replaceRootDatum datum paths).first (J.replaceRootDatum datum paths) :=
  setFirst (E.first_replaceRootDatum datum paths).symm (r.replaceRootDatum datum paths)

private def MatchedAt {I E J : Endpoint origin} (g : Retention I J) (s : ℕ → ℕ) : Prop :=
  g.Primitive s ∧ ∃ (u v : ℕ → ℕ), StrictMono u ∧ StrictMono v ∧
    ∀ a, J.index (u a) = E.index (v a) ∧
      ∀ i : Fin k, J.field.freeInput (J.anchors.point (u a)) (J.oldFree i) =
        E.field.freeInput (E.anchors.point (v a)) (E.oldFree i)

private theorem matchedAt_setFirst {I I' E J : Endpoint origin} (same : I = I')
    (g : Retention I J) (sub : ℕ → ℕ) :
    MatchedAt (E := E) (setFirst same g) sub ↔ MatchedAt (E := E) g sub := by
  subst I'
  rfl

private theorem matchedAt_replaceRootDatum {I E J : Endpoint origin} (g : Retention I J) (sub : ℕ → ℕ) :
    MatchedAt (E := E.replaceRootDatum datum paths) (g.replaceRootDatum datum paths) sub ↔ MatchedAt (E := E) g sub := by
  unfold MatchedAt
  rw [g.primitive_replaceRootDatum, Endpoint.index_replaceRootDatum, Endpoint.index_replaceRootDatum]
  rfl

theorem matched_replaceRootDatum (r : Retention E.first J) (sub : ℕ → ℕ) :
    Retention.Matched (E := E.replaceRootDatum datum paths) (r.replaceRootDatumFirst datum paths) sub ↔
      Retention.Matched (E := E) r sub := by
  change MatchedAt (E := E.replaceRootDatum datum paths) (r.replaceRootDatumFirst datum paths) sub ↔
    MatchedAt (E := E) r sub
  exact (matchedAt_setFirst _ _ _).trans (matchedAt_replaceRootDatum datum paths r sub)

end Retention

/-- An entire retest, including its noninitial matched prefix receipts,
remains valid when the data installed on its root are replaced.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`. -/
theorem retestFiniteRecipe_replaceRootDatum {E J : Endpoint origin} (primitive : Retention E.first J)
    {sub : ℕ → ℕ} (original : RetestFiniteRecipe E J primitive sub) :
    RetestFiniteRecipe (E.replaceRootDatum datum paths) (J.replaceRootDatum datum paths)
      (primitive.replaceRootDatumFirst datum paths) sub := by
  intro matchNew
  refine ⟨matchNew.1.receipt, ?_⟩
  obtain ⟨T, m', k', n', d, F', b', Y, B, H, first, r, anchors, insertion, chronology⟩ :=
    (original ((primitive.matched_replaceRootDatum datum paths sub).1 matchNew)).2
  let D := H.endpoint
  refine (D.replaceRootDatum datum paths).reached _ ⟨?_, r.replaceRootDatum datum paths, anchors, ?_,
    r.chronological_replaceRootDatum datum paths chronology⟩
  · exact (D.first_replaceRootDatum datum paths).trans (congrArg (Endpoint.replaceRootDatum datum paths) first)
  · refine ⟨?_, ?_, matchNew.1.2.2.1, ?_⟩
    · exact (Retention.setFirst_node (E.first_replaceRootDatum datum paths).symm
        (primitive.replaceRootDatum datum paths)).trans insertion.1
    · exact (Retention.setFirst_free (E.first_replaceRootDatum datum paths).symm
        (primitive.replaceRootDatum datum paths)).trans insertion.2.1
    · rw [Endpoint.first_replaceRootDatum]
      exact insertion.2.2.2

#print axioms retestFiniteRecipe_replaceRootDatum

end Hilbert16.CleanRoom
