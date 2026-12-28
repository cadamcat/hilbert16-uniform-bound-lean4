import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Current scales and the map through the actual anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

private theorem current (X : RealPacketField Tag F n b) {x : Space (n + k)}
    (hx : x ∈ X.core.realDomain) (i : Fin m) : X.scale x i = X.core.realScaleFunction x i := by
  unfold RealPacketField.scale
  rw [dite_eq_left hx, X.core.realScale_identity x hx i]

theorem scale_on_cut {X Z : RealPacketField Tag F n b} {x : Space (n + k)}
    (h : PacketRestriction X.core Z.core) (hx : x ∈ Z.core.realDomain) :
    Z.scale x = X.scale x := by
  have band : Z.core.firstBand = X.core.firstBand :=
    Fin.ext (Z.core.firstBand_zero.trans X.core.firstBand_zero.symm)
  funext i
  rw [current Z hx, current X (h.real_subset hx),
    realScaleFunction_eq_of_shared_logarithms X.core Z.core h.logarithm band h.lift
      (h.real_subset hx) hx]

theorem StageChain.scales {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B)
    (x : Space (n + k)) (hx : x ∈ (Y 0).core.realDomain) (i : Fin m₀) :
    (Y 0).scale x (H.oldNode i) = P.scale (H.input x) i := by
  induction H with
  | start O _ =>
    cases O with
    | initial _ _ => rfl
    | expanded _ S keep _ ok =>
      have law := (Refinement.tested source S keep ok).2.2.1 x hx
      exact (current (Refinement.field source S keep ok) hx _).trans (law.2.2.2 i).1
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    have cut := Stage.store_restriction Y B f ok r can
    exact (congrFun (scale_on_cut (X := Y 0) (Z := Stage.store Y B f ok can 0) cut hx)
      (H.oldNode i)).trans (ih x (cut.real_subset hx))
  | @move _ _ _ _ _ _ Y _ H M ok _ ih =>
    have step := ((M.calculate Y).get ok).property.2 0
    exact (current (M.slots Y ok 0) hx (H.oldNode i)).trans
      ((congrFun (step.2.2.1 x hx).2 (H.oldNode i)).trans (ih _ ((step.2.1 x).mp hx)))
  | @implicit _ _ _ _ _ _ Y B H idx r reg ok _ _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    have e := (J.2.2.2.property.2.1 0).real x hx
    exact (current (J.scalar 0) hx (H.oldNode i)).trans
      ((congrFun e.2.2 (H.oldNode i)).trans (ih _ e.1))
  | @narrow _ _ _ _ Y _ H U W h _ ih =>
    have cut := recutField_restriction U W (Y 0) (h.choose 0) (h.choose_spec.complex 0)
    exact (congrFun (cut.scale x hx) (H.oldNode i)).trans (ih x (cut.domain_subset hx))
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih => exact ih x hx

/-- All of the independent-coordinate map and its initial inputs are
computed by the history. Only the exact-hit assertion remains.
Source: `05-elimination.tex:623–626,1098–1125`. -/
def StageHistory.anchoredMap (H : StageHistory source Y B) (through : H.Through) :
    AnchoredPacketMap P A (Y 0) where
  map := H.input
  analytic := H.analytic
  admissible x hx := (H.evaluation x hx).1
  actual_pullback x hx := (H.evaluation x hx).2
  oldNode := H.oldNode
  oldFree := H.oldFree.toEmbedding
  free_node := H.free_node
  free_input x _ := H.free_input x
  current_scale := H.chain.scales
  anchors := B
  subsequence := H.index
  strictMono := H.strict
  exact_hit := through

#print axioms StageChain.scales
#print axioms StageHistory.anchoredMap

end Hilbert16.CleanRoom
