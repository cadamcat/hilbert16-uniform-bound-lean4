import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FloorSamples
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial power domain before any ordinary change

At an initial chart the primitive comparison and matched inputs
determine the required retest, up to one choice of a further tail.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:593–605,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {R : FloorPlan I} {s u t : ℕ → ℕ}
  {Z : Fin (I.d + 1) → RealPacketField U R.extension.signature
    R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {D : PacketRegimeWitness (Z 0).core} {H : StageHistory source Z D}
  {p : Retention I H.endpoint}

set_option maxHeartbeats 1300000 in
theorem primitive_room (prim : p.Primitive s)
    (node : p.node = R.extension.oldNode) (free : p.free = R.free)
    (ord : p.ordinary = R.extension.retainedOrdinary)
    (primitive : R.primitiveRows (Z 0).core (Nat.sub_le _ _))
    (hu : StrictMono u) (ht : StrictMono t)
    (clock : ∀ a, H.endpoint.index (t a) = I.index (R.extension.subsequence (u a)))
    (small : ∀ a j, j ∉ range p.ordinary →
      D.point (t a) (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (u a) j)
    (large : ∀ a j, j ∉ range p.free →
      D.point (t a) (Fin.natAdd R.extension.ordinaryCount j) =
        R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j))
    (room : R.addedRoom (Z 0).core.freeDomain u) :
    R.initialRoom := by
  have rows := R.addedRows_of_added (primitiveRows.added primitive)
  obtain ⟨N, valid⟩ := eventually_atTop.mp (R.recover_clock p prim.2.2.2.1 ht clock)
  let r (a : ℕ) := a + N
  have hr : StrictMono r := fun _ _ h => Nat.add_lt_add_right h _
  let Y := reindex D (t ∘ r) (ht.comp hr)
  have old (a : ℕ) := valid (r a) (Nat.le_add_left N a)
  have points (a : ℕ) : Y.point a = Refinement.point R.extension ((u ∘ r) a) :=
    point_eq free ord _ _ (old a).2.1 (small _) (large _)
  have scales := added_scales (hu.comp hr) Y rows points (Eventually.of_forall fun a =>
    scale_eq node _ _ (old a).2.1 (old a).2.2)
  obtain ⟨M, full⟩ := eventually_atTop.mp scales
  let v (a : ℕ) := a + M
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  let take := r ∘ v
  have mono : StrictMono take := hr.comp hv
  have equality : s ∘ (t ∘ take) = R.extension.subsequence ∘ (u ∘ take) :=
    funext fun a => (old (v a)).1
  have start := prim.select_literalStart (ht.comp mono)
  rw [equality] at start
  let J := H.subsequence (t ∘ take) (ht.comp mono)
  have first : J.endpoint.first = H.endpoint := by
    change (H.endpoint.selectAnchors (t ∘ take) (ht.comp mono)).first = H.endpoint
    rw [Endpoint.first_selectAnchors,Endpoint.first,prim.2.1]
  have size : R.extension.ordinaryCount-I.first.n = R.extension.ordinaryCount-I.n := by
    rw [Endpoint.first,prim.1]
  have receipt : R.PrimitiveRowsAtStart J.endpoint :=
    ⟨U,R.extension.ordinaryCount,I.d,R.extension.flag.ordinaryLimit,Z,D,H,first,size,primitive⟩
  exact on_retested_chart J (p.selectRefined (ht.comp mono)) (hu.comp mono) node free ord
    (Eventually.of_forall fun a => points (v a))
    (Eventually.of_forall fun a => full (v a) (Nat.le_add_left M a))
    receipt start (room.along mono)

#print axioms primitive_room

end Hilbert16.CleanRoom.FloorPlan
