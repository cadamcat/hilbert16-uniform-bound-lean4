import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
/-! # Restricting the prepared record to the retained product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {U : Set (Space n)} {W : Set (Space k)}

/-- The product is a common cut of all actual slots and contains the
selected anchors. Source: `04-calculus.tex:223–241,623–652`;
`05-elimination.tex:35–48,691–705`. -/
structure PreparedCut (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) (U : Set (Space n)) (W : Set (Space k)) : Prop where
  inside : ∀ i, Inside (Y i).core U W
  points : ∀ a, B.point a ∈ productSet U W

namespace PreparedCut

variable (cut : PreparedCut Y B U W)

/-- All fields have the context domain, so a cut of the context that
contains the chosen anchors is a cut of every visible field. -/
theorem of_head (ready : PreparedRawReady LaterWords Y) (head : Inside (Y 0).core U W) (points : ∀ a, B.point a ∈ productSet U W) :
    PreparedCut Y B U W :=
  ⟨fun i => ⟨head.1, head.2.1, head.2.2.1, fun _ hx =>
    (ready.2.2.2 i).symm.subset (head.2.2.2 hx)⟩, points⟩

def regime : PacketRegimeWitness (recut (Y 0).core U W (cut.inside 0)) :=
  ⟨B.point, cut.points, B.ordinary_converges, B.flag, B.flag_saturated, B.flag_scale, B.flag_background⟩

theorem recorded (ready : PreparedRawReady LaterWords Y) :
    PreparedRecorded LaterWords (recut (Y 0).core U W (cut.inside 0))
      (fun i => recut (Y i).core U W (cut.inside i)) :=
  ready.1.recut_all (cut.inside 0) cut.inside ⟨_, (cut.points 0).2⟩ cut.regime

variable (ready : PreparedRawReady LaterWords Y)

def slots (i : Fin (d + 1)) : RealPacketField Tag F n b :=
  recutField U W (Y i) (cut.inside i) ((cut.recorded ready).complex i)

theorem product (i : Fin (d + 1)) :
    ProductRestriction (Y i) (cut.slots ready i) U W :=
  recutField_restriction U W (Y i) (cut.inside i) _

/-- The selected smaller room retains the same prepared list and all the
old positive fields. Source: `04-calculus.tex:223–241,623–652`. -/
theorem rawReady : PreparedRawReady LaterWords (cut.slots ready) := by
  refine ⟨cut.recorded ready, ready.2.1, ?_, fun _ => rfl⟩
  intro i
  have H := ready.2.2.1 i
  exact ⟨H.backgroundAtlas, H.background, H.logarithm, H.lift, subset_rfl,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩

theorem positive (i : Fin (d + 1)) (h : (Y i).Positive) :
    (cut.slots ready i).Positive :=
  h

/-- The input map is the identity on the cut, with the original
clock and original anchors. Source: `05-elimination.tex:35–48,691–705`. -/
def scalarMap : AnchoredPacketMap (Y 0) B (cut.slots ready 0) where
  map := id
  analytic := fun _ _ => analyticAt_id
  admissible := fun _ hx => (cut.product ready 0).domain_subset hx
  actual_pullback := fun x hx => (cut.product ready 0).value x hx
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun _ _ _ => rfl
  current_scale := fun x hx i => congrFun ((cut.product ready 0).scale x hx) i
  anchors := cut.regime
  subsequence := id
  strictMono := strictMono_id
  exact_hit := fun _ => rfl

#print axioms PreparedCut.of_head
#print axioms PreparedCut.rawReady
#print axioms PreparedCut.scalarMap

end PreparedCut

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
