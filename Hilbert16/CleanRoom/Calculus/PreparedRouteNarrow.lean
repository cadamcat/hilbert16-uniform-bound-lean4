import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
/-! # Restricting the prepared record to the retained product -/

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

end PreparedCut

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
