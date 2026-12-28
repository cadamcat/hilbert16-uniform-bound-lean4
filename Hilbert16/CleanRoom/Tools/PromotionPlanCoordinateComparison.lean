import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionLowerCoordinates
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloorChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact numerical inputs of the physical and lower plans

On the selected lower section, every retained ordinary input and
all free scales are the original physical reference values. The
full physical numerical flag supplies those values on precisely the
composed selection, with only the final transverse ordinary input
removed. Source: `05-elimination.tex:120–135,233–245,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

private theorem heq_vector_read {a b : ℕ} {x : Space a} {y : Space b} (dim : a = b) (same : HEq x y)
    (i : Fin a) (j : Fin b) (value : i.val = j.val) : x i = y j := by
  subst b
  rw [eq_of_heq same,Fin.ext value]

private theorem free_node_cast {m k m' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
    (hm : m = m') (hk : k = k') (same : HEq F F') (j : Fin k) :
    Fin.cast hm (F.freeNode j) = F'.freeNode (Fin.cast hk j) := by
  subst m'
  subst k'
  rw [eq_of_heq same,Fin.cast_eq_self,Fin.cast_eq_self]

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G I K : Endpoint source} (R : FloorPlan G) (Q : FloorPlan I)
  {Y : Fin (G.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The selected numerical lower plan has the same passive ordinary
coordinates and even the entire retained lower ordinary block,
as well as the exact physical reference free scale values. -/
theorem coordinates_of_selected_section (t u w : ℕ → ℕ) (hu : StrictMono u) (hw : StrictMono w)
    (sec : SectionOf (H.endpoint.selectAnchors u hu) K)
    (hm : Q.extension.scaleCount = K.m) (hk : Q.extension.freeCount = K.k) (hn : Q.extension.ordinaryCount = K.n)
    (signature : HEq Q.extension.signature K.F)
    (lowerOrdinary : ∀ a, HEq (Q.extension.flag.ordinary a) (packetOrdinaryInput (K.anchors.point (w a))))
    (lowerScale : ∀ a, HEq (Q.extension.flag.sequence.scale a) (K.anchors.flag.scale (w a)))
    (points : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (t a))
    (scales : ∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (t a)) :
    (∀ᶠ a in atTop, ∀ (i : Fin Q.extension.ordinaryCount) (j : Fin R.extension.ordinaryCount), i.val = j.val →
      Q.extension.flag.ordinary a i = R.extension.flag.ordinary (t (u (w a))) j) ∧
    ∀ᶠ a in atTop, ∀ (i : Fin Q.extension.freeCount) (j : Fin R.extension.freeCount), i.val = j.val →
      Q.extension.flag.sequence.scale a (Q.extension.signature.freeNode i) =
        R.extension.flag.sequence.scale (t (u (w a))) (R.extension.signature.freeNode j) := by
  constructor
  · filter_upwards [(hu.comp hw).tendsto_atTop.eventually points] with a hp i j eq
    let iK := Fin.cast hn i
    have read := heq_vector_read hn (lowerOrdinary a) i iK rfl
    have place : Fin.cast sec.1.symm iK.castSucc = j := Fin.ext eq
    calc
      _ = K.anchors.point (w a) (Fin.castAdd K.k iK) := read
      _ = (H.endpoint.selectAnchors u hu).anchors.point (w a)
          (Fin.castAdd (H.endpoint.selectAnchors u hu).k (Fin.cast sec.1.symm iK.castSucc)) := sec.anchor_ordinary (w a) iK
      _ = B.point (u (w a)) (Fin.castAdd R.extension.freeCount j) := by rw [place]; rfl
      _ = _ := (congrFun hp _).trans (Fin.append_left _ _ _)
  · filter_upwards [(hu.comp hw).tendsto_atTop.eventually scales] with a hs i j eq
    let iK := Fin.cast hk i
    have node := free_node_cast hm hk signature i
    have vals : (Q.extension.signature.freeNode i).val = (K.F.freeNode iK).val := by
      simpa only [Fin.val_cast] using congrArg Fin.val node
    have read := heq_vector_read hm (lowerScale a) (Q.extension.signature.freeNode i) (K.F.freeNode iK) vals
    have place : Fin.cast sec.2.1.symm iK = j := Fin.ext eq
    calc
      _ = K.anchors.flag.scale (w a) (K.F.freeNode iK) := read
      _ = (H.endpoint.selectAnchors u hu).anchors.flag.scale (w a)
          ((H.endpoint.selectAnchors u hu).F.freeNode (Fin.cast sec.2.1.symm iK)) := sec.anchor_free_scale (w a) iK
      _ = B.flag.scale (u (w a)) (R.extension.signature.freeNode j) := by rw [place]; rfl
      _ = _ := congrFun hs _

#print axioms coordinates_of_selected_section

end Hilbert16.CleanRoom.FloorPlan
