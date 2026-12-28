import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionLowerCoordinates
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The independent coordinates of the chosen physical reference

All retained lower ordinary inputs and independent free values
come from the selected numerical lower realization. Inserting the
prescribed transverse value gives the original physical numerical
point on the composed reference clock. Source:
`05-elimination.tex:120–135,233–245,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V G : Endpoint source} {B : Segment X I V} {δ : NumericalWidth} {v : ℕ → ℕ}
  (S : PhysicalLowerPlan (G := G) B δ v)
  {Y : Fin (I.d+1) → RealPacketField U S.lower.extension.signature S.lower.extension.ordinaryCount S.lower.extension.flag.ordinaryLimit}
  {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W)
  {G' D' : Endpoint source}

private theorem selected_shape {U V : Endpoint source} {u : ℕ → ℕ}
    (h : U.SelectedFields V u) : U.n = V.n ∧ U.k = V.k ∧ U.m = V.m ∧ HEq U.F V.F := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl,rfl,HEq.rfl⟩

private theorem selected_points {U V : Endpoint source} {u : ℕ → ℕ}
    (h : U.SelectedFields V u) : ∀ a (i : Fin (U.n+U.k)) (j : Fin (V.n+V.k)),
      i.val = j.val → U.anchors.point (u a) i = V.anchors.point a j := by
  obtain ⟨_,_,rfl,_,points,_⟩ := h
  intro a i j eq
  have same := Fin.ext eq
  subst j
  exact (congrFun (congrFun points a) i).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The selected realized lower flag and exactly prescribed signed
transverse value determine the entire independent physical point. -/
theorem final_reference_inputs (t u : ℕ → ℕ) (ht : StrictMono t) (hu : StrictMono u)
    (points : ∀ᶠ a in atTop, W.point a = Refinement.point S.lower.extension (t a))
    (sel : H.endpoint.SelectedFields D' u) (sec : SectionOf G' D')
    (transverse : ∀ a (j : Fin S.physical.extension.ordinaryCount), j.val = D'.n →
      G'.anchors.point a sec.transverseIndex = S.physical.extension.flag.ordinary (S.time (t (u a))) j) :
    (∀ᶠ a in atTop, ∀ (i : Fin G'.n) (j : Fin S.physical.extension.ordinaryCount), i.val = j.val →
      G'.anchors.point a (Fin.castAdd G'.k i) = S.physical.extension.flag.ordinary (S.time (t (u a))) j) ∧
    ∀ᶠ a in atTop, ∀ (i : Fin G'.k) (j : Fin S.physical.extension.freeCount), i.val = j.val →
      G'.anchors.point a (Fin.natAdd G'.n i) =
        S.physical.extension.flag.sequence.scale (S.time (t (u a))) (S.physical.extension.signature.freeNode j) := by
  obtain ⟨dn,dk,dm,dsig⟩ := selected_shape sel
  change S.lower.extension.ordinaryCount = D'.n at dn
  change S.lower.extension.freeCount = D'.k at dk
  constructor
  · filter_upwards [hu.tendsto_atTop.eventually points,(ht.comp hu).tendsto_atTop.eventually S.ordinaryInputs] with a hp values i j eq
    by_cases last : i.val = D'.n
    · have h : Fin.castAdd G'.k i = sec.transverseIndex := Fin.ext last
      rw [h]
      exact transverse a j (eq.symm.trans last)
    · have lt : i.val < D'.n := by have := i.isLt; have := sec.1; omega
      let iD : Fin D'.n := ⟨i.val,lt⟩
      let iL := Fin.cast dn.symm iD
      have h : Fin.cast sec.1.symm iD.castSucc = i := Fin.ext rfl
      have read := selected_points sel a (Fin.castAdd S.lower.extension.freeCount iL) (Fin.castAdd D'.k iD) rfl
      change W.point (u a) (Fin.castAdd S.lower.extension.freeCount iL) = _ at read
      have value := values iL j eq
      calc
        _ = D'.anchors.point a (Fin.castAdd D'.k iD) := by rw [← h]; exact (sec.anchor_ordinary a iD).symm
        _ = W.point (u a) (Fin.castAdd S.lower.extension.freeCount iL) := read.symm
        _ = S.lower.extension.flag.ordinary (t (u a)) iL := (congrFun hp _).trans (Fin.append_left _ _ _)
        _ = _ := value
  · filter_upwards [hu.tendsto_atTop.eventually points,(ht.comp hu).tendsto_atTop.eventually S.freeInputs] with a hp values i j eq
    let iD := Fin.cast sec.2.1 i
    let iL := Fin.cast dk.symm iD
    have read := selected_points sel a (Fin.natAdd S.lower.extension.ordinaryCount iL) (Fin.natAdd D'.n iD) (by simp [dn,iL])
    change W.point (u a) (Fin.natAdd S.lower.extension.ordinaryCount iL) = _ at read
    have value := values iL j eq
    have retained : G'.anchors.point a (Fin.natAdd G'.n i) = D'.anchors.point a (Fin.natAdd D'.n iD) := by
      have r := sec.anchor_free_scale a iD
      rw [D'.anchors.flag_scale,G'.anchors.flag_scale,packet_real_free_scale,packet_real_free_scale] at r
      exact r.symm
    calc
      _ = D'.anchors.point a (Fin.natAdd D'.n iD) := retained
      _ = W.point (u a) (Fin.natAdd S.lower.extension.ordinaryCount iL) := read.symm
      _ = S.lower.extension.flag.sequence.scale (t (u a)) (S.lower.extension.signature.freeNode iL) :=
        (congrFun hp _).trans (Fin.append_right _ _ _)
      _ = _ := value

#print axioms final_reference_inputs

end Hilbert16.CleanRoom.FloorPlan
