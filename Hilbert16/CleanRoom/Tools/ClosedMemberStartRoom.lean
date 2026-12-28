import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AdmittedRegularCut
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.MatchedLiftFreeDimension
import Hilbert16.CleanRoom.Tools.MemberStartRoom
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.StageBlockAnchors
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomWith
/-! # The start room of the comparison of a selected physical member

The comparison of the physical center with the ambient chart of a selected
physical member has a start room in the floor of the member's hits. Both
charts restrict to selected copies: the center to the block start, the member
to an admitted realization of the block end. The realization has the start
room of the block, read through it, and the comparison of the two charts keeps
the free inputs of the block, retained through the realization.
Source: `05-elimination.tex:84–98,598–605,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable {X Z J E : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {oldClock : ℕ → ℕ} {w : ℕ → ℝ} {C : Segment Z J E}
  {Start : ∀ {U V : Endpoint source}, Retention U V → Prop}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The comparison of a selected physical member over an admitted realization
of the end of a block has a start room in the floor of the block at the hits of
the member, with the constant and the power of the room of the realization. -/
theorem ProjectedPhysicalMemberWith.retain_startRoomWith
    (M : ProjectedPhysicalMemberWith C Start i r j l oldClock w)
    {I V : Endpoint source} (B : Segment Z I V) (p : Retention I J) {clock v : ℕ → ℕ}
    (adm : p.Admitted (clock ∘ v)) (hclock : StrictMono clock) (hv : StrictMono v)
    (cclock : C.clock = B.clock ∘ (clock ∘ v))
    (cfree : ∀ i, C.retention.free i = p.free (B.retention.free i))
    (δ : NumericalWidth) {c : ℝ} {power : ℕ} (hc : 0 < c)
    (room : ∀ᶠ a in atTop, ∀ u : Space J.k,
      dist u (J.field.freeInput (J.anchors.point a)) < c * (δ.value ∘ B.clock ∘ clock) (v a) ^ power →
      (∀ j, u (J.oldFree j) = J.field.freeInput (J.anchors.point a) (J.oldFree j)) →
      segment ℝ (fun j => J.field.freeInput (J.anchors.point a) (p.free (B.retention.free j)))
        (fun j => u (p.free (B.retention.free j))) ⊆ Z.field.core.freeDomain →
      u ∈ J.field.core.freeDomain) :
    M.retain.StartRoomWith (δ.value ∘ C.index ∘ M.a) c power := by
  have hu : StrictMono (J.indexAt E C.earlier ∘ M.a) :=
    (Endpoint.indexAt_strictMono C.earlier).comp M.strictA
  have floor : δ.value ∘ C.index ∘ M.a =
      (fun b => (δ.value ∘ B.clock ∘ clock) (v b)) ∘ (J.indexAt E C.earlier ∘ M.a) := by
    funext a
    change δ.value (C.clock (J.indexAt E C.earlier (M.a a))) = _
    rw [cclock]
    rfl
  -- the block start and its realization at the hits of the block
  have hitsB := Retention.Starts.project_anchors B.initial
  have base : ∀ᶠ y in atTop, ∀ j : Fin Z.k,
      J.field.freeInput (J.anchors.point y) (p.free (B.retention.free j)) =
        Z.field.freeInput (Z.anchors.point (C.clock y)) j := by
    filter_upwards [(hclock.comp hv).tendsto_atTop.eventually hitsB] with y hy j
    have hit := adm.toReplays.hits y
    rw [cclock]
    change J.anchors.point y (Fin.natAdd J.n (p.free (B.retention.free j))) =
      Z.anchors.point (B.clock (clock (v y))) (Fin.natAdd Z.n j)
    have e1 := congrFun hit (Fin.natAdd I.n (B.retention.free j))
    have e2 := congrFun hy (Fin.natAdd Z.n j)
    simp only [Retention.project, Fin.append_right] at e1 e2
    rw [e1]
    exact e2
  -- the retained free inputs of the comparison
  have hZ : M.center.ambient.k = Z.k := M.center.zeroSection.2.1.trans (Endpoint.SelectedFields.freeCount_eq M.center.fields).symm
  have hJ : M.ambient.k = J.k := M.zeroSection.2.1.trans (Endpoint.SelectedFields.freeCount_eq M.lowerFields).symm
  have free : ∀ (j : Fin M.center.ambient.k) (j' : Fin Z.k), j.val = j'.val →
      (M.retain.free j).val = (p.free (B.retention.free j')).val := by
    intro j j' hj
    have e := heq_embedding_val hZ.symm hJ.symm M.ambientFree.symm j
    rw [e, ← cfree]
    exact congrArg (fun x => (C.retention.free x).val) (Fin.ext hj)
  rw [floor]
  exact Retention.startRoomWith_of_sections hu M.center.fields M.center.zeroSection M.lowerFields
    M.zeroSection M.retain (zclock := C.clock) (fun a => by rw [M.centerClock]; rfl)
    (f := fun j => p.free (B.retention.free j)) free base (fun _ => (δ.positive _).le)
    (Eventually.of_forall fun _ => δ.small _) hc room

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a selected physical member over an admitted realization
of the end of a block has a start room in the floor of the block at the hits of
the member. -/
theorem ProjectedPhysicalMemberWith.retain_startRoom
    (M : ProjectedPhysicalMemberWith C Start i r j l oldClock w)
    {I V : Endpoint source} (B : Segment Z I V) (p : Retention I J) {clock v : ℕ → ℕ}
    (adm : p.Admitted (clock ∘ v)) (hclock : StrictMono clock) (hv : StrictMono v)
    (cclock : C.clock = B.clock ∘ (clock ∘ v))
    (cfree : ∀ i, C.retention.free i = p.free (B.retention.free i))
    (δ : NumericalWidth) (block : B.retention.StartRoomAlong clock (δ.value ∘ B.clock ∘ clock)) :
    M.retain.StartRoom (δ.value ∘ C.index ∘ M.a) := by
  have strictB : StrictMono B.clock := Retention.Starts.clock_strictMono B.initial
  have small : Tendsto (δ.value ∘ B.clock ∘ clock) atTop (𝓝 0) :=
    δ.tends_zero.comp (strictB.comp hclock).tendsto_atTop
  obtain ⟨c, power, hc, room⟩ := adm.startRoom_of_block hv (fun _ => (δ.positive _).le) small block
  exact (M.retain_startRoomWith B p adm hclock hv cclock cfree δ hc room).startRoom hc

#print axioms ProjectedPhysicalMemberWith.retain_startRoomWith
#print axioms ProjectedPhysicalMemberWith.retain_startRoom

end Hilbert16.CleanRoom.InductionCases
