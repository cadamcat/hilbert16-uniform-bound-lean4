import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.FormulaCommonRoom
/-! # Common real ordinary rooms of corresponding calculations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag Tag' : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {Z : Fin (d+1) → RealPacketField Tag' F n b}

/-- The actual scalar lists and scales agree on a fixed ordinary
neighborhood wherever the two real charts are simultaneously admitted. -/
def CommonRealRoom (Y : Fin (d+1) → RealPacketField Tag F n b)
    (Z : Fin (d+1) → RealPacketField Tag' F n b) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ (Y 0).core.realDomain, x ∈ (Z 0).core.realDomain →
    packetOrdinaryInput x ∈ Metric.ball b r → (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x

set_option maxHeartbeats 6000000 in
/-- Every shared actual anchor has a fixed ordinary ball in the
intersection of the two product domains. All formula germs agree
on the local neighborhoods of that ball. -/
theorem CommonRealRoom.anchor_ball (h : CommonRealRoom Y Z)
    (B : PacketRegimeWitness (Y 0).core) (B' : PacketRegimeWitness (Z 0).core)
    {s : ℕ → ℕ} (points : B'.point = B.point ∘ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ q t, t ∈ Metric.ball b r →
      let x := Fin.append t (packetFreeInput (B'.point q))
      x ∈ (Y 0).core.realDomain ∧ x ∈ (Z 0).core.realDomain ∧
      ∀ᶠ y in 𝓝 x, (∀ i, (Y i).value y = (Z i).value y) ∧ (Y 0).scale y = (Z 0).scale y := by
  obtain ⟨r,hr,cmp⟩ := h
  have cont : Continuous (packetOrdinaryInput (n := n) (k := k)) := continuous_pi fun i => continuous_apply _
  obtain ⟨rY,positiveY,smallY⟩ := Metric.mem_nhds_iff.mp ((Y 0).core.ordinaryDomain_open.mem_nhds (Y 0).core.ordinary_contains)
  obtain ⟨rZ,positiveZ,smallZ⟩ := Metric.mem_nhds_iff.mp ((Z 0).core.ordinaryDomain_open.mem_nhds (Z 0).core.ordinary_contains)
  refine ⟨min r (min rY rZ),lt_min hr (lt_min positiveY positiveZ),?_⟩
  intro q t ht
  let x := Fin.append t (packetFreeInput (B'.point q))
  have tNear := lt_min_iff.mp (Metric.mem_ball.mp ht)
  have tBoth := lt_min_iff.mp tNear.2
  have domY : x ∈ (Y 0).core.realDomain := by
    apply ((Y 0).core.real_domain_product _).mpr
    constructor
    · simpa only [x,packetOrdinaryInput,Fin.append_left] using smallY (Metric.mem_ball.mpr tBoth.1)
    · have h := ((Y 0).core.real_domain_product _).mp (B.admissible (s q))
      simpa only [x,packetFreeInput,Fin.append_right,points,Function.comp_apply] using h.2
  have domZ : x ∈ (Z 0).core.realDomain := by
    apply ((Z 0).core.real_domain_product _).mpr
    constructor
    · simpa only [x,packetOrdinaryInput,Fin.append_left] using smallZ (Metric.mem_ball.mpr tBoth.2)
    · simpa only [x,packetFreeInput,Fin.append_right] using (((Z 0).core.real_domain_product _).mp (B'.admissible q)).2
  have near : packetOrdinaryInput x ∈ Metric.ball b r := by
    have read : packetOrdinaryInput x = t := funext fun j => Fin.append_left _ _ _
    rw [read]
    exact Metric.mem_ball.mpr tNear.1
  refine ⟨domY,domZ,?_⟩
  filter_upwards [(Y 0).core.realDomain_open.mem_nhds domY,(Z 0).core.realDomain_open.mem_nhds domZ,
    (cont.tendsto x).eventually (Metric.isOpen_ball.mem_nhds near)] with y hy hz ho
  exact cmp y hy hz ho

end Stage

namespace StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two actual stores of the same expression preserve the common-room
comparison on their new real domains, even if the stores have chosen
different restrictions and different finite tails. -/
theorem store_common_real_room (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonRealRoom Y Z) (f : PacketFormula (d+1) N M K)
    (adm : Stage.wellFormed Y B f) (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (can : Stage.canStore Y B f ok)
    (adm' : Stage.wellFormed Z B' f) (ok' : (H'.packet f).isSome) (pos' : ((H'.packet f).get ok').Positive)
    (can' : Stage.canStore Z B' f ok') :
    Stage.CommonRealRoom (Stage.store Y B f ok can) (Stage.store Z B' f ok' can') := by
  obtain ⟨r,hr,room⟩ := common
  refine ⟨r,hr,?_⟩
  intro x hx hy close
  have inside := (Stage.store_restriction Y B f ok H.ready can).real_subset hx
  have inside' := (Stage.store_restriction Z B' f ok' H'.ready can').real_subset hy
  have same := room x inside inside' close
  have cmp : ∀ᶠ y in 𝓝 x, (∀ i, (Y i).value y = (Z i).value y) ∧ (Y 0).scale y = (Z 0).scale y := by
    have cont : Continuous (packetOrdinaryInput (n := N) (k := K)) := continuous_pi fun i => continuous_apply _
    filter_upwards [(Y 0).core.realDomain_open.mem_nhds inside,(Z 0).core.realDomain_open.mem_nhds inside',
      (cont.tendsto x).eventually (Metric.isOpen_ball.mem_nhds close)] with y a b near
    exact room y a b near
  refine ⟨fun i => ?_,?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [H.store_last_value f adm ok pos can x hx,H'.store_last_value f adm' ok' pos' can' x hy]
      exact (PacketFormula.eval_congr_germ cmp f).self_of_nhds
    | cast j =>
      rw [Stage.store_value_castSucc Y B f ok can j,Stage.store_value_castSucc Z B' f ok' can' j]
      exact same.1 j
  · rw [Stage.store_scale Y B f ok can hx,Stage.store_scale Z B' f ok' can' hy]
    exact same.2

#print axioms Stage.CommonRealRoom.anchor_ball
#print axioms store_common_real_room

end StageHistory
end Hilbert16.CleanRoom
