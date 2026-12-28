import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Tools.CompletedRowNeighborhood
import Hilbert16.CleanRoom.Tools.StageCommonRealRoom
/-! # Comparisons of corresponding real fields along arbitrary regimes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag Tag' : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {Z : Fin (d+1) → RealPacketField Tag' F n b}

/-- The two actual field lists agree at a shared real input,
eventually along every regime of the second field list. Admission
in the first field is required at the point being compared. -/
def CommonAlong (Y : Fin (d+1) → RealPacketField Tag F n b)
    (Z : Fin (d+1) → RealPacketField Tag' F n b) : Prop :=
  ∀ W : PacketRegimeWitness (Z 0).core, ∀ᶠ q in atTop,
    W.point q ∈ (Y 0).core.realDomain →
      (∀ i, (Y i).value (W.point q) = (Z i).value (W.point q)) ∧ (Y 0).scale (W.point q) = (Z 0).scale (W.point q)

/-- A common real ordinary neighborhood gives comparison along each
admitted regime, since its ordinary inputs converge to the base. -/
theorem CommonRealRoom.commonAlong (h : CommonRealRoom Y Z) : CommonAlong Y Z := by
  obtain ⟨r,hr,room⟩ := h
  intro W
  filter_upwards [W.ordinary_converges.eventually (ball_mem_nhds b hr)] with q near adm
  exact room _ adm (W.admissible q) near

set_option maxHeartbeats 6000000 in
/-- Sequential comparison along every regime yields the actual
ordinary comparison ball needed to evaluate all literal formulas.
The old shared reference points pay admission of the old free block. -/
theorem CommonAlong.anchor_ball (h : CommonAlong Y Z)
    (B : PacketRegimeWitness (Y 0).core) (B' : PacketRegimeWitness (Z 0).core)
    {s : ℕ → ℕ} (points : B'.point = B.point ∘ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ ball b r,
      ∀ᶠ y in 𝓝 (Fin.append t (packetFreeInput (B'.point q))),
        (∀ i, (Y i).value y = (Z i).value y) ∧ (Y 0).scale y = (Z 0).scale y := by
  let p (x : Space (n+k)) := x ∈ (Y 0).core.realDomain →
    (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x
  obtain ⟨r,hr,room⟩ := ordinary_free_box B' p h 1
  have contO : Continuous (packetOrdinaryInput (n := n) (k := k)) := continuous_pi fun i => continuous_apply _
  have contF : Continuous (packetFreeInput (n := n) (k := k)) := continuous_pi fun i => continuous_apply _
  obtain ⟨rY,positiveY,smallY⟩ := Metric.mem_nhds_iff.mp ((Y 0).core.ordinaryDomain_open.mem_nhds (Y 0).core.ordinary_contains)
  obtain ⟨rZ,positiveZ,smallZ⟩ := Metric.mem_nhds_iff.mp ((Z 0).core.ordinaryDomain_open.mem_nhds (Z 0).core.ordinary_contains)
  refine ⟨min r (min rY rZ),lt_min hr (lt_min positiveY positiveZ),?_⟩
  filter_upwards [room] with q compare t ht
  let x := Fin.append t (packetFreeInput (B'.point q))
  have tNear := lt_min_iff.mp (mem_ball.mp ht)
  have tBoth := lt_min_iff.mp tNear.2
  have domY : x ∈ (Y 0).core.realDomain := by
    apply ((Y 0).core.real_domain_product _).mpr
    constructor
    · simpa only [x,packetOrdinaryInput,Fin.append_left] using smallY (mem_ball.mpr tBoth.1)
    · have h := ((Y 0).core.real_domain_product _).mp (B.admissible (s q))
      simpa only [x,packetFreeInput,Fin.append_right,points,Function.comp_apply] using h.2
  have domZ : x ∈ (Z 0).core.realDomain := by
    apply ((Z 0).core.real_domain_product _).mpr
    constructor
    · simpa only [x,packetOrdinaryInput,Fin.append_left] using smallZ (mem_ball.mpr tBoth.2)
    · simpa only [x,packetFreeInput,Fin.append_right] using (((Z 0).core.real_domain_product _).mp (B'.admissible q)).2
  have near : packetOrdinaryInput x ∈ ball b r := by
    have read : packetOrdinaryInput x = t := funext fun j => Fin.append_left _ _ _
    rw [read]
    exact mem_ball.mpr tNear.1
  have nearFree : packetFreeInput x ∈ ball (packetFreeInput (B'.point q)) 1 := by
    have read : packetFreeInput x = packetFreeInput (B'.point q) := funext fun j => Fin.append_right _ _ _
    rw [read]
    exact mem_ball_self one_pos
  filter_upwards [(Y 0).core.realDomain_open.mem_nhds domY,(Z 0).core.realDomain_open.mem_nhds domZ,
    (contO.tendsto x).eventually (isOpen_ball.mem_nhds near),
    (contF.tendsto x).eventually (isOpen_ball.mem_nhds nearFree)] with y hy hz ho hf
  apply compare y hz (fun j => ?_) (fun i => ?_) hy
  · exact lt_of_le_of_lt (dist_le_pi_dist (packetOrdinaryInput y) b j) (mem_ball.mp ho)
  · have bound := (dist_le_pi_dist (packetFreeInput y) (packetFreeInput (B'.point q)) i).trans_lt (mem_ball.mp hf)
    exact le_of_lt (by simpa only [Real.dist_eq,packetFreeInput] using bound)

#print axioms CommonRealRoom.commonAlong
#print axioms CommonAlong.anchor_ball

end Hilbert16.CleanRoom.Stage
