import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial power domain of a realized floor

Hold all old free coordinates fixed and use the ordinary
product about the limiting point. The reference unit can
then be changed on that same chart.
Source: `05-elimination.tex:84–98,495–506,636–673,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {R : FloorPlan I} {u t : ℕ → ℕ}
  {Y : Fin (I.d + 1) → RealPacketField U R.extension.signature
    R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core}

/-- The unit slice which the test of the primitive expression supplies.
It is read only to obtain the power room.
Source: `04-calculus.tex:1109–1125`, `05-elimination.tex:593–605`. -/
def addedSlice (R : FloorPlan I) (D : Set (Space R.extension.freeCount)) (u : ℕ → ℕ) : Prop :=
  ∀ᶠ a in atTop,
    let ref := fun j => R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j)
    ∀ x : Space R.extension.freeCount, dist x ref < 1 →
      (∀ j, x (R.free j) = ref (R.free j)) → x ∈ D

theorem addedSlice.along {D : Set (Space R.extension.freeCount)}
    (h : R.addedSlice D u) (ht : StrictMono t) : R.addedSlice D (u ∘ t) :=
  ht.tendsto_atTop.eventually h

/-- The unit slice pays every power room of a vanishing width. -/
theorem addedSlice.room {D : Set (Space R.extension.freeCount)} (h : R.addedSlice D u) (hu : StrictMono u)
    (limit : Tendsto R.value atTop (𝓝 0)) : R.addedRoom D u := by
  refine ⟨1, 1, le_rfl, one_pos, ?_⟩
  filter_upwards [h, (limit.comp hu.tendsto_atTop).eventually (gt_mem_nhds one_pos)] with a room small
  intro ref x near same
  exact room x (near.trans (by simpa using small)) same

theorem addedRoom.along {D : Set (Space R.extension.freeCount)}
    (h : R.addedRoom D u) (ht : StrictMono t) : R.addedRoom D (u ∘ t) := by
  obtain ⟨pw,c,one,pos,room⟩ := h
  exact ⟨pw,c,one,pos,ht.tendsto_atTop.eventually room⟩

theorem addedRoom.real (room : R.addedRoom (Y 0).core.freeDomain u)
    (point : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (u a))
    (ρ : ℕ → ℝ) (limit : Tendsto ρ atTop (𝓝 0))
    (bound : ∀ᶠ a in atTop, ρ a ^ 2 ≤ R.value (u a)) :
    ∃ pw : ℕ, 1 ≤ pw ∧
      RoomIn B.point ρ pw (frozenSlice R.free B.point) (Y 0).core.realDomain := by
  obtain ⟨pw,c,one,pos,inside⟩ := room
  have K := (Y 0).core.ordinaryDomain_open.mem_nhds (Y 0).core.ordinary_contains
  obtain ⟨ε,pe,ball⟩ := Metric.mem_nhds_iff.mp K
  have small : Tendsto (fun a => c * ρ a ^ (2 * pw)) atTop (𝓝 0) := by
    simpa only [zero_pow (show 2 * pw ≠ 0 by omega), mul_zero] using
      (limit.pow (2 * pw)).const_mul c
  refine ⟨2 * pw, by omega, c, pos, ?_⟩
  filter_upwards [point, inside, bound, B.ordinary_converges.eventually (ball_mem_nhds _ (half_pos pe)),
    small.eventually (gt_mem_nhds (half_pos pe))] with a point ha comp near size x hx
  have dx : dist x (B.point a) < c * ρ a ^ (2 * pw) := hx.1
  apply ((Y 0).core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (packetOrdinaryInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) x)
        (packetOrdinaryInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) (B.point a)) ≤ dist x (B.point a) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (dx.trans size)) (mem_ball.mp near)).trans_eq (add_halves ε))
  · have eq : (fun j => R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j)) =
        packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) (B.point a) := by
      rw [point]
      exact funext fun j => (Fin.append_right (R.extension.flag.ordinary (u a))
        (fun l => R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode l)) j).symm
    apply ha
    · rw [eq]
      have d : dist (packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) x)
          (packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) (B.point a)) ≤ dist x (B.point a) :=
        (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.natAdd _ j)
      apply (d.trans_lt dx).trans_le
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) comp pw) pos.le
    · rw [eq]
      exact hx.2

theorem on_retested_chart (H : StageHistory source Y B)
    (p : Retention I H.endpoint) (hu : StrictMono u) (node : p.node = R.extension.oldNode)
    (free : p.free = R.free) (ord : p.ordinary = R.extension.retainedOrdinary)
    (point : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (u a))
    (scale : ∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (u a))
    (primitive : R.PrimitiveRowsAtStart H.endpoint)
    (start : p.LiteralStart (R.extension.subsequence ∘ u))
    (room : R.addedRoom (Y 0).core.freeDomain u) : R.initialRoom := by
  have reg : R.width.Regular H.endpoint := by
    apply Width.regular_of_log
    unfold Width.logRemainder width
    cases R.remainder with
    | none => exact Or.inl rfl
    | some cv => exact Or.inr ⟨cv.1,cv.2,rfl⟩
  have eq : ∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = R.value (u a) := by
    filter_upwards [point, scale] with a ha hb
    exact R.current_value H a (u a) ha hb
  refine ⟨U,I.d,Y,B,H,p,u,hu,node,free,ord,point,scale,primitive,start,reg,eq,?_⟩
  intro w same new _
  rw [free]
  apply room.real point _ new.vanishes.2
  filter_upwards [new.square_le reg same, eq] with a ha hb
  exact ha.trans_eq hb

#print axioms addedRoom.along
#print axioms addedRoom.real
#print axioms on_retested_chart

end Hilbert16.CleanRoom.FloorPlan
