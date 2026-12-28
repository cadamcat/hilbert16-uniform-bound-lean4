import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RoomPlan
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.TargetSubsequence
import Hilbert16.RootTargets.RootRequest
/-!
# The same real targets in the fixed root room

Source: 03-separation.tex:78–112,222–227,1211–1224.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

open Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R R' : PacketRequest m n k b}

/-- The same anchors, viewed on a request that contains their ordinary points. -/
def retargetPacketTargets (targets : PacketTargets C R)
    (hroom : ∀ q, (fun j => (targets.point q (Fin.castAdd k j) : ℂ)) ∈
      R'.ordinary.smaller) : PacketTargets C R' where
  firstBand := targets.firstBand
  firstBand_zero := targets.firstBand_zero
  point := targets.point
  point_admissible := targets.point_admissible
  lift := targets.lift
  lift_real := targets.lift_real
  central := targets.central
  logarithm := targets.logarithm
  background := targets.background
  logarithm_real := targets.logarithm_real
  background_real := targets.background_real
  ordinary_range := hroom
  flag := targets.flag
  flag_saturated := targets.flag_saturated
  flag_scale := targets.flag_scale
  flag_background := targets.flag_background

theorem retargetPacketTargets_point (targets : PacketTargets C R)
    (hroom : ∀ q, (fun j => (targets.point q (Fin.castAdd k j) : ℂ)) ∈
      R'.ordinary.smaller) (q : ℕ) :
    (retargetPacketTargets targets hroom).point q = targets.point q := rfl

theorem retargetPacketTargets_lift (targets : PacketTargets C R)
    (hroom : ∀ q, (fun j => (targets.point q (Fin.castAdd k j) : ℂ)) ∈
      R'.ordinary.smaller) (q : ℕ) :
    (retargetPacketTargets targets hroom).lift q = targets.lift q := rfl

theorem retarget_room_subset (targets : PacketTargets C R)
    (hsub : R.ordinary.smaller ⊆ R'.ordinary.smaller) :
    ∀ q, (fun j => (targets.point q (Fin.castAdd k j) : ℂ)) ∈ R'.ordinary.smaller :=
  fun q => hsub (targets.ordinary_range q)

theorem retargetPacketTargets_actualValue (targets : PacketTargets C R)
    (hroom : ∀ q, (fun j => (targets.point q (Fin.castAdd k j) : ℂ)) ∈
      R'.ordinary.smaller) (q : ℕ) :
    (retargetPacketTargets targets hroom).actualValue q = targets.actualValue q := rfl

/-- The plan's smaller room lies in the empty-join working room. -/
theorem rootRoom_smaller_subset (D : PacketData C) (R : PacketRequest m n k b) :
    (rootRoomPlan D R).plan.working.ordinary.smaller ⊆
      (D.plan (rootRequest D)).working.ordinary.smaller := by
  intro x hx
  exact (rootRoomPlan D R).inside
    ((rootRoomPlan D R).plan.working.ordinary.closure_inside (subset_closure hx))

/-- Targets on the shrunk plan, viewed on the empty-join working request. -/
def rootRetargetedTargets (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) :
    PacketTargets C (D.plan (rootRequest D)).working :=
  retargetPacketTargets T (retarget_room_subset T (rootRoom_smaller_subset D R))

theorem rootRetargetedTargets_point (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (q : ℕ) :
    (rootRetargetedTargets D R T).point q = T.point q :=
  retargetPacketTargets_point T (retarget_room_subset T (rootRoom_smaller_subset D R)) q

theorem rootRetargetedTargets_lift (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (q : ℕ) :
    (rootRetargetedTargets D R T).lift q = T.lift q :=
  retargetPacketTargets_lift T (retarget_room_subset T (rootRoom_smaller_subset D R)) q

theorem rootRetargetedTargets_actualValue (D : PacketData C)
    (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (q : ℕ) :
    (rootRetargetedTargets D R T).actualValue q = T.actualValue q :=
  retargetPacketTargets_actualValue T
    (retarget_room_subset T (rootRoom_smaller_subset D R)) q


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
