import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
/-
Retarget a real anchor sequence into another ordinary room.

The points, lifts and representatives are request data only through the
ordinary-range condition. A room inclusion moves the same anchors onto the
new request.
Source: 03-separation.tex:78–112.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R R' : PacketRequest m n k b}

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

theorem retarget_room_subset (targets : PacketTargets C R)
    (hsub : R.ordinary.smaller ⊆ R'.ordinary.smaller) :
    ∀ q, (fun j => (targets.point q (Fin.castAdd k j) : ℂ)) ∈ R'.ordinary.smaller :=
  fun q => hsub (targets.ordinary_range q)

end Hilbert16.RootTargets
