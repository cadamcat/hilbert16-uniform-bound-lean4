import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawExactPlanJoins
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The finite plan in the selected native anchor's ordinary room -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- The selected native anchors have a strictly earlier backward range.
The finite request asks for that spare range and enough real jets for
its Taylor comparison before the native family is produced, and keeps
the same retained join inventory.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–172. -/
def nativeAnchorDemand (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R.withBackstep (R.backstep + 2) (by linarith [R.backstep_positive]) with
    jetOrder := max R.taylorOrder R.jetOrder }

theorem nativeAnchorDemand_refines (R : PacketRequest m n k b) : R.Refines (nativeAnchorDemand R) :=
  ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl,
    le_max_right _ _, le_rfl, by change R.backstep ≤ R.backstep + 2; linarith, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- The native anchor plan pays the original Taylor order in real jets
before its controlled family is chosen. -/
theorem nativeAnchorDemand_paysTaylor (R : PacketRequest m n k b) :
    R.taylorOrder ≤ (nativeAnchorDemand R).jetOrder := le_max_left _ _

variable (P : PlannedPacketRequest Out R) (Ctx : PacketData C)

/-- Once the output's finite numerical request and its source are fixed,
select the tighter ordinary room of the actual native anchor plan. Its
own comparison list and finite cuts are unchanged.
Source: 03-separation.tex:91–112,132–172,187–205; 04-calculus.tex:34–77. -/
def planOnNativeAnchorRoom : PlannedPacketRequest Out R :=
  let native := (Ctx.plan (nativeAnchorDemand P.working)).working
  let fit := (nativeAnchorDemand_refines P.working).trans (Ctx.plan (nativeAnchorDemand P.working)).refines
  { P with
    working := P.working.withRoom native.ordinary
    refines := P.refines.trans (refines_requestWithRoom P.working.refines_refl P.working.ordinary native.ordinary
      fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1) }

theorem planOnNativeAnchorRoom_controls :
    let native := (Ctx.plan (nativeAnchorDemand P.working)).working
    let V := (planOnNativeAnchorRoom P Ctx).working
    P.working.Refines V ∧ V.Refines native ∧ V.ordinary = native.ordinary ∧
      V.backstep + 2 ≤ native.backstep ∧ V.retainedJoins = P.working.retainedJoins := by
  intro native V
  have fit : P.working.Refines native := (nativeAnchorDemand_refines P.working).trans
    (Ctx.plan (nativeAnchorDemand P.working)).refines
  refine ⟨refines_requestWithRoom P.working.refines_refl P.working.ordinary native.ordinary
    fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refines_requestWithRoom fit native.ordinary native.ordinary Subset.rfl Subset.rfl, rfl, ?_, rfl⟩
  exact (Ctx.plan (nativeAnchorDemand P.working)).refines.2.2.2.2.2.2.2.2.2.2.1

#print axioms nativeAnchorDemand
#print axioms nativeAnchorDemand_refines
#print axioms nativeAnchorDemand_paysTaylor
#print axioms planOnNativeAnchorRoom
#print axioms planOnNativeAnchorRoom_controls
end Hilbert16.CleanRoom.JointGrowth
