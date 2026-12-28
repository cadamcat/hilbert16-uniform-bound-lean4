import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Next
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Plan
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.Tails
/-! # Selected initial histories through every target in the source room -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p 0 g)
  {R : PacketRequest m n k b} (P : FinitePreparation (C := C) p T.atlas R)

def sourceTargets (targets : PacketTargets C (sourcePlan T P).working) :
    PacketTargets C (D.plan (raisedRequest T P)).working where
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
  ordinary_range := targets.ordinary_range
  flag := targets.flag
  flag_saturated := targets.flag_saturated
  flag_scale := targets.flag_scale
  flag_background := targets.flag_background

/-- Every target in the source room starts a selected history. -/
theorem initial_histories (R : PacketRequest m n k b)
    (targets : PacketTargets C (sourcePlan T (finitePreparation p T.atlas R)).working) :
    let P := finitePreparation (C := C) p T.atlas R
    ∃ I : IndependentAnchorTests targets (sourcePlan T P).comparisons,
      ∃ history : ℕ → History T, ∀ q,
        (history q).state.request = (sourcePlan T P).working ∧
        HEq ((history q).state.family.test ()) (I.family.test q) ∧
        ((history q).state.evaluation ()).lift = (I.evaluation q).lift := by
  intro P
  obtain ⟨I, _hB, _hgeom, _hU, _hrate, _hG, hs, hh⟩ :=
    D.uniform_forward_anchors.produce (raisedRequest T P) (sourceTargets T P targets)
  let history : ℕ → History T := fun q =>
    { input := R
      base := hs q
      refines := by
        rw [(hh q).1]
        exact (D.plan (raisedRequest T P)).refines
      growth := (hh q).2.2.2 _ (demand_growth_raised T P) }
  have hPO := (plan_refines_raised T P).trans (D.plan (raisedRequest T P)).refines
  let hWO := PacketRequest.overlay_refines_right hPO
  let J : IndependentAnchorTests targets (sourcePlan T P).comparisons :=
    I.ofEvaluation hWO rfl rfl rfl rfl (fun q => (I.evaluation q).weaken hWO)
      (fun _ _ => rfl) (I.coverage_weaken hWO)
  have hreq : ∀ q, (history q).state.request = (sourcePlan T P).working := by
    intro q
    change P.plan.working.overlay (D.availability.state (hs q)).request = _
    rw [(hh q).1]
    rfl
  refine ⟨J, history, fun q => ⟨hreq q, ?_, ?_⟩⟩
  · exact PacketTest.weaken_heq (hh q).1 (hreq q) (hh q).2.1
      (history q).working_refines hWO
  · exact (hh q).2.2.1

end Hilbert16.InversePackets.OperationalLaterTailData
