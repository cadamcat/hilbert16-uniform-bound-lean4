import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EqualNew
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.EstimateEquality
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Equality on the room of the new slot, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,425–435,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy loss B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k}
  {u : Space (U.n + U.k) → ℝ} {v g : Space (E.n + E.k) → ℝ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem bothEstimatesSel.congr_new {p : CommonInputs U E R.mode.fresh}
    (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (both : R.bothEstimatesSel fr h dim p pw B order accuracy loss u v)
    (eq : EqOn v g E.field.core.realDomain) :
    R.bothEstimatesSel fr h dim p pw B order accuracy loss u g := by
  obtain ⟨_, _, _, units, room, _⟩ := test
  refine ⟨⟨NearIn.of_room both.1.1 room E.field.core.realDomain_open
    (fun _ _ hx => eq hx) (fun _ _ _ => rfl) (units.mono fun _ hi => hi.1.le), both.1.2⟩, ?_⟩
  intro Z tail fixed a w
  have weak := (equation.current_units calculus tail).mono fun _ hi => And.intro hi.1.le hi.2
  have sub := E.ordinary_room_at tail.tracks_anchors
    (Eventually.of_forall fun i => tail.inside _ (Z.anchors.admissible i)) weak
  have prior := both.ordinary_scalar fixed
  exact ⟨NearIn.of_room prior.1 (sub.raise_power weak (Nat.zero_le (B + 4)))
    E.field.core.realDomain_open (fun _ _ hx => eq hx) (fun _ _ _ => rfl)
    (weak.mono fun _ hi => hi.1), prior.2⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.congr_new
