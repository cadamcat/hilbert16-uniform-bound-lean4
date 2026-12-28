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
import Hilbert16.CleanRoom.EstimateEquality
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # Replacing an old expression by an equal one on its room, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–293,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy loss B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k}
  {u f : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem LiftRequest.bothEstimatesSel.congr_old {p : CommonInputs U E R.mode.fresh}
    (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (both : R.bothEstimatesSel fr h dim p pw B order accuracy loss u v)
    (eq : EqOn u f U.field.core.realDomain) :
    R.bothEstimatesSel fr h dim p pw B order accuracy loss f v := by
  have inside := test.admitted
  obtain ⟨_, _, _, units, _, room, clock, tr⟩ := test
  refine ⟨both.1.congr_old room (units.mono fun _ hi => hi.1.le) eq, ?_⟩
  intro Z tail fixed a w
  obtain ⟨track, admitted⟩ := fixed.projection tr inside
  have weak := equation.current_units calculus tail
  have target := p.ordinary_room_at (pw := B + 4) (u := a) track admitted
    (weak.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  exact (both.ordinary_scalar fixed).congr_old target (weak.mono fun _ hi => hi.1.le) eq

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.congr_old
