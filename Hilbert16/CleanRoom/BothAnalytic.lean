import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticEstimate
import Hilbert16.CleanRoom.AnalyticReplay
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # Replay of an analytic operation on both domains

The ordinary neighborhood and the smaller differentiated balls
use exactly the same new arguments and the original operation.
No input is frozen when differentiating.
Source: `05-elimination.tex:264–281,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B pw s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k}
  {gs : Fin s → PacketFormula (E.d + 1) E.n E.m E.k}

set_option maxHeartbeats 2000000 in
theorem bothEstimates.analytic (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (one : 1 ≤ accuracy) (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (valid : ∀ j, Stage.wellFormed E.slots E.anchors (gs j))
    {loss : Fin s → ℕ}
    (args : ∀ j, R.bothEstimates h dim p pw B (order + 1) (accuracy + 1) (loss j)
      (U.history.value (fs j)) (E.history.value (gs j))) :
    Stage.wellFormed E.slots E.anchors (.analytic s G O gs) ∧
    R.bothEstimates h dim p pw B order accuracy 0
      (U.history.value (.analytic s G O fs)) (E.history.value (.analytic s G O gs)) := by
  obtain ⟨clock, track⟩ := test.2.2.2.2.2.2
  have inside := test.admitted
  have ordinary := fun j => (args j).values calculus equation test
  obtain ⟨power, _, lim, units, _, room, _⟩ := test
  refine ⟨OrdinaryComparison.analytic calculus equation one track inside adm valid ordinary,
    CommonInputs.scalarEstimate.analytic calculus track room lim units power one adm
      (fun j => (args j).1.1.of_le le_rfl (Nat.le_succ _) units), ?_⟩
  intro Z tail fixed a w
  obtain ⟨tr, admitted⟩ := fixed.projection track inside
  obtain ⟨decay, _, _⟩ := equation.current calculus tail
  have weak := equation.current_units calculus tail
  have target := p.ordinary_room_at (pw := B + 4) (u := a) tr admitted
    (weak.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  exact CommonInputs.scalarEstimate.analytic calculus tr target decay weak (by omega) one adm
    (fun j => ((args j).ordinary_scalar fixed).1.of_le le_rfl (Nat.le_succ _) weak)

#print axioms bothEstimates.analytic

end Hilbert16.CleanRoom.LiftRequest
