import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticEstimate
import Hilbert16.CleanRoom.BothCoordinate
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
import Hilbert16.CleanRoom.LogRemainder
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
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common ordinary coordinate on the two comparison domains, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:241–245,319–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem bothEstimatesSel.coordinate (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (i : Fin U.n) :
    R.bothEstimatesSel fr h dim p pw B order accuracy 0
      (U.history.value (.ordinary i)) (E.history.value (.ordinary (p.ordinary i))) := by
  have bounded : PacketFormula.BoundedNear U.anchors.point U.b (U.history.value (.ordinary i)) :=
    PacketFormula.bounded_ordinary (v := fun t => t i) (continuous_apply i).continuousAt _
  have eq : U.history.value (.ordinary i) ∘ p.project = E.history.value (.ordinary (p.ordinary i)) := by
    funext y
    change p.project y (Fin.castAdd U.k i) = y (Fin.castAdd E.k (p.ordinary i))
    rw [CommonInputs.project, Fin.append_left]
  have smooth (x : Space (E.n + E.k)) :
      ContDiffAt ℝ order (E.history.value (.ordinary (p.ordinary i))) x :=
    (ContinuousLinearMap.proj (Fin.castAdd E.k (p.ordinary i)) :
      Space (E.n + E.k) →L[ℝ] ℝ).contDiff.contDiffAt
  have inside := test.admitted
  obtain ⟨_, _, lim, units, _, room, clock, tr⟩ := test
  refine ⟨⟨?_, CommonInputs.selected_bounded calculus tr room lim units (.ordinary i) trivial bounded⟩, ?_⟩
  · rw [eq]
    exact NearIn.refl (fun _ x => smooth x) (units.mono fun _ hi => hi.1.le)
  · intro Z tail fixed a w
    obtain ⟨track, admitted⟩ := fixed.projection tr inside
    obtain ⟨decay, pos, _⟩ := equation.current calculus tail
    have weak := equation.current_units calculus tail
    have target := p.ordinary_room_at (pw := B + 4) (u := a) track admitted
      (weak.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
    refine ⟨?_, CommonInputs.selected_bounded calculus track target decay weak (.ordinary i)
      trivial bounded⟩
    rw [eq]
    exact NearIn.refl (fun _ x => smooth x) (pos.mono fun _ hi => hi.le)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.coordinate
