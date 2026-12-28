import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CancelDivisor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RelativeInverted
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ChargedCalculation
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.RelativeScalar
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # A relative estimate from the replayed inverse product, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:283–317,439–493,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {time : ℕ → ℕ} {p : CommonInputs U E R.mode.fresh}
  {G : E.Expression} {f : Space (U.n + U.k) → ℝ} {ν : Space E.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 1900000 in

theorem corrects_of_inverse_sel (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (inputs : R.testInputsSel fr h hk p pw)
    (test : Correction E (some G)) (nn : 0 ≤ exponentOfCoordinates E.m ν)
    {γ : Space U.m} (same : HEq (-ν) γ)
    (both : R.bothEstimatesSel fr h hk p pw B order (accuracy + 1) loss
      (U.history.value (.monomial γ)) (E.history.value (G.mul (.monomial (-ν)))))
    (V : Segment X I Z) (valid : R.continuationSel fr V E pw) :
    R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ (-ν) G := by
  obtain ⟨⟨_, ordered⟩, tail, W, dim, init, start, stable⟩ := valid
  have ordinary := ordinaryRelative.cancel h test nn (both.values calculus equation inputs)
  obtain ⟨power, _, lim, units, room, target, _⟩ := inputs
  have close := NearIn.cancel_divisor (g := U.history.value (.monomial γ) ∘ p.project)
    (f := G) calculus ν nn lim units room (both.1.1.of_le le_rfl (Nat.le_succ _) units)
  have bound : RoomIn E.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt E h) pw
      (frozenSlice (fun j => Fin.cast hk (R.retention.free (fr j))) E.anchors.point)
      {x | 1 / 2 ≤ |E.history.value G x|} := by
    obtain ⟨c, hc, good⟩ := test.room_bound power lim units room
    exact ⟨c, hc, good.mono fun _ hi x hx => (hi x hx).1.trans (le_abs_self _)⟩
  have pos := units.mono fun _ h => h.1.le
  refine ⟨same, test, relative_of_comparison_sel init stable start tail hk ordinary
    (by norm_num : (0 : ℝ) < 1 / 2) ?_ ?_ pos⟩
  · rw [ordered.1]
    exact (room.inter target pos).inter bound pos
  · rw [ordered.1]
    exact close

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.corrects_of_inverse_sel
