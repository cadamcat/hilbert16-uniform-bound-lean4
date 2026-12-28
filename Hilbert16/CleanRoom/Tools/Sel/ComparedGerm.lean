import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedGerm
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FreeSliceDecay
import Hilbert16.CleanRoom.FreeWidthDecay
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingLimit
/-! # Equality of the two limiting ordinary functions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:561–586`, -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {f : U.Expression} {g : E.Expression}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2400000 in

theorem OrdinaryComparison.germ_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h hk p pw) (one : 1 ≤ accuracy)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (ok' : (E.history.packet g).isSome)
    (L : OrdinaryPacketLimit ((U.history.packet f).get ok))
    (M : OrdinaryPacketLimit ((E.history.packet g).get ok'))
    (near : R.OrdinaryComparison p accuracy (U.history.value f) (E.history.value g)) :
    M.value =ᶠ[𝓝 E.b] fun t => L.value (t ∘ p.ordinary) := by
  obtain ⟨_, d, K, hd, _, bound⟩ := near
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  have old := U.history.packet_result f (Option.some_get ok).symm
  have new := E.history.packet_result g (Option.some_get ok').symm
  obtain ⟨s, hs, oldLimit⟩ := old.projected_limit pos L tr test.admitted
  have continuous : Continuous (fun t : Space E.n => t ∘ p.ordinary) :=
    continuous_pi fun i => continuous_apply (p.ordinary i)
  have oldNear : ∀ᶠ t in 𝓝 E.b, Tendsto (fun i => U.history.value f
      (Fin.append (t ∘ p.ordinary) (packetFreeInput (p.project (E.anchors.point (s i))))))
      atTop (𝓝 (L.value (t ∘ p.ordinary))) := by
    have tend := continuous.tendsto E.b
    rw [show E.b ∘ p.ordinary = U.b from funext p.base] at tend
    exact tend.eventually oldLimit
  filter_upwards [new.pointwise_limit M, oldNear, R.widthPower_slice calculus h, ball_mem_nhds _ hd]
    with t newAt oldAt scale room
  have read (i : ℕ) : p.project (E.freeSlice t i) =
      Fin.append (t ∘ p.ordinary) (packetFreeInput (p.project (E.anchors.point i))) := by
    funext j
    induction j using Fin.addCases <;>
      simp [CommonInputs.project, Endpoint.freeSlice, packetFreeInput]
  have gap : Tendsto (fun i => E.history.value g (E.freeSlice t i) -
      U.history.value f (p.project (E.freeSlice t i))) atTop (𝓝 0) := by
    have tiny := (scale.pow accuracy).const_mul K
    rw [zero_pow (by omega : accuracy ≠ 0), mul_zero] at tiny
    refine squeeze_zero_norm' ?_ tiny
    filter_upwards [bound] with i hi
    have fit : dist (E.field.ordinaryInput (E.freeSlice t i)) E.b < d := by
      rw [E.freeSlice_ordinary]
      exact Metric.mem_ball.mp room
    exact (hi _ fit (E.freeSlice_free t i)).2.2.2.2
  have oldRead : Tendsto (fun i => U.history.value f (p.project (E.freeSlice t (s i))))
      atTop (𝓝 (L.value (t ∘ p.ordinary))) :=
    oldAt.congr (fun i => congrArg (U.history.value f) (read (s i)).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((newAt.comp hs.tendsto_atTop).sub oldRead) (gap.comp hs.tendsto_atTop))

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.OrdinaryComparison.germ_sel
