import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestMoveArrays
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPairedMove
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
/-! # The retained affine transformation on the selected samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D R S : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {c : Space E.n} {c' : Space D.n}
  {L : Space E.n ≃L[ℝ] Space E.n} {L' : Space D.n ≃L[ℝ] Space D.n}

theorem project_affine {b₁ : Space E.n} {b₂ : Space D.n}
    (lift : RetainedAffine p.ordinary b₁ c L b₂ c' L') (x : Space (D.n+D.k)) :
    p.project (affinePacketInput D.k b₂ c' L' x) = affinePacketInput E.k b₁ c L (p.project x) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [project, Fin.append_left, affinePacketInput_ordinary]
    exact congrFun (lift.project (fun l => x (Fin.castAdd D.k l))) i
  · simp only [project, Fin.append_right, affinePacketInput_free]

variable (lift : RetainedAffine p.ordinary E.b c L D.b c' L')
  (old : Move.ScheduledPreparedMove (.affine E.b c L) E.slots E.anchors)

private theorem affine_point (a : ℕ) :
    old.regime.point a = affinePacketInput E.k c E.b L.symm (E.anchors.point (old.clock a)) :=
  congrFun old.along.choose_spec a

include lift in
/-- The selected inverse affine transformation keeps each passive
parameter and projects to the old inverse transformation on the
prescribed clock. Source: `04-calculus.tex:1121–1133`. -/
theorem replayAt_affine_pair (g : ScheduledPreparedRetention R S)
    {u v w : ℕ → ℕ} (hv : StrictMono v) (hw : StrictMono w)
    (ins : p.sameInsertion g)
    (prior : p.Chronological (old.clock ∘ (v ∘ w)) (fun _ _ h => h.zeroCoefficients))
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (old.clock (v (w a))))
    (keep : p.KeepsAddedAt S (u ∘ w) (old.clock ∘ v ∘ w))
    (new : Move.ScheduledPreparedMove (.affine D.b c' L') D.slots D.anchors) :
    g.ReplayAt (E.chain.move (.affine E.b c L) old).endpoint u v := by
  have base : ∀ i, c' (p.ordinary i) = c i := fun i => (lift.1 i).2
  refine p.replayAt_move old new p.ordinary base g hv hw ins prior keep
    ⟨HEq.rfl, HEq.rfl, ⟨prior.2.1.1, ?_⟩, rfl⟩
    (Or.inr (Or.inl ⟨c, L, c', L', rfl, rfl, lift⟩)) (p.project_affine lift) ?_ ?_
  · intro j added
    exact (lift.2.2 j added).1.symm.trans (prior.2.1.2 j added)
  · intro a
    rw [affine_point new, affine_point old]
    change p.project (affinePacketInput D.k c' D.b L'.symm (D.anchors.point (new.clock a))) = _
    rw [p.project_affine lift.inverse, hit]
  · intro a i j eq small
    obtain rfl : i = j := Fin.ext eq
    rw [affine_point new]
    exact (affinePacketInput_ordinary (k := D.k) c' D.b L'.symm (D.anchors.point (new.clock a)) i).trans
      (lift.inverse.fixed (packetOrdinaryInput (D.anchors.point (new.clock a))) i (prior.2.1.fresh small))

#print axioms project_affine
#print axioms replayAt_affine_pair

end Hilbert16.CleanRoom.ScheduledPreparedRetention
