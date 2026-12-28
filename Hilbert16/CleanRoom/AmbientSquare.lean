import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ConditionedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PhysicalCorrection
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The square error at the ambient reference point

Taking the physical slots and the unchanged exogenous slots is a
coordinate projection. On the common clock the projected reference
is precisely the target for the quantitative inverse.
Source: `05-elimination.tex:84–98,334–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E} (M : Layout V e' r')
  {time : ℕ → ℕ} {ρ : ℕ → ℝ}

def reference_extra (time : ℕ → ℕ) (i : ℕ) : Space e' :=
  fun l => R.ambientHit (time i) (M.exogenous l)

theorem target_read (hits : C.Hits) (retain : V.retention = R.retention)
    (clock : V.clock = R.clock) (tends : Tendsto time atTop atTop)
    (aligned : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i)) :
    ∀ᶠ i in atTop, ∀ j, M.targetPoint (R.reference_extra M time) i j =
      R.ambientHit (time i) (M.squarePosition j) := by
  filter_upwards [tends.eventually (R.project_ambient_hit hits)] with i hi j
  induction j using Fin.addCases with
  | left j =>
    rw [Layout.targetPoint, Fin.append_left, Layout.squarePosition, Fin.addCases_left,
      Segment.index, clock, aligned, ← hi, retain]
    change R.retention.project (R.ambientHit (time i)) (Fin.castAdd X.k j) = _
    rw [Retention.project, Fin.append_left]
  | right j =>
    rw [Layout.targetPoint, Fin.append_right, Layout.squarePosition, Fin.addCases_right]
    rfl

theorem square_error (hits : C.Hits) (retain : V.retention = R.retention)
    (clock : V.clock = R.clock) (tends : Tendsto time atTop atTop)
    (aligned : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i)
    (move : PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time) ρ pw) :
    PowerMove (fun i => M.square i (M.anchor i)) (M.targetPoint (R.reference_extra M time)) ρ pw := by
  intro c hc
  filter_upwards [R.target_read M hits retain clock tends aligned, center, move c hc]
    with i hi he close
  have inside : M.anchor i ∈ M.domain i := by
    change M.assemble i (M.anchor i) ∈ E.field.core.realDomain
    rw [he]
    exact E.anchors.admissible _
  refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun j => ?_) close
  rw [hi, M.square_read _ _ inside, he]
  exact dist_le_pi_dist _ _ (M.squarePosition j)

#print axioms reference_extra
#print axioms target_read
#print axioms square_error

end Hilbert16.CleanRoom.LiftRequest
