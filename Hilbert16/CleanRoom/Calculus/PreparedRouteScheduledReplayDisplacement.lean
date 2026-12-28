import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayGap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Complete displacement from the physical reference -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)


theorem reference_near : D.NearSamples R.clock R.reference :=
  fun _ pos => Eventually.of_forall fun _ => ⟨mem_ball_self pos, fun _ => rfl⟩

theorem trial_width :
    ∀ᶠ a in atTop, R.trialWidth a = D.field.monomial ν (R.trial a) :=
  (R.pair.comparison_limit.eventually R.pair.uncut.source_inside).mono fun _ h => R.width _ h

theorem trial_except_axis (member : p ∈ E.path) :
    ∀ᶠ a in atTop, ∀ ε : ℝ, 0 ≤ ε → R.ReferenceError a ε →
      ∀ j, j ≠ Fin.castAdd D.k X.axis →
        |R.trial a j - R.reference a j| ≤ R.trialWidth a ^ target + ε := by
  filter_upwards [R.trial_retained member, R.trial_new_free member] with a on fixed ε nonneg error j ne
  have pos : 0 < R.trialWidth a := Real.exp_pos _
  have bound (l) (ok : retainedRow p l) :
      |R.trial a (row X l) - R.reference a (row X l)| ≤ R.trialWidth a ^ target + ε :=
    (abs_sub_le _ _ _).trans (add_le_add (on l ok) (error l ok))
  induction j using Fin.addCases with
  | left i =>
    by_cases small : i.val < extra
    · rw [R.trial_extra i small, sub_self, abs_zero]
      positivity
    have size := X.size
    have last := X.last
    have nz : i.val ≠ X.axis.val := fun eq => ne (congrArg (Fin.castAdd D.k) (Fin.ext eq))
    let l : Fin p.before.n := ⟨i.val - extra, by omega⟩
    have eq : shifted X l = i := Fin.ext (by change extra + (i.val - extra) = i.val; omega)
    have ok : retainedRow p (Fin.castAdd p.before.k l) := by
      intro j same
      obtain rfl : l = j := Fin.castAdd_inj.mp same
      change i.val - extra + 1 < p.before.n
      omega
    have h := bound _ ok
    rw [row, selectIndex, Fin.addCases_left, eq] at h
    exact h
  | right i =>
    by_cases kept : i ∈ range X.free
    · obtain ⟨l, rfl⟩ := kept
      have ok : retainedRow p (Fin.natAdd p.before.n l) := by
        intro j same
        have h := congrArg Fin.val same
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      have h := bound _ ok
      rw [row, selectIndex, Fin.addCases_right] at h
      exact h
    · rw [fixed i kept, sub_self, abs_zero]
      positivity

/-- At the actual lower samples the entire physical discrepancy
is controlled by the prescribed record error and the replay error
at the current width. The transverse value is recovered by the
calibrated equation on both products.
Source: `05-elimination.tex:383–400,847–861`. -/
theorem trial_displacement (member : p ∈ E.path)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot w) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a)) :
    ∀ᶠ a in atTop, ∀ ε : ℝ, 0 ≤ ε → R.ReferenceError a ε →
      dist (R.trial a) (R.reference a) ≤ R.trialWidth a ^ target + ε := by
  have old : ∀ᶠ a in atTop, R.reference a (Fin.castAdd D.k X.axis) =
      ScheduledRatio.amplitude D ν r (R.reference a) :=
    Eventually.of_forall fun a => (X.coordinate _ (D.anchors.admissible _)).symm.trans (calibrated _)
  have next : ∀ᶠ a in atTop, R.trial a (Fin.castAdd D.k X.axis) =
      ScheduledRatio.amplitude D ν r (R.trial a) :=
    (R.pair.comparison_limit.eventually R.pair.uncut.source_inside).mono fun _ hx =>
      R.transverse_identity _ hx
  have gap := form.graph_gap formation X.uncut positive R.strict R.reference_near R.trial_near _ old next
  filter_upwards [gap, R.trial_except_axis member] with a h test ε nonneg error
  have pos : 0 < R.trialWidth a := Real.exp_pos _
  exact h _ (by positivity) (test ε nonneg error)

#print axioms reference_near
#print axioms trial_width
#print axioms trial_except_axis
#print axioms trial_displacement

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
