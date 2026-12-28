import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The calibrated reference and lower output discrepancies -/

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

def trial (a : ℕ) := R.complete.map (R.pair.comparisonPoint a)

def trialWidth (a : ℕ) := monomialValue R.result.field R.pair.width (R.pair.comparisonPoint a)

def reference (a : ℕ) := D.anchors.point (R.clock a)

/-- The discrepancy between the lower hit and the calibrated
reference, with the transverse coordinate omitted. Earlier free
positions are measured along with ordinary positions.
Source: `05-elimination.tex:387–400,847–861`. -/
def ReferenceError (a : ℕ) (ε : ℝ) : Prop :=
  ∀ j, retainedRow p j →
    |p.input (E.anchors.point (R.pair.clock a)) j - R.reference a (row X j)| ≤ ε

theorem trial_near : D.NearSamples R.clock R.trial :=
  R.sends.map_near R.pair.comparison_near strictMono_id

theorem trial_retained (member : p ∈ E.path) :
    ∀ᶠ a in atTop, ∀ j, retainedRow p j →
      |R.trial a (row X j) - p.input (E.anchors.point (R.pair.clock a)) j| ≤ R.trialWidth a ^ target := by
  filter_upwards [R.pair.comparison_limit.eventually R.jets,
    R.pair.comparison_limit.eventually (R.free_germ member)] with a jets free j ok
  have pos : 0 < R.trialWidth a := Real.exp_pos _
  rw [← R.pair.comparison_selected a]
  induction j using Fin.addCases with
  | left i =>
    have h := jets i (shifted X i) (ok i rfl) rfl 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [row, selectIndex, Fin.addCases_left]
    exact h
  | right i =>
    rw [row, selectIndex, Fin.addCases_right, trial, free.self_of_nhds i, sub_self, abs_zero]
    exact pow_nonneg pos.le _

theorem trial_extra (i : Fin D.n) (lt : i.val < extra) (a : ℕ) :
    R.trial a (Fin.castAdd D.k i) = R.reference a (Fin.castAdd D.k i) := by
  let l : Fin R.result.n := ⟨i.val, by rw [R.size]; omega⟩
  have outside : Fin.castAdd R.result.k l ∉ range (selectIndex R.pair.ordinary R.pair.free) := by
    rintro ⟨j, eq⟩
    induction j using Fin.addCases with
    | left j =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_left, Fin.val_castAdd, R.shift, l] at same
      omega
    | right j =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_right, Fin.val_natAdd, Fin.val_castAdd] at same
      omega
  have read := R.extra_coordinates i l rfl lt
  exact (read.1 _).trans ((R.pair.comparison_other _ _ outside).trans (read.2 a))

theorem trial_new_free (member : p ∈ E.path) :
    ∀ᶠ a in atTop, ∀ i : Fin D.k, i ∉ range X.free →
      R.trial a (Fin.natAdd D.n i) = R.reference a (Fin.natAdd D.n i) := by
  have count := (scheduled_suffix_free member).1
  filter_upwards [R.pair.comparison_limit.eventually R.pair.uncut.source_inside] with a on i fresh
  have outside : Fin.natAdd R.result.n (R.complete.oldFree i) ∉
      range (selectIndex R.pair.ordinary R.pair.free) := by
    rintro ⟨j, eq⟩
    induction j using Fin.addCases with
    | left j =>
      have same := congrArg Fin.val eq
      simp only [selectIndex, Fin.addCases_left, Fin.val_castAdd, Fin.val_natAdd] at same
      omega
    | right j =>
      let l := Fin.cast count j
      simp only [selectIndex, Fin.addCases_right, R.matched count j l rfl] at eq
      exact fresh ⟨l, R.complete.oldFree.injective (Fin.natAdd_injective _ _ eq)⟩
  exact (R.complete.free_input _ on i).trans
    ((R.pair.comparison_other _ _ outside).trans (R.free_sample a i))

#print axioms trial_near
#print axioms trial_retained
#print axioms trial_extra
#print axioms trial_new_free

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
