import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCalibrated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFreshRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The inserted promotion coordinate after calibration -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCalibratedInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {q : ScheduledPreparedPosition source (E.n+E.k)}
  {i : Fin (q.before.d+1)} {change : q.before.Correction}
  {g : ScheduledPreparedRetention change.result D} {comp : Fin (q.before.d+1) → Prop}
  {t s : ℕ → ℕ} (same : g.SameStage t comp) (pass : g.Passive)
  (uncut : q.before.NoCut) (refined : D.NoCut)
  {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (A₀ : ScheduledCalibratedInput D (g.slot i) ν r)

open ScheduledComparedLift

theorem retained_direction (η : Fin (q.before.n+q.before.k)) (j : Fin (q.before.n+q.before.k)) :
    A₀.direction (g.position η) (row (original (C := change) (w := i) same pass uncut refined A₀) j) =
      (Pi.single η 1 : Space (q.before.n+q.before.k)) j := by
  let ξ := g.position η
  let X := original (C := change) (w := i) same pass uncut refined A₀
  have eq := congrFun (A₀.selected_direction ξ) (g.position j)
  have single : (Pi.single ξ 1 : Space (D.n+D.k)) (g.position j) = (Pi.single η 1 : Space (q.before.n+q.before.k)) j := by
    by_cases h : j = η
    · subst j
      simp only [ξ, Pi.single_eq_same]
    · have off : g.position j ≠ ξ := fun e => h (g.position_injective e)
      rw [Pi.single_eq_of_ne off, Pi.single_eq_of_ne h]
  replace eq := eq.trans single
  induction j using Fin.addCases with
  | left v =>
    erw [ScheduledPreparedRetention.position, Fin.addCases_left, select_ordinary] at eq
    have idx : shifted X v = A₀.openInput.indexEquiv (g.ordinary v) := by
      apply Fin.ext
      erw [A₀.openInput.index_same, pass.1 v]
      change 0 + (D.n - q.before.n) + v.val = D.n - q.before.n + v.val
      rw [Nat.zero_add]
    change A₀.direction ξ (row X (Fin.castAdd q.before.k v)) = _
    rw [row, selectIndex, Fin.addCases_left, idx]
    exact eq
  | right v =>
    erw [ScheduledPreparedRetention.position, Fin.addCases_right, select_free] at eq
    rw [row, selectIndex, Fin.addCases_right]
    exact eq

#print axioms retained_direction

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
