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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirectBoth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Fresh directions after independent calibration -/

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

theorem unit_direction (ξ : Fin (D.n+D.k)) : ‖A₀.direction ξ‖ ≤ 1 := by
  simp [direction, Pi.norm_single]

/-- At the comparison input, the new thickness or promotion
parameter changes none of the rows of the earlier calculation.
Source: `05-elimination.tex:333–345,750–767,818–834`. -/
theorem fresh_rows {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range g.position)
    (j : Fin (q.before.n+q.before.k)) :
    A₀.direction ξ (row (original (C := change) (w := i) same pass uncut refined A₀) j) = 0 := by
  let X := original (C := change) (w := i) same pass uncut refined A₀
  have eq := congrFun (A₀.selected_direction ξ) (g.position j)
  rw [Pi.single_eq_of_ne (show g.position j ≠ ξ from fun h => fresh ⟨j, h⟩)] at eq
  induction j using Fin.addCases with
  | left v =>
    erw [ScheduledPreparedRetention.position, Fin.addCases_left, select_ordinary] at eq
    have idx : shifted X v = A₀.openInput.indexEquiv (g.ordinary v) := by
      apply Fin.ext
      erw [A₀.openInput.index_same, pass.1 v]
      change 0 + (D.n - q.before.n) + v.val = D.n - q.before.n + v.val
      rw [Nat.zero_add]
    change A₀.direction ξ (row X (Fin.castAdd q.before.k v)) = 0
    rw [row, selectIndex, Fin.addCases_left, idx]
    exact eq
  | right v =>
    erw [ScheduledPreparedRetention.position, Fin.addCases_right, select_free] at eq
    rw [row, selectIndex, Fin.addCases_right]
    exact eq

#print axioms unit_direction
#print axioms fresh_rows

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
