import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCenterLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Selecting the independent arguments of the solved center chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledTransverseInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
  {c : Space N} {u : Space 1}
  {Y : Fin (d+1) → RealPacketField Tag G (N+1) (Fin.append c u)}
  {C : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y C}
  {w : Fin (d+1)} {idx : Fin 1 → Fin (d+1)} {reg : Stage.Regular Y idx}
  {extra : ℕ} (X : ScheduledTransverseInput H.endpoint D w extra)
  (step : ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y C)

include X in
theorem size_one : D.n = extra + N + 1 := by
  have eq : D.n = extra + (N+1) := X.size
  omega

def selectOrd : Fin N ↪ Fin D.n :=
  ⟨fun i => ⟨extra + i.val, by rw [X.size_one]; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem erase (x) (hx : x ∈ D.field.core.realDomain) :
    eraseGraphState (n := N) (q := 1) (k := K) (X.input x) = select X.selectOrd X.free x := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    refine Eq.trans ?_ (select_ordinary X.selectOrd X.free x i).symm
    refine (Fin.append_left (fun j : Fin N => X.input x (Fin.castAdd K (Fin.castAdd 1 j)))
      (fun j : Fin K => X.input x (Fin.natAdd (N+1) j)) i).trans ?_
    exact X.ordinary x hx (Fin.castAdd 1 i) (X.selectOrd i) (Nat.succ_lt_succ i.isLt) rfl
  | right i =>
    refine Eq.trans ?_ (select_free X.selectOrd X.free x i).symm
    refine (Fin.append_right (fun j : Fin N => X.input x (Fin.castAdd K (Fin.castAdd 1 j)))
      (fun j : Fin K => X.input x (Fin.natAdd (N+1) j)) i).trans ?_
    exact X.free_input x hx i

theorem erase_zero (x) (hx : transverseCenter (Fin.castAdd D.k X.axis) x ∈ D.field.core.realDomain) :
    eraseGraphState (n := N) (q := 1) (k := K) (X.zeroInput x) = select X.selectOrd X.free x := by
  refine (X.erase _ hx).trans ?_
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [select_ordinary, select_ordinary]
    refine Function.update_of_ne ?_ _ _
    have last := X.last
    have size := X.size_one
    have eq : (X.selectOrd i).val = extra + i.val := rfl
    simp only [Ne, Fin.ext_iff, Fin.val_castAdd]
    omega
  | right i =>
    rw [select_free, select_free]
    refine Function.update_of_ne ?_ _ _
    simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    omega

/-- The selected coordinates stay in the solved chart's ordinary
room on the factored clock, including when a reference change
moved some of the inserted free coordinates.
Source: `05-elimination.tex:233–245,254–269,387–400`. -/
theorem sends_solved {s : ℕ → ℕ} (clock : X.clock = step.clock ∘ s) :
    D.SendsBalls (H.implicit _ H.solverReady reg step).endpoint (select X.selectOrd X.free) s := by
  intro ε pos
  obtain ⟨δ, hδ, ball⟩ := X.maps ε pos
  obtain ⟨r, hr, room⟩ := X.uncut.sourceBall
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  filter_upwards [room, ball] with a on test x hx
  have old := test (ScheduledPreparedEndpoint.sourceBall_mono (min_le_left _ _) a hx)
  rw [clock] at old
  have inside := on (ScheduledPreparedEndpoint.sourceBall_mono (min_le_right _ _) a hx)
  rw [← X.erase x inside]
  change eraseGraphState (n := N) (q := 1) (k := K) (X.input x) ∈
    Metric.ball (step.regime.point (s a)) ε ∩ frozenSlice free step.regime.point (s a)
  rw [step.regime_point]
  refine ⟨mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_), fun j => ?_⟩
  · intro l
    induction l using Fin.addCases with
    | left i =>
      simp only [eraseGraphState, Fin.append_left]
      exact (dist_le_pi_dist (X.input x) (C.point (step.clock (s a))) _).trans_lt (mem_ball.mp old.1)
    | right i =>
      simp only [eraseGraphState, Fin.append_right]
      exact (dist_le_pi_dist (X.input x) (C.point (step.clock (s a))) _).trans_lt (mem_ball.mp old.1)
  · rw [step.regime_point]
    simp only [eraseGraphState, Fin.append_right]
    exact old.2 j

#print axioms size_one
#print axioms erase
#print axioms erase_zero
#print axioms sends_solved

end Hilbert16.CleanRoom.Route.ScheduledTransverseInput
