import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonCongr
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMaps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTwoMaps
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.Square
/-! # The finite loss at one matched solve -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}

namespace ScheduledSolvedPair

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (S : ScheduledSolvedPair R used)

/-- The old field is evaluated at the shifted argument using two
additional derivative orders. The numerical loss is chosen before
the actual receiving chart or its monomial expressions.
Source: `05-elimination.tex:264–281,307–332,490–556`. -/
def budget (B : ℕ → ℕ) (requested : ℕ) :=
  requested + 5 + (Finset.range (requested + 1)).sup (fun j => B (j + 2))

theorem selected_input (x : Space (NW+KW)) :
    R.input (realOrdinaryGraphInput x (S.before.branch.value (S.after.input x))) =
      (S.before.scalarMap 0).map (S.after.input x) := by
  let τ : Fin KU → Fin KW := R.free
  have eq : R.input = select (passiveSigma S.ord q) τ := by
    have same : (R.ordinary : Fin (NU+q) → Fin (NW+q)) = passiveSigma S.ord q := funext S.keep
    unfold ScheduledReplayPair.input
    rw [same]
    rfl
  rw [eq]
  exact select_graphInput S.ord τ x (S.before.branch.value (select S.ord τ x))

set_option maxHeartbeats 800000 in
theorem transfer {B : ℕ → ℕ} {requested j a : ℕ}
    (ops : R.Operands B (budget B requested) used) (le : j + a ≤ requested)
    {fW : Space ((NW+q)+KW) → ℝ} {fU : Space ((NU+q)+KU) → ℝ}
    {gW : Space (NW+KW) → ℝ} {gU : Space (NU+KU) → ℝ}
    (readW : ∀ x ∈ S.result.field.core.realDomain, gW x = fW ((S.lifted.scalarMap 0).map x))
    (readU : ∀ x ∈ S.old.field.core.realDomain, gU x = fU ((S.before.scalarMap 0).map x))
    (bound : ∀ l t : ℕ, l + t ≤ budget B requested →
      HW.endpoint.Compares R.width l t fW (fU ∘ R.input) ∧
      HW.endpoint.Grows R.width l (B l) (fU ∘ R.input)) :
    S.result.Compares R.width j a gW (gU ∘ S.after.input) ∧
    S.result.Grows R.width j (B j) (gU ∘ S.after.input) := by
  let u := (S.lifted.scalarMap 0).map
  let v (x : Space (NW+KW)) := realOrdinaryGraphInput x (S.before.branch.value (S.after.input x))
  have cap : requested + 5 + B (j+2) ≤ budget B requested :=
    Nat.add_le_add_left (Finset.le_sup (f := fun i => B (i+2)) (Finset.mem_range.mpr (by omega))) _
  have maps := ScheduledRoots.maps R S.before S.lifted S.ord S.keep S.next S.strict S.clock
  have small := ScheduledRoots.input_error S.names ops (order := 0) (target := 3)
    (by omega) S.before S.lifted S.ord S.keep S.next S.strict S.clock
  have diff := ScheduledRoots.input_error S.names ops (order := j + 1) (target := a + B (j+2))
    (by omega) S.before S.lifted S.ord S.keep S.next S.strict S.clock
  obtain ⟨cmp, growth⟩ := maps.compare (order := j) (target := a) (loss := B (j+2)) small diff
    (bound j a (by omega)).1 (bound (j+2) 0 (by omega)).2 (bound j a (by omega)).2
  have sameW : ∀ᶠ x in S.result.sourceFilter, fW ∘ u =ᶠ[𝓝 x] gW := by
    filter_upwards [S.after.uncut.source_inside] with x hx
    filter_upwards [S.result.field.core.realDomain_open.mem_nhds hx] with y hy
    exact (readW y hy).symm
  have sameU : ∀ᶠ x in S.result.sourceFilter, (fU ∘ R.input) ∘ v =ᶠ[𝓝 x] gU ∘ S.after.input := by
    have on := (S.after.maps.tendsto_source S.after.strict).eventually S.after.center.source_inside
    filter_upwards [on] with x hx
    filter_upwards [(S.old.field.core.realDomain_open.preimage S.after.input.continuous).mem_nhds hx] with y hy
    exact (congrArg fU (S.selected_input y)).trans (readU _ hy).symm
  exact ⟨cmp.congr S.after.uncut R.positive (sameW.and sameU),
    growth.congr S.after.uncut R.positive sameU⟩

#print axioms selected_input
#print axioms transfer

end ScheduledSolvedPair
end Hilbert16.CleanRoom.Route
