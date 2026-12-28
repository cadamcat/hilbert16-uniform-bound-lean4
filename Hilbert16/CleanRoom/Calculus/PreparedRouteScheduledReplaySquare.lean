import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRegular
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedSpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Replaying the selected regular square on an arbitrary receiving chart -/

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


namespace ScheduledCanReplay

open ScheduledSolvedPair

variable (used : ∀ l : ℕ, Set (Space l))
  (laws : ScheduledPreparedRouteLaws source) (idx : Fin q → Fin (dU+1)) (regular : Stage.Regular YU idx)
  (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regular) YU BU)

include laws in
private theorem solve_split (R : ScheduledReplayPair HU.endpoint HW.endpoint)
    {extra requested : ℕ} {B : ℕ → ℕ} (t : ℕ → ℕ) (ht : StrictMono t)
    (tick : R.clock = old.clock ∘ t)
    (ready : R.Ready extra B (budget B requested) (used MU)) :
    ∃ (W : ScheduledPreparedEndpoint source)
      (S : ScheduledReplayPair (HU.implicit idx HU.solverReady regular old).endpoint W),
      Nonempty (S.Ready extra B requested (used MU)) ∧
      Nonempty (ScheduledReplaySpan R S extra B (budget B requested) requested (old.scalarMap 0).map t) := by
  have size : NW + q = extra + (NU + q) := ready.size
  let σ : Fin NU ↪ Fin NW :=
    ⟨fun i => ⟨extra + i.val, by omega⟩, fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have keep (i : Fin (NU+q)) : R.ordinary i = passiveSigma σ q i := by
    apply Fin.ext
    refine (ready.shift i).trans ?_
    induction i using Fin.addCases with
    | left j => simp only [passiveSigma, Fin.addCases_left, Fin.val_castAdd]; rfl
    | right j =>
      simp only [passiveSigma, Fin.addCases_right, Fin.val_natAdd]
      omega
  have selected (y : Space NW) (z : Space q) :
      coordinateSelector (𝕜 := ℝ) R.ordinary (Fin.append y z) = Fin.append (y ∘ σ) z := by
    funext j
    change Fin (NU+q) at j
    change Fin.append y z (R.ordinary j) = _
    erw [keep j]
    induction j using Fin.addCases with
    | left i => simp only [passiveSigma, Fin.addCases_left, Fin.append_left, Function.comp_apply]
    | right i => simp only [passiveSigma, Fin.addCases_right, Fin.append_right]
  obtain ⟨reg, ⟨new⟩⟩ := ready.names.solve laws ready.bounds
    (by unfold budget; omega) idx regular σ selected
  let S : ScheduledSolvedPair R (used MU) :=
    ⟨ready.names, idx, regular, old, reg, new, σ, keep, t, ht, tick⟩
  exact ⟨S.result, S.after, ⟨S.ready_after laws.formation ready⟩, ⟨S.span ready⟩⟩

include laws in
/-- The receiving base splits off the same limiting unknowns in
the final positions. The regularity test and the graph comparison
therefore apply to the actual selected square.
Source: `05-elimination.tex:264–281,319–337`. -/
theorem solve :
    ScheduledCanReplay HU.endpoint (HU.implicit idx HU.solverReady regular old).endpoint
      (old.scalarMap 0).map old.clock used := by
  intro B requested
  refine ⟨budget B requested, ?_⟩
  rintro ⟨Tag, M, K, L, d, G, z, Y, C, free, H⟩ R extra t ht tick ready
  have dimension : L = extra + (NU + q) := ready.size
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, L = l + q := ⟨L - q, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Space l, z = Fin.append c u := by
    refine ⟨fun i => z (Fin.castAdd q i), ?_⟩
    funext j
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right i =>
      have last : R.ordinary (Fin.natAdd NU i) = Fin.natAdd l i := by
        apply Fin.ext
        refine (ready.shift _).trans ?_
        simp only [Fin.val_natAdd]
        omega
      have base : z (R.ordinary (Fin.natAdd NU i)) = Fin.append bU u (Fin.natAdd NU i) := R.base _
      rw [last, Fin.append_right] at base
      rw [Fin.append_right]
      exact base
  exact solve_split (HU := HU) (HW := H) used laws idx regular old R t ht tick ready

#print axioms solve

end ScheduledCanReplay
end Hilbert16.CleanRoom.Route
