import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReachRetestedSolve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.RealPacketContraction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The prescribed matching through a regular solve -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {x : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU x)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW x)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}
  {R S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention R S)
  {u v w : ℕ → ℕ}

private theorem replayAt_split_solve (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
    (laws : Route.ScheduledPreparedRouteLaws source)
    (idx : Fin q → Fin (dU+1)) (regular : Stage.Regular YU idx)
    (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regular) YU BU)
    (hv : StrictMono v) (hw : StrictMono w) (ins : p.sameInsertion g)
    (paired : p.Chronological (old.clock ∘ (v ∘ w)) (fun _ _ h => h.zeroCoefficients))
    (keep : p.KeepsAddedAt S (u ∘ w) (old.clock ∘ v ∘ w)) :
    g.ReplayAt (HU.implicit idx HU.solverReady regular old).endpoint u v := by
  obtain ⟨reg, new, out, next, whole⟩ :=
    p.reach_retested_solve_chronological_in_room laws idx regular old (hv.comp hw) paired
  refine out.replayAt_of_chronological g (w := w ∘ new.clock) (hw.comp new.strict)
    (ins.change next) whole ⟨⟨keep.1.1, fun t h fixed => keep.1.2 (new.clock ∘ t) h fixed⟩, ?_⟩
  intro a
  refine ⟨(keep.2 (new.clock a)).1, ?_, ?_⟩
  · intro i j eq fresh
    change Fin NW at i
    change i.val < NW - NU at fresh
    have added : i.val < NW + q - (NU + q) := by omega
    change new.regime.point a (Fin.castAdd KW i) = _
    erw [new.regime_point, eraseGraphState, Fin.append_left]
    exact (keep.2 (new.clock a)).2.1 (Fin.castAdd q i) j eq added
  · intro i j eq fresh
    change Fin KW at i
    have same : out.free = p.free := eq_of_heq next.2.1
    have added : i ∉ range p.free := same ▸ fresh
    change new.regime.point a (Fin.natAdd NW i) = _
    erw [new.regime_point, eraseGraphState, Fin.append_right]
    exact (keep.2 (new.clock a)).2.2 i j eq added

/-- All additional independent parameters precede the old ordinary
block. The last unknowns have exactly the old limiting values, so the
same equations give a regular solve and leave the inserted samples
unchanged. Source: `04-calculus.tex:197–241,943–953,1121–1135`. -/
theorem replayAt_solve (laws : Route.ScheduledPreparedRouteLaws source)
    (idx : Fin q → Fin (dU+1)) (regular : Stage.Regular YU idx)
    (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regular) YU BU)
    (hv : StrictMono v) (prior : g.ReplayAt HU.endpoint u (old.clock ∘ v)) :
    g.ReplayAt (HU.implicit idx HU.solverReady regular old).endpoint u v := by
  obtain ⟨⟨Tag, M, K, L, d, G, z, Y, B, free, H⟩, p, w, hw, ins, paired, _, keep⟩ := prior
  have dimension : NU + q ≤ L := by
    let embedding : Fin (NU + q) ↪ Fin L := p.ordinary
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embedding
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, L = l + q := ⟨L - q, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Space l, z = Fin.append c x := by
    refine ⟨fun i => z (Fin.castAdd q i), ?_⟩
    funext j
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right i =>
      have last : p.ordinary (Fin.natAdd NU i) = Fin.natAdd l i := by
        apply Fin.ext
        have atIndex : (p.ordinary (Fin.natAdd NU i)).val =
            (l + q - (NU + q)) + (Fin.natAdd NU i).val := paired.2.1.1 _
        simp only [Fin.val_natAdd] at atIndex ⊢
        omega
      have base : z (p.ordinary (Fin.natAdd NU i)) = Fin.append bU x (Fin.natAdd NU i) := p.base _
      rw [last, Fin.append_right] at base
      rw [Fin.append_right]
      exact base
  exact replayAt_split_solve g (HU := HU) (HW := H) p laws idx regular old hv hw ins paired keep

#print axioms replayAt_solve

end Hilbert16.CleanRoom.ScheduledPreparedRetention
