import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPairedMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WidthSlots
/-! # Sending the actual final inputs into every preceding ordinary room -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

private theorem sends_append {E D : ScheduledPreparedEndpoint source}
    {f : Space (E.n + E.k) → Space (D.n + D.k)} {s : ℕ → ℕ} {strict : StrictMono s}
    {i : Instruction} (before : ∀ p ∈ D.path, D.SendsBalls p.before p.input p.index)
    (now : E.SendsBalls D f s) :
    ∀ p ∈ ScheduledPreparedPosition.append D D.path i f s strict,
      E.SendsBalls p.before p.input p.index := by
  intro p hp
  rw [ScheduledPreparedPosition.append, List.mem_append] at hp
  rcases hp with earlier | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact (before q hq).comp now strict
  · obtain rfl := List.mem_singleton.mp last
    exact now

private theorem sends_adjust (H : ScheduledPreparedChain source free Y B)
    (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd n (free i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    (H.adjust offset small fixed ok).endpoint.SendsBalls H.endpoint id id := by
  intro ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [small.eventually (ball_mem_nhds _ (half_pos hε))] with a near
  intro x hx
  have point : ok.choose.point a = B.point a + offset a := congrFun ok.choose_spec a
  have close : dist (ok.choose.point a) (B.point a) < ε / 2 := by
    simpa only [point, dist_eq_norm, add_sub_cancel_left, sub_zero, mem_ball] using near
  refine ⟨mem_ball.mpr ((dist_triangle x (ok.choose.point a) (B.point a)).trans_lt
    ((add_lt_add (mem_ball.mp hx.1) close).trans_eq (add_halves ε))), fun i => ?_⟩
  exact (hx.2 i).trans ((congrFun point _).trans (add_eq_left.mpr (fixed a i)))

set_option maxHeartbeats 1400000 in
/-- Each suffix maps a sufficiently small independent ball to a
prescribed ball around that prefix's selected sample. In particular
the unknown removed by a regular solve stays in the ordinary room
of the unsolved system. Reference corrections may move inserted free
inputs. Source: `05-elimination.tex:233–269,387–400,436–443,495–506`. -/
theorem suffix_balls (H : ScheduledPreparedChain source free Y B) (uncut : H.endpoint.NoCut) :
    ∀ p ∈ H.path, H.endpoint.SendsBalls p.before p.input p.index := by
  change ScheduledPreparedPosition.AllSteps H.path Instruction.NoCut at uncut
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | @absorb Tag n d b Y W H f valid read pos ih =>
    let J := H.absorb f valid read pos
    apply sends_append (E := J.endpoint) (D := H.endpoint)
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    exact J.sends_of_limit H uncut id _ read.storedMap.strictMono
      (fun V => V.ordinary_converges) (fun _ _ _ => rfl) (fun a i => congrFun (read.storedMap.exact_hit a) _)
  | @move Tag n l d b c Y W H M step ih =>
    let J := H.move M step
    apply sends_append (E := J.endpoint) (D := H.endpoint)
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    refine J.sends_of_limit H uncut (M.input k) step.clock step.strict ?_ (fun x _ => M.free x) ?_
    · intro V
      exact (M.ordinary_tendsto.comp V.ordinary_converges).congr fun a =>
        (M.ordinary_input_eq (V.point a)).symm
    · intro a i
      change step.along.choose.point a (Fin.natAdd l i) = _
      rw [step.along.choose_spec]
      exact M.free_sample (W.point ∘ step.clock) a i
  | narrow => exact False.elim (ScheduledPreparedPosition.allSteps_append.mp uncut).2
  | @implicit Tag n d q b u Y W H idx ready reg step ih =>
    let J := H.implicit idx ready reg step
    apply sends_append (E := J.endpoint) (D := H.endpoint)
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    refine J.sends_of_limit H uncut (step.scalarMap 0).map step.clock step.strict step.solved_limit
      (fun _ _ _ => Fin.append_right _ _ _) ?_
    intro a i
    rw [step.regime_point]
    exact Fin.append_right (fun z : Fin n => W.point (step.clock a) (Fin.castAdd k (Fin.castAdd q z)))
      (packetFreeInput (W.point (step.clock a))) i
  | adjust H offset small fixed ok ih =>
    exact sends_append (D := H.endpoint) (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
      (H.sends_adjust offset small fixed ok)
  | subsequence H s hs ih =>
    let J := H.subsequence s hs
    apply sends_append (E := J.endpoint) (D := H.endpoint)
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    exact J.sends_of_limit H uncut id s hs (fun V => V.ordinary_converges)
      (fun _ _ _ => rfl) (fun _ _ => rfl)

#print axioms suffix_balls

end Hilbert16.CleanRoom.ScheduledPreparedChain
