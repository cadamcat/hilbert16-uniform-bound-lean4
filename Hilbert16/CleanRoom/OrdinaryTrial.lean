import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryGraphMove
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryPaired
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The real equation estimate at ordinary graph inputs

Restrict the comparison of the defining fields to a continuation
fixing the free inputs. The lifted equations vanish at these
points. Their projections give trial points in the old equation,
and erasing the trial unknown gives points in its source room.
Source: `04-calculus.tex:675–687,943–953,1068–1105`,
`05-elimination.tex:319–332,439–493,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W Z U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier W} {p : CommonInputs U W R.mode.fresh}

theorem LiftRequest.OrdinaryComparison.residual {l : ℕ}
    {f : Space (U.n + U.k) → Space l} {g : Space (W.n + W.k) → Space l}
    (cmp : R.OrdinaryComparison p accuracy f g)
    {tail : W.Earlier Z} (fixed : tail.fixedFree)
    (zero : ∀ᶠ i in atTop, g (W.inputAt Z tail (Z.anchors.point i)) = 0) :
    ∃ K : ℝ, ∀ᶠ i in atTop,
      ‖f (p.project (W.inputAt Z tail (Z.anchors.point i)))‖ ≤
        K * R.currentPower (h.trans tail) i ^ accuracy := by
  obtain ⟨_, d, K, hd, _, bound⟩ := cmp
  have large := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  refine ⟨K, ?_⟩
  filter_upwards [large.eventually bound, zero,
    tail.tracks_anchors.2.1.eventually (ball_mem_nhds _ hd)] with i hi hz ho
  have error := (hi _ ho (fixed i)).2.2.2.2
  rw [hz, zero_sub, norm_neg] at error
  rw [LiftRequest.currentPower, Endpoint.inputAt_trans h tail, Function.comp_apply]
  exact error

namespace Stage.Solution

variable {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
  {V : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady V} {reg : Stage.Regular V idx}
  (S : Stage.Solution V idx ready reg)

theorem ordinary_erased {x : ℕ → Space ((N + q) + K)} {s : ℕ → ℕ}
    {B : PacketRegimeWitness (V 0).core}
    (track : Tracks B.point (Fin.append c u) x s)
    (inside : ∀ᶠ i in atTop, x i ∈ (V 0).core.realDomain) :
    ∀ᶠ i in atTop, eraseGraphState (x i) ∈ (S.scalar 0).core.realDomain := by
  obtain ⟨r, hr, room⟩ := S.room_near B 1
  filter_upwards [track.1.eventually room, track.near hr, track.2.2 1 one_pos,
    inside] with i hi hn hf hd
  refine hi _ hd (hn _ ?_).1 (fun j => (hf j).le)
  simpa only [dist_self] using half_pos hr

#print axioms ordinary_erased

end Stage.Solution

#print axioms LiftRequest.OrdinaryComparison.residual

end Hilbert16.CleanRoom
