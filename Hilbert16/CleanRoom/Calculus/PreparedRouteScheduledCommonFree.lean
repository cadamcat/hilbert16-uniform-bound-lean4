import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Agreement of the selected free scales on a common initial test -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- Two calculations at the same initial test can have made
different corrections of inserted free coordinates. Those
differences tend to zero in absolute value at aligned indices.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:120–155,836–849`. -/
theorem scheduled_free_difference (start : D.chain.initial = E.chain.initial)
    {s : ℕ → ℕ} (strict : StrictMono s) (clock : D.chain.index = E.chain.index ∘ s)
    (i : Fin D.k) (j : Fin E.k) (eq : i.val = j.val) :
    Tendsto (fun a => E.anchors.point (s a) (Fin.natAdd E.n j) -
      D.anchors.point a (Fin.natAdd D.n i)) atTop (𝓝 0) := by
  obtain ⟨t, _, alignment⟩ := D.chain.index_through_initial
  have count : D.chain.initial.k = D.k := D.chain.initial_signature.2.1
  let l : Fin D.chain.initial.k := ⟨i.val, by rw [count]; exact i.isLt⟩
  have left := D.chain.free_limit_at_initial strictMono_id (u := t) alignment i l rfl
  have right := E.chain.free_limit_at_initial strict (u := t)
    (by rw [← clock, alignment, start]) j
  rw [← start] at right
  have diff := left.sub (right l eq.symm)
  rw [sub_zero] at diff
  refine diff.congr fun a => ?_
  dsimp only [id_eq]
  exact sub_sub_sub_cancel_left _ _ _


#print axioms scheduled_free_difference

end Hilbert16.CleanRoom.Route
