import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
/-! # The corresponding coordinates of matching independent charts -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

def scheduledCast {a b : ℕ} (h : a = b) : Fin a ↪o Fin b where
  toEmbedding := (finCongr h).toEmbedding
  map_rel_iff' := Iff.rfl

/-- Two independent positions after the same added rows, before
any later ordinary changes. Their physical anchors need not agree.
Source: `05-elimination.tex:103–155,233–239,836–849`. -/
structure ScheduledSameChart (E D : ScheduledPreparedEndpoint source) : Prop where
  initial : D.chain.initial = E.chain.initial
  size : E.n = D.n

namespace ScheduledSameChart

variable (U : ScheduledSameChart E D)

include U in
theorem count : E.k = D.k := E.chain.initial_signature.2.1.symm.trans
  ((congrArg ScheduledPreparedEndpoint.k U.initial.symm).trans D.chain.initial_signature.2.1)

include U in
theorem scales : E.m = D.m := E.chain.initial_signature.1.symm.trans
  ((congrArg ScheduledPreparedEndpoint.m U.initial.symm).trans D.chain.initial_signature.1)

include U in
theorem frozen (i : Fin k) : scheduledCast U.count (E.oldFree i) = D.oldFree i := by
  have shape := D.chain.initial_signature
  rw [U.initial] at shape
  have legacy : HEq E.oldFree D.oldFree := E.chain.initial_signature.2.2.2.symm.trans shape.2.2.2
  suffices lemma₀ : ∀ {a b : ℕ} (h : a = b) (p : Fin k ↪o Fin a) (q : Fin k ↪o Fin b),
      HEq p q → scheduledCast h (p i) = q i from lemma₀ U.count _ _ legacy
  intro a b h p q same
  subst b
  rw [eq_of_heq same]
  rfl

def reverse : ScheduledSameChart D E := ⟨U.initial.symm, U.size.symm⟩

def input := select (scheduledCast U.size) (scheduledCast U.count)

def position := selectIndex (scheduledCast U.size) (scheduledCast U.count)

theorem ordinary (x : Space (D.n+D.k)) (i : Fin E.n) (j : Fin D.n) (eq : i.val = j.val) :
    U.input x (Fin.castAdd E.k i) = x (Fin.castAdd D.k j) := by
  rw [input, select_ordinary, show scheduledCast U.size i = j from Fin.ext eq]

theorem free (x : Space (D.n+D.k)) (i : Fin E.k) (j : Fin D.k) (eq : i.val = j.val) :
    U.input x (Fin.natAdd E.n i) = x (Fin.natAdd D.n j) := by
  rw [input, select_free, show scheduledCast U.count i = j from Fin.ext eq]

theorem same {i : Fin (E.n+E.k)} {j : Fin (D.n+D.k)} (h : ScheduledSameInput E D i j) :
    U.position i = j := by
  rcases h with ⟨i,j,e,rfl,rfl⟩ | ⟨i,j,e,rfl,rfl⟩
  · rw [position, selectIndex, Fin.addCases_left]
    exact congrArg (Fin.castAdd D.k) (Fin.ext e)
  · rw [position, selectIndex, Fin.addCases_right]
    exact congrArg (Fin.natAdd D.n) (Fin.ext e)

theorem recover (x : Space (E.n+E.k)) : U.input (U.reverse.input x) = x := by
  funext i
  induction i using Fin.addCases with
  | left i => exact (U.ordinary _ i (scheduledCast U.size i) rfl).trans (U.reverse.ordinary _ _ _ rfl)
  | right j => exact (U.free _ j (scheduledCast U.count j) rfl).trans (U.reverse.free _ _ _ rfl)

theorem moves {s : ℕ → ℕ} (hs : StrictMono s)
    (points : ∀ a, U.input (D.anchors.point a) = E.anchors.point (s a)) :
    Tendsto U.input D.sourceFilter E.sourceFilter := by
  have sends : D.SendsBalls E U.input s := by
    intro ε pos
    refine ⟨ε, pos, Eventually.of_forall fun a x hx => ?_⟩
    refine ⟨mem_ball.mpr ?_, fun i => ?_⟩
    · rw [← points]
      exact (dist_pi_lt_iff pos).mpr fun j =>
        (dist_le_pi_dist x (D.anchors.point a) (U.position j)).trans_lt (mem_ball.mp hx.1)
    · rw [← points, input, select_free, select_free, U.frozen]
      exact hx.2 i
  exact sends.tendsto_source hs

end ScheduledSameChart

#print axioms ScheduledSameChart.count
#print axioms ScheduledSameChart.scales
#print axioms ScheduledSameChart.frozen
#print axioms ScheduledSameChart.ordinary
#print axioms ScheduledSameChart.free
#print axioms ScheduledSameChart.same
#print axioms ScheduledSameChart.recover
#print axioms ScheduledSameChart.moves

end Hilbert16.CleanRoom.Route
