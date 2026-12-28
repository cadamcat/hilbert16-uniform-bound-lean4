import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Retained inputs and old scales under a change of reference -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledSameChart

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

private theorem eq_index {a b d : ℕ} (size : a = b) {g : Fin d ↪o Fin a} {h : Fin d ↪o Fin b}
    (eq : HEq g h) (i : Fin d) : (g i).val = (h i).val := by
  subst b
  rw [eq_of_heq eq]

variable (U : ScheduledSameChart E D)
    {J : ScheduledPreparedEndpoint source} {Z : J.Correction}
    {g : ScheduledPreparedRetention Z.result E} {r : ScheduledPreparedRetention J D}

theorem old_inputs (pass : g.Passive) (same : g.sameInsertion r) (x : Space (D.n+D.k)) :
    g.project (U.input x) = r.project x := by
  apply funext (α := Fin (J.n + J.k))
  intro i
  induction i using Fin.addCases with
  | left i =>
    change g.project (U.input x) (Fin.castAdd Z.result.k i) = r.project x (Fin.castAdd J.k i)
    unfold ScheduledPreparedRetention.project
    erw [Fin.append_left, Fin.append_left]
    exact U.ordinary x _ _ ((pass.1 i).trans ((congrArg (· + i.val) same.2.2.2.symm).trans
      (same.2.2.1.1 i).symm))
  | right j =>
    change g.project (U.input x) (Fin.natAdd Z.result.n j) = r.project x (Fin.natAdd J.n j)
    unfold ScheduledPreparedRetention.project
    erw [Fin.append_right, Fin.append_right]
    exact U.free x _ _ (eq_index (d := J.k) U.count same.2.1.symm j)

theorem old_scales (pass : g.Passive) (same : g.sameInsertion r)
    {x : Space (D.n+D.k)} (earlier : g.AtPoint (U.input x)) (here : r.AtPoint x)
    (i : Fin J.m) (e : Fin E.m) (b : Fin D.m)
    (he : e.val = (g.node i).val) (hb : b.val = (g.node i).val) :
    D.field.scale x b = E.field.scale (U.input x) e := by
  have eq : b = r.node i := Fin.ext (hb.trans (eq_index (d := J.m) U.scales same.1.symm i))
  rw [eq, show e = g.node i from Fin.ext he, here.scale]
  exact (congrArg (fun z => J.field.scale z i) (U.old_inputs pass same x).symm).trans (earlier.scale i).symm

theorem inverse_inputs (pass : g.Passive) (same : g.sameInsertion r)
    (x : Space (E.n+E.k)) : r.project (U.reverse.input x) = g.project x :=
  (U.old_inputs pass same _).symm.trans (congrArg g.project (U.recover x))

include U in
theorem correction (Y : D.Correction) : ScheduledSameChart E Y.result :=
  ⟨Y.initial.trans U.initial, U.size⟩

open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

theorem scale_germs (pass : g.Passive) (same : g.sameInsertion r)
    {s t : ℕ → ℕ} {u : Fin (J.d+1) → Prop} {v : Fin (Z.result.d+1) → Prop}
    (xg : g.SameStage s v) (xr : r.SameStage t u) (ok : J.NoCut) (left : E.NoCut) (right : D.NoCut)
    (Y : D.Correction)
    (moves : Tendsto U.input Y.result.sourceFilter E.sourceFilter) :
    ∀ᶠ x in Y.result.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i : Fin J.m, ∀ (e : Fin E.m) (b : Fin D.m),
      e.val = (g.node i).val → b.val = (g.node i).val →
        D.field.scale y b = E.field.scale (U.input y) e := by
  filter_upwards [moves.eventually (g.source_readings xg (Z.uncut ok) left),
    (ScheduledComparedLift.before Y right).eventually (r.source_readings xr ok right)] with x le ri
  filter_upwards [(U.input.continuous.continuousAt (x := x)).eventually le, ri] with y hy ky i e b he hb
  exact U.old_scales pass same hy ky i e b he hb


#print axioms old_inputs
#print axioms old_scales
#print axioms inverse_inputs
#print axioms correction
#print axioms scale_germs

end Hilbert16.CleanRoom.Route.ScheduledSameChart
