import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthScales
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Inserted background functions at two positions of the same initial test -/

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
open private ScheduledRebasedRows.free_of_same_shape from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedGerms

namespace ScheduledRebasedStart

variable {a d l : ℕ} {G : FlagSignature a d} {O : OrdinaryFlag G l} {S : FlagSaturation O}

theorem same_start (start : ScheduledRebasedStart S E) (same : D.chain.initial = E.chain.initial) :
    ScheduledRebasedStart S D := by
  obtain ⟨U, g, C, flag, expr, test, legal, served, init, rows⟩ := start
  exact ⟨U, g, C, flag, expr, test, legal, served, same.trans init, rows⟩

theorem signature_at (start : ScheduledRebasedStart S E) :
    E.m = S.scaleCount ∧ E.k = S.freeCount ∧ HEq E.F S.signature := by
  obtain ⟨U, g, C, flag, expr, test, legal, served, init, rows⟩ := start
  have shape := E.chain.initial_signature
  rw [init] at shape
  exact ⟨shape.1.symm.trans rows.scales, shape.2.1.symm.trans rows.frees,
    shape.2.2.1.symm.trans rows.signature⟩

set_option maxHeartbeats 600000 in
/-- After two different coordinate changes, the fresh dependent
rows are still the same functions of the same passive inputs.
The agreement holds as germs throughout the independent product.
Source: `05-elimination.tex:103–155,233–239,836–849`. -/
theorem common_row (start : ScheduledRebasedStart S E) (same : D.chain.initial = E.chain.initial)
    (old : E.NoCut) (good : D.NoCut)
    (left : Nonempty (E.InitialProjection E.chain.initial (S.ordinaryCount - l)))
    (right : Nonempty (D.InitialProjection D.chain.initial (S.ordinaryCount - l)))
    (size : S.ordinaryCount - l ≤ E.n) (size' : S.ordinaryCount - l ≤ D.n)
    (f : Space (D.n+D.k) → Space (E.n+E.k)) (moves : Tendsto f D.sourceFilter E.sourceFilter)
    (smooth : Continuous f)
    (front : ∀ x (i : Fin E.n) (j : Fin D.n), i.val = j.val → i.val < S.ordinaryCount - l →
      f x (Fin.castAdd E.k i) = x (Fin.castAdd D.k j))
    (i : Fin S.scaleCount) (fresh : i ∉ range S.oldNode) (dep : i ∉ range S.signature.freeNode)
    (e : Fin E.m) (b : Fin D.m) (he : e.val = i.val) (hb : b.val = i.val) :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
      D.field.core.realBackgroundFunction y b = E.field.core.realBackgroundFunction (f y) e := by
  obtain ⟨scales, frees, sig⟩ := start.signature_at
  obtain ⟨scales', frees', sig'⟩ := (start.same_start (D := D) same).signature_at
  obtain ⟨U, g, C, flag, expr, test, legal, served, init, rows⟩ := start
  rw [init] at left
  rw [same, init] at right
  obtain ⟨J⟩ := left
  obtain ⟨J'⟩ := right
  let j := Fin.cast rows.scales.symm i
  have dep' := ScheduledRebasedRows.free_of_same_shape rows.scales rows.frees rows.signature (j := j) rfl dep
  have added : Refinement.Added U test.field.core := test.tested.2.2.property.2.2.2.1.2
  obtain ⟨h, _, _, _, values⟩ := rows.row_germ added i j fresh dep rfl
  obtain ⟨δ, pos, room⟩ := J.pullback_germ old values
  obtain ⟨δ', pos', room'⟩ := J'.pullback_germ good values
  have earlier : ∀ᶠ x in E.sourceFilter, ∀ᶠ y in 𝓝 x, E.field.core.realBackgroundFunction y e =
      h (fun t => y (Fin.castAdd E.k (Fin.castLE size t))) := by
    refine E.source_eventually.mpr ⟨δ, pos, ?_⟩
    filter_upwards [room] with n on x hx
    filter_upwards [on x hx] with y data
    have read := J.background (scales.trans rows.scales.symm) (frees.trans rows.frees.symm)
      (sig.trans rows.signature.symm) y data.1 e j he dep'
    refine read.trans ((data.2 (J.input y) (J.inside data.1) rfl).trans (congrArg h ?_))
    funext t
    exact (J.passive y (Fin.castLE size t) (Fin.castLE rows.size t) rfl t.isLt).symm
  have later : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, D.field.core.realBackgroundFunction y b =
      h (fun t => y (Fin.castAdd D.k (Fin.castLE size' t))) := by
    refine D.source_eventually.mpr ⟨δ', pos', ?_⟩
    filter_upwards [room'] with n on x hx
    filter_upwards [on x hx] with y data
    have read := J'.background (scales'.trans rows.scales.symm) (frees'.trans rows.frees.symm)
      (sig'.trans rows.signature.symm) y data.1 b j hb dep'
    refine read.trans ((data.2 (J'.input y) (J'.inside data.1) rfl).trans (congrArg h ?_))
    funext t
    exact (J'.passive y (Fin.castLE size' t) (Fin.castLE rows.size t) rfl t.isLt).symm
  filter_upwards [later, moves.eventually earlier] with x nx ox
  filter_upwards [nx, (smooth.continuousAt (x := x)).eventually ox] with y ny oy
  exact ny.trans ((congrArg h (funext fun t => (front y (Fin.castLE size t) (Fin.castLE size' t)
    rfl t.isLt).symm)).trans oy.symm)

end ScheduledRebasedStart

#print axioms ScheduledRebasedStart.same_start
#print axioms ScheduledRebasedStart.signature_at
#print axioms ScheduledRebasedStart.common_row

end Hilbert16.CleanRoom.Route
