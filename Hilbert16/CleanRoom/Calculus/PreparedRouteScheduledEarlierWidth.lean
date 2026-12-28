import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthTransport
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Opening the selected root of a monomial at an earlier chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source}

/-- The fixed root of the lower monomial on a chart carrying its nodes.
Source: `05-elimination.tex:750–759`. -/
def scheduledWidthExponent {a d : ℕ} (e : Fin a ↪o Fin d) (ν : FlagExponent a) (l : ℕ) :=
  exponentOfCoordinates d (extendScaleCoefficient e ((1 / (2 * (l : ℝ))) • exponentCoordinates a ν))

theorem scheduled_width_read (e : Fin E.m ↪o Fin D.m) (ν : FlagExponent E.m) (l : ℕ)
    (x : Space (D.n + D.k)) (y : Space (E.n + E.k))
    (scales : ∀ i, D.field.scale x (e i) = E.field.scale y i) :
    D.field.monomial (scheduledWidthExponent e ν l) x = preparedCenterRoot E.field ν l y := by
  rw [scheduledWidthExponent, prepared_centerRoot_as_monomial, RealPacketField.monomial,
    RealPacketField.monomial, exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_sum]
  apply congrArg Real.exp
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => _ * v) (scales i)

/-- The saturation used to start the lower calculation was already
present before its first regular equation. A strict monomial of the
completed lower chart, including one supported on an inserted node,
can therefore be read at the independent input of any earlier stage.
Source: `05-elimination.tex:233–269,750–767`. -/
theorem scheduled_earlier_width (graph : E.GraphRecipe) (uncut : E.NoCut)
    (p : ScheduledPreparedPosition source (E.n + E.k)) (hp : p ∈ E.path)
    (ν : FlagExponent E.m) (positive : 0 < ν) (l : ℕ) (hl : 0 < l) :
    ∃ e : Fin E.m ↪o Fin p.before.m,
      (∀ i, (e i).val = i.val) ∧ p.before.chain.initial = E.chain.initial ∧
      p.before.GraphRecipe ∧ p.before.NoCut ∧ E.chain.index = p.before.chain.index ∘ p.index ∧
      E.chain.rootMap.map = p.before.chain.rootMap.map ∘ p.input ∧
      E.SendsBalls p.before p.input p.index ∧
      0 < scheduledWidthExponent e ν l ∧
      ∀ x ∈ E.field.core.realDomain, p.input x ∈ p.before.field.core.realDomain ∧
        (∀ i, p.before.field.scale (p.input x) (e i) = E.field.scale x i) ∧
        p.before.field.monomial (scheduledWidthExponent e ν l) (p.input x) =
          preparedCenterRoot E.field ν l x := by
  obtain ⟨M, maps, keep, root, start, good⟩ := E.chain.suffix_map p hp
  have count : E.m = p.before.m :=
    E.chain.initial_signature.1.symm.trans ((congrArg ScheduledPreparedEndpoint.m start.symm).trans
      p.before.chain.initial_signature.1)
  let e := Fin.castLEOrderEmb count.le
  rw [maps] at root
  refine ⟨e, fun _ => rfl, start, good graph, E.chain.earlier_uncut uncut p hp,
    E.chain.path_index p hp, root, E.chain.suffix_balls uncut p hp,
    prepared_center_width_exponent_pos e ν positive l hl, ?_⟩
  intro x hx
  rw [← maps]
  have equal (i : Fin E.m) : p.before.field.scale (M.map x) (e i) = E.field.scale x i := by
    have same : M.oldNode (e i) = i := Fin.ext (keep (e i))
    exact (M.current_scale x hx (e i)).symm.trans (congrArg (E.field.scale x) same)
  exact ⟨M.admissible x hx, equal, scheduled_width_read (E := E) (D := p.before) e ν l _ _ equal⟩

#print axioms scheduled_width_read
#print axioms scheduled_earlier_width

end Hilbert16.CleanRoom.Route
