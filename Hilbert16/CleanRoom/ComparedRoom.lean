import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SiteRoom
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common domain of an analytic argument tuple

At the compared inputs the old arguments stay in an interior
ball of the domain. The simultaneous power estimates put the
new tuple in the same domain. Each call separately has its
ordinary room by the positivity test of its arguments.
Source: `05-elimination.tex:319–332,439–493,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B s pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k}
  {gs : Fin s → PacketFormula (E.d + 1) E.n E.m E.k}

def Endpoint.tuple (U : Endpoint source) (fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k)
    (x : Space (U.n + U.k)) : Space s := fun i => U.history.value (fs i) x

theorem Endpoint.call_room (calculus : Packages.FormulaPacketClosure source)
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs)) :
    (⟨U, ⟨s, G, O, fs⟩⟩ : AnalyticSite source).ordinaryRoom :=
  (AnalyticSite.room_of_arguments ⟨U, ⟨s, G, O, fs⟩⟩ adm
    (fun j => ((calculus.1 U).1 _ (adm.2.2.2.1 j)).choose)).2

namespace LiftRequest

set_option maxHeartbeats 1800000 in
theorem bothEstimates.argument_room (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputs h dim p pw) (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    {loss : Fin s → ℕ}
    (args : ∀ j, R.bothEstimates h dim p pw B order (accuracy + 1) (loss j)
      (U.history.value (fs j)) (E.history.value (gs j))) :
    let w := R.ambientReferenceTransverse ∘ I.indexAt E h
    let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free j)) E.anchors.point
    RoomIn E.anchors.point w pw cut {x | x ∈ E.field.core.realDomain ∧
      p.project x ∈ U.field.core.realDomain ∧ complexify s (E.tuple gs x) ∈ O ∧
      complexify s (U.tuple fs (p.project x)) ∈ O} := by
  intro w cut
  obtain ⟨power, _, lim, units, room, target, clock, tr⟩ := test
  let free := fun j => Fin.cast dim (R.retention.free j)
  let old := fun j => Fin.cast p.free (free j)
  have same (j) : Fin.cast p.free.symm (old j) = free j := by simp [old]
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  have selected := target
  rw [eq] at selected
  have inside := U.history.insideIn_select_tracking (calculus.1 U).1
    p.ordinary.injective (Fin.cast_injective p.free.symm) old free same tr
    (Eventually.of_forall fun i => (p.project_eq_select (E.anchors.point i)).symm)
    power lim units selected _ adm
  simp only [PacketFormula.map, PacketFormula.InsideIn,
    eval_select p.ordinary.injective (Fin.cast_injective p.free.symm)] at inside
  obtain ⟨_, _, _, z, r, hr, sub, half⟩ := inside
  rw [← eq] at half
  have both := NearIn.inside (F := fun _ => E.tuple gs) (F' := fun _ => U.tuple fs ∘ p.project)
    (fun j => (args j).1.1) (Nat.succ_pos accuracy) lim units hr half
  have nonneg := units.mono fun _ hi => hi.1.le
  obtain ⟨c, hc, ev⟩ := both
  obtain ⟨d, hd, admission⟩ := room.inter target nonneg
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [ev, admission, nonneg] with i hi ha hw x hx
  have data := hi _ (mem_region_of_le (pow_nonneg hw _) (min_le_left _ _) hx)
  have dom := ha (mem_region_of_le (pow_nonneg hw _) (min_le_right _ _) hx)
  exact ⟨dom.1, dom.2, sub (ball_subset_closedBall data.1), sub (ball_subset_closedBall data.2)⟩

#print axioms bothEstimates.argument_room

end LiftRequest
#print axioms Endpoint.call_room

end Hilbert16.CleanRoom
