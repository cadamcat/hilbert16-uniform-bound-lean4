import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackedRegime
/-! # Replacing an old expression by an equal one on its room

Exact collection is used before the approximation. The
identity on the original open domain holds on a neighborhood
of each projected test point, so all independent derivatives
are unchanged there.
Source: `05-elimination.tex:264–281,283–293,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy loss B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k}
  {u f : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}

theorem CommonInputs.scalarEstimate.congr_old {extra : ℕ} {p : CommonInputs U E extra}
    {a : ℕ → Space (E.n + E.k)} {w : ℕ → ℝ} {S : ℕ → Set (Space (E.n + E.k))}
    (near : p.scalarEstimate a w pw S order accuracy loss u v)
    (room : RoomIn a w pw S (p.project ⁻¹' U.field.core.realDomain))
    (units : ∀ᶠ i in atTop, 0 ≤ w i) (eq : EqOn u f U.field.core.realDomain) :
    p.scalarEstimate a w pw S order accuracy loss f v := by
  have opened : IsOpen (p.project ⁻¹' U.field.core.realDomain) := by
    rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
    exact U.field.core.realDomain_open.preimage (ContinuousLinearMap.continuous _)
  refine ⟨NearIn.of_room near.1 room opened (fun _ _ _ => rfl) (fun _ _ hx => eq hx) units, ?_⟩
  obtain ⟨c, hc, ev⟩ := room
  refine near.2.congr ⟨c, hc, ?_⟩ units
  filter_upwards [ev] with i hi x hx
  filter_upwards [opened.mem_nhds (hi hx)] with y hy
  exact eq hy

theorem LiftRequest.bothEstimates.congr_old {p : CommonInputs U E R.mode.fresh}
    (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (both : R.bothEstimates h dim p pw B order accuracy loss u v)
    (eq : EqOn u f U.field.core.realDomain) :
    R.bothEstimates h dim p pw B order accuracy loss f v := by
  have inside := test.admitted
  obtain ⟨_, _, _, units, _, room, clock, tr⟩ := test
  refine ⟨both.1.congr_old room (units.mono fun _ hi => hi.1.le) eq, ?_⟩
  intro Z tail fixed a w
  obtain ⟨track, admitted⟩ := fixed.projection tr inside
  have weak := equation.current_units calculus tail
  have target := p.ordinary_room_at (pw := B + 4) (u := a) track admitted
    (weak.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  exact (both.ordinary_scalar fixed).congr_old target (weak.mono fun _ hi => hi.1.le) eq

#print axioms CommonInputs.scalarEstimate.congr_old
#print axioms LiftRequest.bothEstimates.congr_old

end Hilbert16.CleanRoom
