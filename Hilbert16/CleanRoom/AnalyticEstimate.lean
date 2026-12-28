import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Evaluation of a common analytic operation

The old positive arguments converge at the selected tracking
points. Their derivatives are bounded on an admitted ball.
The corrected arguments remain in the same analytic domain
with room to spare, and evaluation retains the comparison.
Source: `05-elimination.tex:264–269,319–328,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonInputs

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e pw order accuracy cnt s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}
  {p : CommonInputs U E e} {a : ℕ → Space (E.n + E.k)} {w : ℕ → ℝ}
  {free : Fin cnt → Fin E.k} {clock : ℕ → ℕ}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k}
  {gs : Fin s → PacketFormula (E.d + 1) E.n E.m E.k}

theorem selected_bounded (calculus : Packages.FormulaPacketClosure source)
    (track : Tracks U.anchors.point U.b (p.project ∘ a) clock)
    (room : RoomIn a w pw (frozenSlice free a) (p.project ⁻¹' U.field.core.realDomain))
    (lim : Tendsto w atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (f : PacketFormula (U.d + 1) U.n U.m U.k) (adm : Stage.wellFormed U.slots U.anchors f)
    (bounded : PacketFormula.BoundedNear U.anchors.point U.b (U.history.value f)) :
    GrowIn a w pw (frozenSlice free a) order 0 (fun _ => U.history.value f ∘ p.project) := by
  obtain ⟨ok, result, _⟩ := (calculus.1 U).1 f adm
  have pos := result.2.2.2 bounded
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [eq] at track room ⊢
  let old := fun j => Fin.cast p.free (free j)
  have same (j) : Fin.cast p.free.symm (old j) = free j := by simp [old]
  have prior := RoomIn.of_select p.ordinary.injective (Fin.cast_injective p.free.symm) old free
    same (Eventually.of_forall fun _ => rfl) room
  have inside := RoomIn.of_restriction_tracking result.1 U.anchors track prior
    (units.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  exact U.history.growIn_select_tracking f ok pos old free same track lim order inside units

set_option maxHeartbeats 2100000 in
theorem scalarEstimate.analytic (calculus : Packages.FormulaPacketClosure source)
    (track : Tracks U.anchors.point U.b (p.project ∘ a) clock)
    (room : RoomIn a w pw (frozenSlice free a) (p.project ⁻¹' U.field.core.realDomain))
    (lim : Tendsto w atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (power : 1 ≤ pw) (pos : 1 ≤ accuracy)
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (close : ∀ j, NearIn a w pw (frozenSlice free a) (order + 1) accuracy
      (fun _ => E.history.value (gs j)) (fun _ => U.history.value (fs j) ∘ p.project)) :
    p.scalarEstimate a w pw (frozenSlice free a) order accuracy 0
      (U.history.value (.analytic s G O fs)) (E.history.value (.analytic s G O gs)) := by
  let old := fun j => Fin.cast p.free (free j)
  have same (j) : Fin.cast p.free.symm (old j) = free j := by simp [old]
  let f := fun (_ : ℕ) x j => U.history.value (fs j) (p.project x)
  let g := fun (_ : ℕ) x j => E.history.value (gs j) x
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  have selected := room
  rw [eq] at selected
  have inside := U.history.insideIn_select_tracking (calculus.1 U).1
    p.ordinary.injective (Fin.cast_injective p.free.symm) old free same track
    (Eventually.of_forall fun i => (p.project_eq_select (a i)).symm) power lim units selected _ adm
  simp only [PacketFormula.map, PacketFormula.InsideIn,
    eval_select p.ordinary.injective (Fin.cast_injective p.free.symm)] at inside
  obtain ⟨_, op, analytic, z, r, hr, sub, half⟩ := inside
  rw [← eq] at half
  have grow (j : Fin s) : GrowIn a w pw (frozenSlice free a) order 0 (fun i x => f i x j) :=
    selected_bounded calculus track room lim units (fs j) (adm.2.2.2.1 j) (adm.2.2.2.2.1 j)
  have both := NearIn.inside (F := g) (F' := f) close pos lim units hr half
  have near := NearIn.comp (F := g) (F' := f) (realPoints_open op)
    (contDiffOn_realPart op analytic (order + 2)) sub close grow both (by simp) units
  have bound := GrowIn.comp (F' := f) (realPoints_open op) (contDiffOn_realPart op analytic order)
    sub grow (by
      obtain ⟨c, hc, ev⟩ := both
      exact ⟨c, hc, ev.mono fun i hi x hx => (hi x hx).2⟩) units
  simp only [Nat.mul_zero, Nat.sub_zero] at near bound
  exact ⟨near, bound⟩

#print axioms selected_bounded
#print axioms scalarEstimate.analytic

end Hilbert16.CleanRoom.CommonInputs
