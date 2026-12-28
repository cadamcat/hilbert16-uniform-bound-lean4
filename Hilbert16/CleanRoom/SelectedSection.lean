import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.NearRegions
import Hilbert16.CleanRoom.OrdinaryGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionFamilyD
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransportedBall
/-! # The common lower arguments on the zero section

The lifted and old lower maps have identical free components.
The earlier input of a projected anchor tracks the zero section.
Use the bounded derivatives of that map and the differentiated
comparison to put both values on one cut ball there.
Source: `05-elimination.tex:264–281,319–332,425–435,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw order budget accuracy extra cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J E U : Endpoint source}
  {h : I.Earlier E} {old : J.Earlier U} {p : CommonInputs U E extra}
  {proj : CommonInputs J I 1} {ρ : ℕ → ℝ} {free : Fin cnt → Fin E.k} {s : ℕ → ℕ}

theorem projected_free (h : I.Earlier E) (proj : CommonInputs J I 1)
    (x : Space (E.n + E.k)) (j : Fin J.k) (same : J.k = E.k) :
    proj.project (I.inputAt E h x) (Fin.natAdd J.n j) = x (Fin.natAdd E.n (Fin.cast same j)) := by
  obtain ⟨le, _⟩ := Endpoint.inputAt_free h
  rw [CommonInputs.project, Fin.append_right, h.read_free le, Fin.cast_cast]

theorem selected_free (old : J.Earlier U) (p : CommonInputs U E extra)
    (x : Space (E.n + E.k)) (j : Fin J.k) (same : J.k = E.k) :
    J.inputAt U old (p.project x) (Fin.natAdd J.n j) = x (Fin.natAdd E.n (Fin.cast same j)) := by
  obtain ⟨le, _⟩ := Endpoint.inputAt_free old
  rw [old.read_free le, CommonInputs.project, Fin.append_right, Fin.cast_cast]

theorem InputsNear.coordinates_at_pair (near : InputsNear old h p proj free ρ pw budget)
    (units : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt E h) i) (enough : order + accuracy ≤ budget) :
    ∀ j, NearIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      order accuracy (fun _ x => proj.project (I.inputAt E h x) j)
        (fun _ x => J.inputAt U old (p.project x) j) := by
  intro j
  induction j using Fin.addCases with
  | left j => exact near _ _ enough j
  | right j =>
    have same := proj.free.symm.trans (Endpoint.inputAt_free h).choose
    simp only [projected_free h proj _ _ same, selected_free old p _ _ same]
    exact NearIn.refl (fun _ _ =>
      (ContinuousLinearMap.proj _ : Space (E.n + E.k) →L[ℝ] ℝ).contDiff.contDiffAt) units

/-- The comparison of all lower coordinates at a sequence of
independent arguments. Only the sample points have frozen entries.
All independent derivatives are compared. -/
def InputJetsAt (old : J.Earlier U) (h : I.Earlier E)
    (p : CommonInputs U E extra) (proj : CommonInputs J I 1)
    (free : Fin cnt → Fin E.k) (u : ℕ → Space (E.n + E.k)) (ρ : ℕ → ℝ)
    (pw order accuracy : ℕ) : Prop :=
  ∀ j, NearIn u ρ pw (frozenSlice free u) order accuracy
    (fun _ x => proj.project (I.inputAt E h x) j)
    (fun _ x => J.inputAt U old (p.project x) j)

variable {u : ℕ → Space (E.n + E.k)}

theorem Endpoint.Earlier.selected_grow (old : J.Earlier U)
    (track : Tracks U.anchors.point U.b (p.project ∘ u) s)
    (room : RoomIn u ρ pw (frozenSlice free u)
      (p.project ⁻¹' U.field.core.realDomain)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (order : ℕ) :
    ∀ j, GrowDIn u ρ pw (frozenSlice free u) order 0
      (fun _ x => J.inputAt U old (p.project x) j) := by
  intro j
  induction j using Fin.addCases with
  | left j =>
    have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
    rw [eq] at track room ⊢
    exact (old.grow_selected_ordinary p.ordinary.injective (Fin.cast_injective p.free.symm)
      (fun j => Fin.cast p.free (free j)) free (fun j => Fin.ext rfl) track room units order j).growDIn
  | right j =>
    have same := (Endpoint.inputAt_free old).choose.trans p.free.symm
    simp only [selected_free old p _ _ same]
    exact GrowDIn.of_clm (ContinuousLinearMap.proj _)

theorem Endpoint.Earlier.selected_room (old : J.Earlier U)
    (track : Tracks U.anchors.point U.b (p.project ∘ u) s)
    (room : RoomIn u ρ pw (frozenSlice free u)
      (p.project ⁻¹' U.field.core.realDomain)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (same : J.k = E.k) :
    let z := J.inputAt U old ∘ p.project ∘ u
    Tracks J.anchors.point J.b z (J.indexAt U old ∘ s) ∧
      RoomIn z ρ pw (frozenSlice (fun j => Fin.cast same.symm (free j)) z)
        J.field.core.realDomain := by
  have inside : ∀ᶠ i in atTop, (p.project ∘ u) i ∈ U.field.core.realDomain := by
    obtain ⟨c, hc, ev⟩ := room
    filter_upwards [ev, units] with i hi hu
    exact hi ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  have tr := old.tracks track inside
  refine ⟨tr, old.transported_ball_at (freeE := fun j => Fin.cast p.free (free j))
    tr.2.1 (fun _ => rfl) units ?_⟩
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [eq] at room ⊢
  exact RoomIn.of_select p.ordinary.injective (Fin.cast_injective p.free.symm)
    (fun j => Fin.cast p.free (free j)) free (fun _ => Fin.ext rfl)
    (Eventually.of_forall fun _ => rfl) room

#print axioms projected_free
#print axioms selected_free
#print axioms InputsNear.coordinates_at_pair
#print axioms Endpoint.Earlier.selected_grow
#print axioms Endpoint.Earlier.selected_room

end Hilbert16.CleanRoom
