import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NearRegions
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionFamilyD
import Hilbert16.CleanRoom.RegionSelect
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Evaluation of a positive formula on the two lower maps

Pull the real room back by projection, use the common frozen
coordinates to compare both argument maps on that room, and
apply the derivative estimates there. The two evaluations use
the actual current arguments on the zero section.
Source: `05-elimination.tex:264–281,319–332,425–435,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InputJetsAt

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw order budget accuracy extra cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J E U : Endpoint source}
  {h : I.Earlier E} {old : J.Earlier U} {p : CommonInputs U E extra}
  {proj : CommonInputs J I 1} {ρ : ℕ → ℝ} {free : Fin cnt → Fin E.k} {s : ℕ → ℕ}

set_option maxHeartbeats 1300000 in
theorem section_values {u : ℕ → Space (E.n + E.k)}
    (close : InputJetsAt old h p proj free u ρ pw (order + 1) accuracy)
    (track : Tracks U.anchors.point U.b (p.project ∘ u) s)
    (room : RoomIn u ρ pw (frozenSlice free u)
      (p.project ⁻¹' U.field.core.realDomain))
    (lim : Tendsto ρ atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (one : 1 ≤ order) (paid : pw < accuracy)
    (f : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet f).isSome) (pos : ((J.history.packet f).get ok).Positive) :
    let a := u
    let w := ρ
    let v := frozenSlice free a
    let g := proj.project ∘ I.inputAt E h
    let q := J.inputAt U old ∘ p.project
    RoomIn a w pw v (g ⁻¹' J.field.core.realDomain) ∧
      NearIn a w pw v order accuracy (fun _ => J.history.value f ∘ g)
        (fun _ => J.history.value f ∘ q) ∧
      GrowIn a w pw v order 0 (fun _ => J.history.value f ∘ q) := by
  intro a w v g q
  have same := proj.free.symm.trans (Endpoint.inputAt_free h).choose
  let frozen := fun j => Fin.cast same.symm (free j)
  let z := q ∘ a
  let cut := frozenSlice frozen z
  have grow := old.selected_grow (p := p) track room units order
  obtain ⟨tr, admitted⟩ := old.selected_room (p := p) track room units same
  have maps : MapsRegions a w pw v z pw cut (fun _ => q) := by
    refine MapsRegions.of_growDIn one grow (frozenSlice_convex _ _)
      (Eventually.of_forall fun i => ⟨frozenSlice_anchor _ _ i, rfl⟩) ?_ le_rfl units
    refine Eventually.of_forall fun i x hx j => ?_
    change J.inputAt U old (p.project x) (Fin.natAdd J.n (frozen j)) =
      J.inputAt U old (p.project (a i)) (Fin.natAdd J.n (frozen j))
    rw [selected_free old p _ _ same, selected_free old p _ _ same]
    exact hx j
  have maps' : MapsRegions a w pw v z pw cut (fun _ => g) := by
    refine maps.of_near close (Eventually.of_forall fun i x hx j => ?_) paid lim units
    change proj.project (I.inputAt E h x) (Fin.natAdd J.n (frozen j)) =
      J.inputAt U old (p.project (a i)) (Fin.natAdd J.n (frozen j))
    rw [projected_free h proj _ _ same, selected_free old p _ _ same]
    exact hx j
  have cutRoom := RoomIn.of_restriction_tracking
    (J.history.packet_result f (Option.some_get ok).symm).1 J.anchors tr admitted
    (units.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  have bound := J.history.growIn_value_tracking f ok pos (order + 2) tr lim
    (units.mono fun _ hi => hi.1) cut cutRoom
  have cmp := NearIn.comp_familyD close grow bound (frozenSlice_convex _ _) maps' maps (by simp) units
  refine ⟨?_, by simp only [Nat.mul_zero, zero_add, Nat.sub_zero] at cmp; exact cmp, ?_⟩
  · obtain ⟨c, hc, ev⟩ := admitted
    obtain ⟨d, hd, into⟩ := maps' c hc
    exact ⟨d, hd, (ev.and into).mono fun _ hi _ hx => hi.1 (hi.2 _ hx)⟩
  · exact GrowIn.comp_right_d (Φ := fun _ => q) (bound.of_le (by omega : order ≤ order + 2) le_rfl units)
      grow maps units

#print axioms section_values

end Hilbert16.CleanRoom.InputJetsAt
