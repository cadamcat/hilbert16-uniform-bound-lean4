import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.PrefixHitRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common domain at the transported hit

A ball admitted by the center at the transported hit gives the ball in
the lifted chart. The projection preserves every free input. These inputs
belong to the ambient free domain and the opening retains the nearby
ones. The remaining ordinary inputs lie near their limiting values.
Source: `05-elimination.tex:233–245,254–262,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonInputs

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I Y J D W : Endpoint source}
  {C : Segment Y J D} (p : CommonInputs J W l)

/-- A center room about the selected tracking points gives the lifted
room, provided the calculation keeps nearby free inputs. -/
theorem room_of_project (hIJ : I.Earlier J) (kept : I.KeepsFreeDomain W)
    {x : ℕ → Space (W.n + W.k)} (track : Tracks W.anchors.point W.b x id)
    {ρ : ℕ → ℝ} {pw : ℕ} {slice : ℕ → Set (Space (W.n + W.k))}
    (room : RoomIn x ρ pw slice (p.project ⁻¹' J.field.core.realDomain))
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn x ρ pw slice W.field.core.realDomain := by
  obtain ⟨hk, back⟩ := hIJ.free_subset
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨d, hd, ord⟩ := RoomIn.of_lipschitz_open (a := x) (pw := pw) (slice := slice)
    (fun z : Space (W.n + W.k) => fun j : Fin W.n => z (Fin.castAdd W.k j))
    (fun z z' => (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist z z' _)
    W.field.core.ordinaryDomain_open W.field.core.ordinary_contains track.2.1 unit
  let c' := min c (min d 1)
  have hc' : 0 < c' := lt_min hc (lt_min hd one_pos)
  refine ⟨c', hc', ?_⟩
  filter_upwards [ev, ord, unit, track.2.2 1 one_pos, kept (hk.trans p.free.symm) 2]
    with i hi ho hu ht hv z hz
  have scale := pow_nonneg hu.1 pw
  have old := hi (mem_region_of_le scale (min_le_left _ _) hz)
  have mem := ((J.field.core.real_domain_product _).mp old).2
  refine (W.field.core.real_domain_product z).mpr ⟨ho (mem_region_of_le scale
    ((min_le_right _ _).trans (min_le_left _ _)) hz), hv _ ?_ ?_⟩
  · have free := back _ mem
    simpa only [project, Fin.append_right, Fin.cast_cast] using free
  · intro j
    have d₁ : dist z (x i) < 1 :=
      calc dist z (x i) < c' * ρ i ^ pw := hz.1
        _ ≤ c' := mul_le_of_le_one_right hc'.le (pow_le_one₀ hu.1 hu.2)
        _ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have d₂ : |x i (Fin.natAdd W.n j) - W.anchors.point i (Fin.natAdd W.n j)| < 1 := ht j
    refine (abs_sub_le _ (x i (Fin.natAdd W.n j)) _).trans ?_
    have d₃ := (abs_free_le z (x i) j).trans d₁.le
    linarith

/-- Both charts admit power balls after placing the center hit in the
common coordinates. Only the selected center indices are used. -/
theorem placedHit_rooms (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hIJ : I.Earlier J) (kept : I.KeepsFreeDomain W)
    (time : ℕ → ℕ) (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D C.earlier (time i)))
    (frozen : Fin Y.k → Fin W.k) (same : ∀ j, (frozen j).val = (C.retention.free j).val)
    {pw : ℕ} (hpw : powers.availableSource ≤ pw) :
    let a := p.placedHit C.earlier time
    RoomIn a (ρ ∘ time) pw (frozenSlice frozen a) W.field.core.realDomain ∧
      RoomIn a (ρ ∘ time) pw (frozenSlice frozen a) (p.project ⁻¹' J.field.core.realDomain) := by
  have unit' := unit.mono (fun _ hu => And.intro hu.1.le hu.2)
  have center := L.transported_room hC bounds unit C.earlier (fun j => C.retention.free j)
    (fun j => ⟨j, rfl⟩) hpw
  let a := p.placedHit C.earlier time
  have eq (i : ℕ) : p.project (a i) = (J.inputAt D C.earlier ∘ D.anchors.point) (time i) :=
    p.project_replaceCommon _ _
  have pulled := p.roomIn_project (slice := frozenSlice frozen a) time ht center
    (Eventually.of_forall eq)
    (Eventually.of_forall fun i _ hy => p.project_frozenSlice _ _ same (eq i) hy) unit'
  exact ⟨p.room_of_project hIJ kept (p.placedHit_tracks C.earlier time ht aligned)
    pulled (ht.eventually unit'), pulled⟩

#print axioms room_of_project
#print axioms placedHit_rooms

end Hilbert16.CleanRoom.CommonInputs
