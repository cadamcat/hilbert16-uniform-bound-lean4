import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The rooms inside a single change

Before the last instruction no cut is made. The transported points
have identical free inputs and approach their respective anchors.
Hence the first cut ball gives a ball at every trial position.
Source: `05-elimination.tex:96–98,254–269,413–418,495–506,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U W : Endpoint source}
  (C : Segment X I E)

theorem room_through_uncut (h : U.Earlier W) (tail : W.Earlier E)
    (steps : ∀ i ∈ W.instructions.drop U.instructions.length, i.noCut)
    (start : I.Earlier U) {ρ : ℕ → ℝ} {pw : ℕ}
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (room : C.HitRoom U (h.trans tail) ρ pw) :
    C.HitRoom W tail ρ pw := by
  obtain ⟨ku, _⟩ := Endpoint.inputAt_free start
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free h
  have kept := h.keepsFreeDomain steps
  let r := C.hitScale ρ
  let z := C.hitAt U (h.trans tail)
  let t := C.hitAt W tail
  have tr := tail.tracks_anchors
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨d, hd, ord⟩ := RoomIn.of_lipschitz_open (a := t) (pw := pw)
    (slice := C.hitSlice W tail)
    (fun z : Space (W.n + W.k) => fun j : Fin W.n => z (Fin.castAdd W.k j))
    (fun x y => (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y _)
    W.field.core.ordinaryDomain_open W.field.core.ordinary_contains tr.2.1
    (ρ := r) (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  let c' := min c (min d 1)
  have hc' : 0 < c' := lt_min hc (lt_min hd one_pos)
  refine ⟨c', hc', ?_⟩
  filter_upwards [ev, ord, unit, tr.1.eventually (kept hk 2), tr.2.2 1 one_pos]
    with i hi ho hu hf ht x hx
  have hpow : 0 ≤ r i ^ pw := pow_nonneg hu.1.le _
  have near : dist x (t i) < c' * r i ^ pw := hx.1
  have small : dist x (t i) < 1 :=
    near.trans_le ((mul_le_of_le_one_right hc'.le (pow_le_one₀ hu.1.le hu.2)).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine (W.field.core.real_domain_product _).mpr ⟨ho (mem_region_of_le hpow
    ((min_le_right _ _).trans (min_le_left _ _)) hx), hf _ ?_ ?_⟩
  · let y : Space (U.n + U.k) := Fin.append (fun j => z i (Fin.castAdd U.k j))
      (fun j => x (Fin.natAdd W.n (Fin.cast hk j)))
    have coord (j : Fin U.k) : z i (Fin.natAdd U.n j) =
        t i (Fin.natAdd W.n (Fin.cast hk j)) := by
      unfold z t hitAt
      rw [Endpoint.inputAt_trans h tail, Function.comp_apply]
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using
        flow (W.inputAt E tail (E.anchors.point i)) (Fin.cast hk j)
    have ymem : y ∈ region z r pw (C.hitSlice U (h.trans tail)) c i := by
      constructor
      · rw [mem_ball, dist_pi_lt_iff (mul_pos hc (pow_pos (show 0 < r i from hu.1) pw))]
        intro j
        induction j using Fin.addCases with
        | left j =>
          simp only [y, Fin.append_left, dist_self]
          exact mul_pos hc (pow_pos hu.1 _)
        | right j =>
          rw [coord]
          simp only [y, Fin.append_right]
          exact (dist_le_pi_dist x _ _).trans_lt
            (near.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow))
      · have fix := hx.2
        rw [C.hitSlice_eq tail (ku.trans hk)] at fix
        rw [C.hitSlice_eq (h.trans tail) ku]
        intro j
        change y _ = z i _
        simp only [y, Fin.append_right, coord, Fin.cast_cast]
        exact fix j
    have fy := ((U.field.core.real_domain_product y).mp (hi ymem)).2
    simpa only [y, Fin.append_right] using fy
  · intro j
    exact (abs_sub_le _ (t i (Fin.natAdd W.n j)) _).trans
      ((add_le_add ((abs_free_le x _ j).trans small.le) (ht j).le).trans (by norm_num))

theorem interior_room {j a : ℕ} (hj : j < C.changes.length)
    (lo : C.boundary j ≤ a) (hi : a < C.boundary (j + 1))
    (start : I.Earlier (C.stage j)) (suffix : (C.stage j).Earlier E)
    {ρ : ℕ → ℝ} {pw : ℕ} (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (room : C.HitRoom (C.stage j) suffix ρ pw) :
    ∃ _h : I.Earlier (E.atStep a), C.HitRoom (E.atStep a) (E.atStep_earlier a) ρ pw := by
  have h := E.atStep_mono lo (hi.le.trans (C.boundary_le (j + 1)))
  exact ⟨start.trans h, C.room_through_uncut h (E.atStep_earlier a)
    (fun i hi' => (C.interior_uncut hj lo hi i hi').1) start unit room⟩

#print axioms room_through_uncut
#print axioms interior_room

end Hilbert16.CleanRoom.Segment
