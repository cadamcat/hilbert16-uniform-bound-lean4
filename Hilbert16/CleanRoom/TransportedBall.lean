import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.TrackPrefix
/-! # Transporting power domains to every earlier input

An admitted ball at the last chart gives one with the same power about
its image on an earlier chart. The final ordinary inputs can stay at the
anchor when testing the free domain. The ordinary part of the image
tends to the earlier base.
Source: `05-elimination.tex:96–98,319–332,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n k' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {D E : Endpoint source}
  {freeD : Fin k' → Fin D.k} {freeE : Fin k' → Fin E.k}

theorem Earlier.maps_frozen (h : D.Earlier E)
    (same : ∀ j, (freeD j).val = (freeE j).val)
    (i : ℕ) (x : Space (E.n + E.k)) (hx : x ∈ frozenSlice freeE E.anchors.point i) :
    D.inputAt E h x ∈ frozenSlice freeD (D.inputAt E h ∘ E.anchors.point) i := by
  obtain ⟨hk, flow⟩ := inputAt_free h
  intro j
  have eq : freeD j = Fin.cast hk.symm (freeE j) := Fin.ext (same j)
  simp only [Function.comp_apply, eq, flow, hx j]

theorem Earlier.transported_ball_at (h : D.Earlier E) {u : ℕ → Space (E.n + E.k)}
    (conv : Tendsto (fun i j => D.inputAt E h (u i) (Fin.castAdd D.k j)) atTop (𝓝 D.b))
    (same : ∀ j, (freeD j).val = (freeE j).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn u ρ pw (frozenSlice freeE u) E.field.core.realDomain) :
    RoomIn (D.inputAt E h ∘ u) ρ pw
      (frozenSlice freeD (D.inputAt E h ∘ u)) D.field.core.realDomain := by
  let t := D.inputAt E h ∘ u
  obtain ⟨hk, back⟩ := h.free_subset
  obtain ⟨_, flow⟩ := inputAt_free h
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨d, hd, ord⟩ := RoomIn.of_lipschitz_open (a := t) (pw := pw)
    (slice := frozenSlice freeD t)
    (fun z : Space (D.n + D.k) => fun j : Fin D.n => z (Fin.castAdd D.k j))
    (fun x y => (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y _)
    D.field.core.ordinaryDomain_open D.field.core.ordinary_contains conv
    (ρ := ρ) (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [ev, ord, unit] with i hi ho hu x hx
  refine (D.field.core.real_domain_product _).mpr
    ⟨ho (mem_region_of_le (pow_nonneg hu.1.le _) (min_le_right _ _) hx), ?_⟩
  let v (j : Fin E.k) := x (Fin.natAdd D.n (Fin.cast hk.symm j))
  let y := (Fin.append (fun j => u i (Fin.castAdd E.k j)) v : Space (E.n + E.k))
  have dist' : dist x (t i) < c * ρ i ^ pw :=
    (mem_region_of_le (pow_nonneg hu.1.le _) (min_le_left _ _) hx).1
  have mem : y ∈ region u ρ pw (frozenSlice freeE u) c i := by
    refine ⟨mem_ball.mpr ((dist_pi_lt_iff (mul_pos hc (pow_pos hu.1 _))).mpr fun j => ?_), ?_⟩
    · induction j using Fin.addCases with
      | left j =>
        simp only [y, Fin.append_left, dist_self]
        exact mul_pos hc (pow_pos hu.1 _)
      | right j =>
        have small := lt_of_le_of_lt (dist_le_pi_dist x (t i) (Fin.natAdd D.n (Fin.cast hk.symm j))) dist'
        simpa only [y, v, t, Function.comp_apply, Fin.append_right, flow] using small
    · intro j
      have eq : freeD j = Fin.cast hk.symm (freeE j) := Fin.ext (same j)
      have frozen := hx.2 j
      simpa only [y, v, Function.comp_apply, Fin.append_right, eq, flow] using frozen
  have free := ((E.field.core.real_domain_product y).mp (hi mem)).2
  have final := back _ free
  simpa only [y, v, Fin.append_right, Fin.cast_cast, Fin.cast_eq_self] using final

theorem Earlier.transported_ball (h : D.Earlier E)
    (same : ∀ j, (freeD j).val = (freeE j).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice freeE E.anchors.point) E.field.core.realDomain) :
    RoomIn (D.inputAt E h ∘ E.anchors.point) ρ pw
      (frozenSlice freeD (D.inputAt E h ∘ E.anchors.point)) D.field.core.realDomain := by
  exact h.transported_ball_at h.tracks_anchors.2.1 same unit room

#print axioms Earlier.transported_ball_at
#print axioms Earlier.maps_frozen
#print axioms Earlier.transported_ball

end Hilbert16.CleanRoom.Endpoint
