import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.PrefixHitRoom
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.TrackPrefix
/-! # The initial power room at transported completed references

An ordinary coordinate suffix retains the independent free inputs.
A power room on the completed chart supplies the same free radius
at the pulled initial references. On the earlier chart the ordinary
coordinates have their own fixed open neighborhood of the base.
Source: `05-elimination.tex:495–506,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- Transfer a free-slice room from the completed anchors to their
actual earlier inputs with the original power. -/
theorem reference_free_room (h : I.Earlier E) {f : ℕ} (frozen : Fin f → Fin E.k)
    (ρ : ℕ → ℝ) (pw : ℕ) (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice frozen E.anchors.point) E.field.core.realDomain) :
    ∃ (same : I.k = E.k), RoomIn (I.inputAt E h ∘ E.anchors.point) ρ pw
      (frozenSlice (fun j => Fin.cast same.symm (frozen j)) (I.inputAt E h ∘ E.anchors.point)) I.field.core.realDomain := by
  obtain ⟨same,free⟩ := Endpoint.inputAt_free h
  let x := I.inputAt E h ∘ E.anchors.point
  let frozenI : Fin f → Fin I.k := fun j => Fin.cast same.symm (frozen j)
  obtain ⟨c,hc,inside⟩ := room
  obtain ⟨d,hd,ordinary⟩ := RoomIn.of_lipschitz_open (a := x) (pw := pw) (slice := frozenSlice frozenI x)
    (fun z : Space (I.n+I.k) => fun j : Fin I.n => z (Fin.castAdd I.k j))
    (fun z y => (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist z y _)
    I.field.core.ordinaryDomain_open I.field.core.ordinary_contains h.tracks_anchors.2.1 (ρ := ρ) unit
  refine ⟨same,min d c,lt_min hd hc,?_⟩
  filter_upwards [inside,ordinary,unit] with a insideE insideI ha z hz
  let y : Space (E.n+E.k) := Fin.append (E.field.ordinaryInput (E.anchors.point a))
    (fun j : Fin E.k => z (Fin.natAdd I.n (Fin.cast same.symm j)))
  have distance : dist y (E.anchors.point a) ≤ dist z (x a) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    induction j using Fin.addCases with
    | left j => simp [y,RealPacketField.ordinaryInput,dist_self]
    | right j =>
      simp only [y,Fin.append_right]
      change dist (z (Fin.natAdd I.n (Fin.cast same.symm j))) (E.anchors.point a (Fin.natAdd E.n j)) ≤ _
      rw [← free (E.anchors.point a) j]
      exact dist_le_pi_dist _ _ _
  have kept : y ∈ frozenSlice frozen E.anchors.point a := by
    intro j
    change y (Fin.natAdd E.n (frozen j)) = _
    simp only [y,Fin.append_right]
    change z (Fin.natAdd I.n (Fin.cast same.symm (frozen j))) = E.anchors.point a (Fin.natAdd E.n (frozen j))
    rw [← free (E.anchors.point a) (frozen j)]
    exact hz.2 j
  have hy : y ∈ E.field.core.realDomain := insideE ⟨Metric.mem_ball.mpr (distance.trans_lt
    ((Metric.mem_ball.mp hz.1).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg ha.1 _)))),kept⟩
  have admitted := (I.field.core.real_domain_product _).mp (h.inside y hy)
  have freeEq : I.field.freeInput (I.inputAt E h y) = I.field.freeInput z := by
    funext j
    have read := free y (Fin.cast same j)
    rw [Fin.cast_cast,Fin.cast_eq_self] at read
    change I.inputAt E h y (Fin.natAdd I.n j) = z (Fin.natAdd I.n j)
    rw [read]
    simp [y]
  refine (I.field.core.real_domain_product _).mpr ⟨insideI (mem_region_of_le (pow_nonneg ha.1 _) (min_le_left _ _) hz),?_⟩
  change I.field.freeInput z ∈ I.field.core.freeDomain
  rw [← freeEq]
  exact admitted.2

#print axioms reference_free_room

end Hilbert16.CleanRoom.Endpoint.Earlier
