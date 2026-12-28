import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial power room of the replay before exact correction

The lifted endpoint and the selected center have identical free inputs.
The ambient initial domain is a product. Use the center room in its
free factor and the convergence of the lifted ordinary inputs in the
ordinary factor.
Source: `05-elimination.tex:96–98,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l k₀ : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem RoomIn.recenter_ordinary {K : PacketCore T F n b} {w : ℕ → ℝ} {a z : ℕ → Space (n + k)}
    {pw : ℕ} {free : Fin k₀ → Fin k} (room : RoomIn a w pw (frozenSlice free a) K.realDomain)
    (conv : Tendsto (fun i j => z i (Fin.castAdd k j)) atTop (𝓝 b))
    (same : ∀ᶠ i in atTop, ∀ j, z i (Fin.natAdd n j) = a i (Fin.natAdd n j))
    (unit : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) :
    RoomIn z w pw (frozenSlice free z) K.realDomain := by
  obtain ⟨c, hc, domain⟩ := room
  obtain ⟨d, hd, ordinary⟩ := RoomIn.of_lipschitz_open (a := z) (pw := pw)
    (slice := frozenSlice free z)
    (fun x : Space (n + k) => fun j : Fin n => x (Fin.castAdd k j))
    (fun x y => (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y _)
    K.ordinaryDomain_open K.ordinary_contains conv
    (ρ := w) (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [domain, ordinary, same, unit] with i hi ho hs hu x hx
  have pos := pow_pos hu.1 pw
  refine (K.real_domain_product _).mpr ⟨ho (mem_region_of_le pos.le (min_le_right _ _) hx), ?_⟩
  let y : Space (n + k) := Fin.append (fun j => a i (Fin.castAdd k j)) (fun j => x (Fin.natAdd n j))
  have mem : y ∈ region a w pw (frozenSlice free a) c i := by
    refine ⟨mem_ball.mpr ((dist_pi_lt_iff (mul_pos hc pos)).mpr fun j => ?_), ?_⟩
    · induction j using Fin.addCases with
      | left j =>
        simp only [y, Fin.append_left, dist_self]
        exact mul_pos hc pos
      | right j =>
        simp only [y, Fin.append_right, ← hs]
        exact (dist_le_pi_dist x (z i) _).trans_lt
          (mem_ball.mp (mem_region_of_le pos.le (min_le_left _ _) hx).1)
    · intro j
      simp only [y, Fin.append_right, ← hs]
      exact hx.2 j
  have fy := ((K.real_domain_product y).mp (hi mem)).2
  simpa only [y, Fin.append_right] using fy

namespace LiftRequest

variable (R : LiftRequest X I L)

theorem start_room_of_tracking (V : Segment X I E) (retain : V.retention = R.retention)
    (hits : C.Hits) (p : CommonInputs D E l) {time : ℕ → ℕ} (ht : Tendsto time atTop atTop)
    (index : ∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a))
    (aligned : ∀ᶠ a in atTop, p.project (E.anchors.point a) = D.anchors.point (time a))
    {ρ : ℕ → ℝ} {order pw : ℕ} {powers : Powers}
    (bounds : L.Bounds (ρ ∘ R.referenceIndex) order powers none)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1) (hpw : powers.availableSource ≤ pw) :
    V.HitRoom I V.earlier ρ pw := by
  obtain ⟨c, hc, domain⟩ := R.ambientHit_room hits bounds unit hpw
  have room : RoomIn (R.ambientHit ∘ time) (V.hitScale ρ) pw
      (frozenSlice (fun j => V.retention.free j) (R.ambientHit ∘ time))
      I.field.core.realDomain := by
    rw [retain]
    refine ⟨c, hc, ?_⟩
    filter_upwards [ht.eventually domain] with i hi x hx
    apply hi
    exact ⟨by simpa only [Segment.hitScale, Function.comp_apply, index i] using hx.1, hx.2⟩
  have seq := V.earlier.tracks_anchors
  unfold Segment.HitRoom
  rw [funext (V.hitSlice_eq V.earlier rfl)]
  have alignedUnit : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1 := by
    filter_upwards [ht.eventually unit] with i hi
    rw [Segment.hitScale, Function.comp_apply, index i]
    exact hi
  refine room.recenter_ordinary (K := I.field.core) seq.2.1 ?_ alignedUnit
  obtain ⟨k₁, flow⟩ := Endpoint.inputAt_free V.earlier
  obtain ⟨k₂, back⟩ := Endpoint.inputAt_free (R.augmented.2.2.2.1.trans C.earlier)
  filter_upwards [aligned] with i hi j
  rw [Function.comp_apply, R.ambientHit_free]
  have h := back (D.anchors.point (time i)) (Fin.cast k₂ j)
  have projected := congrFun hi (Fin.natAdd D.n (Fin.cast k₂ j))
  rw [CommonInputs.project, Fin.append_right] at projected
  have u := flow (E.anchors.point i) (Fin.cast k₁ j)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at h u projected
  exact u.trans (projected.trans h.symm)

#print axioms start_room_of_tracking

end LiftRequest
#print axioms RoomIn.recenter_ordinary
end Hilbert16.CleanRoom
