import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixConsequences
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Power neighborhoods of all the added inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I}

theorem Endpoint.Earlier.atStep (h : I.Earlier E) :
    E.atStep I.instructions.length = I := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · simp [Endpoint.atStep, Endpoint.instructions]
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    simp [Endpoint.atStep, Endpoint.instructions, E.ordered i p hi, hi]

theorem Segment.stage_zero (C : Segment X I E) : C.stage 0 = I := by
  unfold stage
  rw [show C.boundary 0 = I.instructions.length by simp [boundary]]
  exact C.earlier.atStep

namespace Layout

/-- Transport of the physical hit also gives the fixed coordinates
needed to assemble the prefix point. Source: `05-elimination.tex:383–400,660–673`. -/
theorem assemble_transport {Z : Endpoint source} {B : Segment X I Z} (L : Layout B e r) (tail : Z.Earlier E)
    (clock : B.clock = C.clock) (hits : C.Hits)
    (maps : ∀ a, B.input (Z.inputAt E tail (E.anchors.point a)) = C.input (E.anchors.point a))
    (a : ℕ) :
    let q := Z.inputAt E tail (E.anchors.point a)
    L.assemble (Z.indexAt E tail a) (fun l => q (L.perm (Fin.castAdd X.k l))) = q := by
  let q := Z.inputAt E tail (E.anchors.point a)
  change L.assemble (Z.indexAt E tail a) (fun l => q (L.perm (Fin.castAdd X.k l))) = q
  have index : B.index (Z.indexAt E tail a) = C.index a := by
    change B.clock (I.indexAt Z B.earlier (Z.indexAt E tail a)) = C.clock (I.indexAt E C.earlier a)
    rw [clock]
    exact congrArg C.clock ((congrFun (Endpoint.indexAt_trans B.earlier tail) a).symm)
  have exact_hit : B.input q = X.anchors.point (C.index a) := (maps a).trans (hits.exact_hit a)
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free B.earlier
  funext l
  obtain ⟨l, rfl⟩ := L.perm.surjective l
  simp only [assemble, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => Fin.append_left _ _ _) (fun j => ?_) l
  rw [Fin.append_right, index, ← exact_hit, L.old]
  change B.retention.project (I.inputAt Z B.earlier q) (Fin.natAdd X.n j) = _
  rw [Retention.project, Fin.append_right]
  simpa only [Segment.oldFree, Fin.cast_cast, Fin.cast_eq_self] using
    flow q (Fin.cast hk (B.retention.free j))

/-- Membership on a cut ball, with the old free coordinates fixed at
their transported values. Source: `05-elimination.tex:495–506,653–673`. -/
theorem includes_at (L : Layout C e r) (a : ℕ) {z : Space (X.n + e)} {rad : ℝ}
    (cover : ball z rad ⊆ L.domain a) {h : Space (E.n + E.k)} (center : L.assemble a z = h)
    {x : Space (E.n + E.k)} (near : dist x h < rad)
    (fixed : ∀ j, x (Fin.natAdd E.n (C.oldFree j)) = h (Fin.natAdd E.n (C.oldFree j))) :
    x ∈ E.field.core.realDomain := by
  let w : Space (X.n + e) := fun i => x (L.perm (Fin.castAdd X.k i))
  have pos := dist_nonneg.trans_lt near
  have inside : w ∈ ball z rad := by
    refine mem_ball.mpr ((dist_pi_lt_iff pos).mpr fun i => ?_)
    have eq := congrFun center (L.perm (Fin.castAdd X.k i))
    simp only [assemble, Equiv.symm_apply_apply, Fin.append_left] at eq
    rw [eq]
    exact (dist_pi_lt_iff pos).mp near (L.perm (Fin.castAdd X.k i))
  have eq : L.assemble a w = x := by
    funext j
    obtain ⟨j,rfl⟩ := L.perm.surjective j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [assemble, w]
    · have value := congrFun center (L.perm (Fin.natAdd (X.n + e) i))
      simp only [assemble, Equiv.symm_apply_apply, Fin.append_right] at value ⊢
      rw [value, L.old, fixed]
  have member : L.assemble a w ∈ E.field.core.realDomain := cover inside
  rwa [eq] at member

end Layout

/-- All current inputs except the original free ones are covered
by the source ball. This includes added free records in absolute
coordinates. Source: `05-elimination.tex:84–98,495–506,653–673`. -/
theorem Layout.includes_ball (L : Layout C e r) (center : Segment.centered L)
    (a : ℕ) {rad : ℝ} (cover : ball (L.anchor a) rad ⊆ L.domain a)
    (x : Space (E.n + E.k)) (near : dist x (E.anchors.point a) < rad)
    (fixed : ∀ j, x (Fin.natAdd E.n (C.oldFree j)) =
      E.anchors.point a (Fin.natAdd E.n (C.oldFree j))) :
    x ∈ E.field.core.realDomain :=
  L.includes_at a cover (center a) near fixed

/-- The initial power domain holds at the selected final anchors
transported back to the start, including any adjustment.
Source: `05-elimination.tex:389–400,425–435,495–526,649–673`. -/
theorem PrefixInvariant.initial_ball {ρ : ℕ → ℝ} {order : ℕ}
    (h : PrefixInvariant C D ρ order) :
    RoomIn (C.atStart ∘ E.anchors.point) (C.hitScale ρ) (D.powers 0).availableSource
      (frozenSlice (fun j => C.retention.free j) (C.atStart ∘ E.anchors.point)) I.field.core.realDomain := by
  have completed := (h.2.2.2.1 0 (Nat.zero_le _)).1
  unfold Segment.Completed at completed
  rw [C.stage_zero] at completed
  obtain ⟨B, tail, retain, _, _, _, _, _, L, center, _, _, bounds⟩ := completed
  obtain ⟨c, _, pos, _, cover⟩ := bounds
  refine ⟨c, pos, ?_⟩
  filter_upwards [cover, center] with a ha hc x hx
  refine L.includes_at (I.indexAt E tail a) ha.1 hc hx.1 ?_
  intro j
  have eq : B.oldFree j = C.retention.free j :=
    congrArg (fun r : Retention X I => r.free j) retain
  rw [eq]
  exact hx.2 j

/-- Shrinking the free room so that every power neighborhood of
some additional input is lost cofinally on the selected sequence
contradicts the initial prefix assertion. Source: `05-elimination.tex:495–526,649–673`. -/
theorem PrefixInvariant.excludes_thin_room {ρ : ℕ → ℝ} {order : ℕ}
    (h : PrefixInvariant C D ρ order)
    (thin : ∀ N : ℕ, ∀ c : ℝ, 0 < c → ∃ᶠ a in atTop,
      ∃ x ∈ region (C.atStart ∘ E.anchors.point) (C.hitScale ρ) N
        (frozenSlice (fun j => C.retention.free j) (C.atStart ∘ E.anchors.point)) c a,
        x ∉ I.field.core.realDomain) : False := by
  obtain ⟨c, pos, room⟩ := h.initial_ball
  apply thin (D.powers 0).availableSource c pos
  filter_upwards [room] with a ha
  rintro ⟨x, hx, hout⟩
  exact hout (ha hx)

#print axioms Layout.boundsAt_self
#print axioms Layout.assemble_transport
#print axioms Layout.includes_at
#print axioms PrefixInvariant.excludes_thin_room
#print axioms Layout.includes_ball
#print axioms PrefixInvariant.initial_ball

end Hilbert16.CleanRoom
