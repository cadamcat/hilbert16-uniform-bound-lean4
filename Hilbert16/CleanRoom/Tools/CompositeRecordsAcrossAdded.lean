import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.CompositePointRecords
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
/-! # The inverse records across the added free scales of a member read through
a chain

A member read through a chain after a smaller member has small inverse records
across its added free scales when the smaller member has them at the same
scale: a value of the old free inputs of the member in its box, with a point of
its ball, reads back to a value of the old free inputs of the smaller member in
its box, with a point of its ball, at the same point of the final chart; the
original free inputs stay at the anchor. The free inputs which the chain adds
are moving coordinates of the member, and they read back as old free inputs of
the smaller member. Source: `05-elimination.tex:84–98,498–499,636–653,950–962`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

variable {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ}

/-- At the hits, the values of the old free inputs at the anchors are the
retained free inputs of the anchors of the final chart. -/
theorem frozenValue_at_hits (L : Layout C e r) (hits : C.Hits) (a : ℕ) (j : Fin X.k) :
    L.frozenValue a j = E.anchors.point a (Fin.natAdd E.n (C.oldFree j)) := by
  unfold frozenValue
  rw [← hits.exact_hit a]
  exact hits.explicit _ (E.anchors.admissible a) j

/-- A point assembled from a value of the old free inputs and a point within a
radius of the values at the anchors and of the anchor lies within that radius
of the anchor of the final chart. -/
theorem assembleAt_near (L : Layout C e r) (hits : C.Hits) (a : ℕ) {R : ℝ} (hR : 0 < R)
    {g : Space X.k} {z : Space (X.n + e)} (hz : dist z (L.anchor a) < R)
    (hg : ∀ j, dist (g j) (L.frozenValue a j) < R) :
    dist (L.assembleAt g z) (E.anchors.point a) < R := by
  rw [← L.assemble_anchor hits a]
  refine (dist_pi_lt_iff hR).mpr fun i => ?_
  obtain ⟨q, rfl⟩ := L.perm.surjective i
  induction q using Fin.addCases with
  | left p =>
    simp only [assembleAt, assemble, Equiv.symm_apply_apply, Fin.append_left]
    exact (dist_le_pi_dist z (L.anchor a) p).trans_lt hz
  | right j =>
    simp only [assembleAt, assemble, Equiv.symm_apply_apply, Fin.append_right]
    exact hg j

end Layout

section chain

variable {X J₁ D K E : Endpoint source} {V : Segment X J₁ E} {S : Segment D K E} {e r r' : ℕ}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A member read through a chain after a smaller member has small inverse
records across its added free scales, with the same powers, when the smaller
member has them at the same scale. -/
theorem Layout.composite_recordsAcrossAdded (M : Layout V e r) (L' : Layout S e r') (hitsV : V.Hits)
    (hitsS : S.Hits) (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) {φ : Fin X.k → Fin D.k}
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (perm : M.perm = (insertBijection e Q).trans L'.perm)
    (Θ : Space (D.n + D.k) → Space (X.n + X.k))
    (map : ∀ x ∈ E.field.core.realDomain, V.input x = Θ (S.input x))
    (dΘ : ∀ x ∈ E.field.core.realDomain, DifferentiableAt ℝ Θ (S.input x))
    (H : Space (D.n + D.k) → Space r) (dH : ∀ x ∈ E.field.core.realDomain, DifferentiableAt ℝ H (S.input x))
    (Pm : Space r' →L[ℝ] Space r)
    (recs : ∀ x ∈ E.field.core.realDomain, M.record x = H (S.input x) + Pm (L'.record x))
    {ρ ρ' : ℕ → ℝ} (same : ∀ᶠ a in atTop, ρ' a = ρ a) {π accuracy : ℕ}
    (lower : L'.RecordsAcrossAdded ρ' π accuracy) : M.RecordsAcrossAdded ρ π accuracy := by
  obtain ⟨c, K, hc, hK, ev⟩ := lower
  refine ⟨c, (‖Pm‖ + 1) * K, hc, by positivity, ?_⟩
  filter_upwards [ev, same] with a ha hs g hroot hbox z hz inside invM
  obtain ⟨invL, bound⟩ :=
    M.composite_point_records L' hitsS Q Qfree perm Θ map dΘ H dH Pm recs g z inside invM
  have hR : 0 < c * ρ a ^ π := dist_nonneg.trans_lt (mem_ball.mp hz)
  have near := M.assembleAt_near hitsV a hR (mem_ball.mp hz) hbox
  rw [← hs] at near
  have smaller := ha (fun j => M.assembleAt g z (Fin.natAdd E.n (S.oldFree j)))
    (fun j₀ => ?_) (fun j' => ?_) (fun p => M.assembleAt g z (L'.perm (Fin.castAdd D.k p))) ?_
    (by rw [L'.assembleAt_readBack]; exact inside) invL
  · have nonneg : 0 ≤ K * ρ' a ^ accuracy := (norm_nonneg _).trans smaller
    calc ‖M.pointRecords g z‖ ≤ ‖Pm‖ * (K * ρ' a ^ accuracy) :=
          bound.trans (mul_le_mul_of_nonneg_left smaller (norm_nonneg _))
      _ ≤ (‖Pm‖ + 1) * (K * ρ' a ^ accuracy) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) nonneg
      _ = (‖Pm‖ + 1) * K * ρ a ^ accuracy := by rw [hs, mul_assoc]
  · -- the original free inputs stay at the anchor
    change M.assembleAt g z (Fin.natAdd E.n (S.oldFree (D.oldFree j₀))) = L'.frozenValue a (D.oldFree j₀)
    rw [L'.frozenValue_at_hits hitsS, S.retained_original, ← V.retained_original, ← M.old]
    simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_right]
    rw [hroot j₀, M.frozenValue_at_hits hitsV, M.old]
  · change dist (M.assembleAt g z (Fin.natAdd E.n (S.oldFree j'))) (L'.frozenValue a j') < c * ρ' a ^ π
    rw [L'.frozenValue_at_hits hitsS]
    exact (dist_le_pi_dist _ _ _).trans_lt near
  · refine mem_ball.mpr ((dist_pi_lt_iff (dist_nonneg.trans_lt near)).mpr fun p => ?_)
    exact (dist_le_pi_dist (M.assembleAt g z) (E.anchors.point a) _).trans_lt near

end chain

#print axioms Layout.frozenValue_at_hits
#print axioms Layout.assembleAt_near
#print axioms Layout.composite_recordsAcrossAdded

end Hilbert16.CleanRoom
