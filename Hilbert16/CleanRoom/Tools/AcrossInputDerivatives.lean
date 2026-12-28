import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.OrdinaryGrowth
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Tools.CompositeRecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.LayoutTangentAt
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Input derivatives in a room across the added free scales

The chronological input map has bounded first and second derivatives on
admitted points that track the anchors. A power ball in the original free
slice is convex, so its first derivative varies at most linearly with the
ambient displacement. Source: `05-elimination.tex:120–131,495–506,935–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)
  {ρ : ℕ → ℝ} {π : ℕ}

private theorem input_derivatives_on {a : ℕ → Space (E.n + E.k)} {l : ℕ} {fr : Fin l → Fin E.k}
    (track : Tracks E.anchors.point E.b a id)
    (domain : RoomIn a ρ π (frozenSlice fr a) E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      let S := region a ρ π (frozenSlice fr a) c i
      S ⊆ E.field.core.realDomain ∧
        (∀ x ∈ S, ‖fderiv ℝ C.atStart x‖ ≤ K) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ C.atStart x - fderiv ℝ C.atStart y‖ ≤ K * dist x y := by
  obtain ⟨d, hd, admitted⟩ := domain
  have nonneg := unit.mono fun _ u => u.1.le
  have grow (j : Fin (I.n + I.k)) : GrowDIn a ρ π (frozenSlice fr a) 2 0
      (fun _ x => C.atStart x j) := by
    refine growDIn_of_tracking track.2.1 (fun _ _ tr dom => ?_) ⟨d, hd, admitted⟩
      (unit.mono fun _ u => ⟨u.1.le, u.2⟩)
    exact (C.earlier.jets_along (track.trans tr) dom 2).apply j
  obtain ⟨c, K, hc, hK, bound⟩ := GrowDIn.uniform grow nonneg
  refine ⟨min c d, K, lt_min hc hd, hK, ?_⟩
  filter_upwards [bound, admitted, unit] with i hi ha hu
  let S := region a ρ π (frozenSlice fr a) (min c d) i
  have convex : Convex ℝ S := (convex_ball _ _).inter (frozenSlice_convex _ _ i)
  have jets (x : Space (E.n + E.k)) (hx : x ∈ S) :
      ContDiffAt ℝ 2 C.atStart x ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j C.atStart x‖ ≤ K := by
    have read := hi x (mem_region_of_le (pow_nonneg hu.1.le _) (min_le_left _ _) hx)
    have smooth : ContDiffAt ℝ 2 C.atStart x := contDiffAt_pi.mpr fun l => (read l).1
    exact ⟨smooth, fun j low high => norm_iteratedFDeriv_pi_le (smooth.of_le (by exact_mod_cast high))
      hK.le fun l => by simpa only [pow_zero, mul_one] using (read l).2 j low high⟩
  refine ⟨?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · intro x hx
    have near := mem_region_of_le (pow_nonneg hu.1.le _) (min_le_right _ _) hx
    exact ha near
  · rw [← norm_iteratedFDeriv_one]
    exact (jets x hx).2 1 le_rfl (by decide)
  · rw [dist_eq_norm]
    exact convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((jets z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one (f := fderiv ℝ C.atStart), norm_iteratedFDeriv_fderiv]
        exact (jets z hz).2 2 (by decide) le_rfl) hy hx

/-- The ambient point at the independent anchor and its frozen values. -/
def assembledAnchor (i : ℕ) : Space (E.n + E.k) := L.assemble i (L.anchor i)

theorem assembledAnchor_tracks : Tracks E.anchors.point E.b L.assembledAnchor id := by
  apply Tracks.of_sub E.anchors.ordinary_converges
  have sub := C.earlier.tracks_anchors.tendsto_sub I.anchors.ordinary_converges
  have projected := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
    C.initial.project_anchors
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using sub.norm)
  filter_upwards [projected] with i hi
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  induction j using Fin.addCases with
  | left j =>
    simp only [Pi.sub_apply, assembledAnchor, assemble, Equiv.symm_apply_apply, Fin.append_left,
      anchor, sub_self, norm_zero, norm_nonneg]
  | right j =>
    have free := congrFun hi (Fin.natAdd X.n j)
    change C.retention.project (I.anchors.point (I.indexAt E C.earlier i)) (Fin.natAdd X.n j) = _ at free
    rw [Retention.project, Fin.append_right] at free
    have read := C.read_added_free (E.anchors.point i) (C.retention.free j)
    change C.atStart (E.anchors.point i) (Fin.natAdd I.n (C.retention.free j)) =
      E.anchors.point i (Fin.natAdd E.n (C.oldFree j)) at read
    change ‖L.assembledAnchor i (L.perm (Fin.natAdd (X.n + e) j)) -
      E.anchors.point i (L.perm (Fin.natAdd (X.n + e) j))‖ ≤ _
    have atFree : L.assembledAnchor i (L.perm (Fin.natAdd (X.n + e) j)) = L.frozenValue i j := by
      simp only [assembledAnchor, assemble, Equiv.symm_apply_apply, Fin.append_right, frozenValue]
    rw [atFree, L.old j, ← read]
    change ‖X.anchors.point (C.index i) (Fin.natAdd X.n j) -
      C.atStart (E.anchors.point i) (Fin.natAdd I.n (C.retention.free j))‖ ≤ _
    rw [Segment.index, ← free, norm_sub_rev]
    exact norm_le_pi_norm ((I.inputAt E C.earlier ∘ E.anchors.point) i -
      I.anchors.point (I.indexAt E C.earlier i)) (Fin.natAdd I.n (C.retention.free j))

theorem input_derivatives_across (room : L.RoomAcrossAdded ρ π)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      let S := region L.assembledAnchor ρ π (frozenSlice E.oldFree L.assembledAnchor) c i
      S ⊆ E.field.core.realDomain ∧
        (∀ x ∈ S, ‖fderiv ℝ C.atStart x‖ ≤ K) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ C.atStart x - fderiv ℝ C.atStart y‖ ≤ K * dist x y := by
  have domain : RoomIn L.assembledAnchor ρ π (frozenSlice E.oldFree L.assembledAnchor)
      E.field.core.realDomain := by
    obtain ⟨d, hd, valid⟩ := room
    refine ⟨d, hd, ?_⟩
    filter_upwards [valid] with i hi x hx
    have assembledFree (j : Fin X.k) : L.assembledAnchor i (Fin.natAdd E.n (C.oldFree j)) = L.frozenValue i j := by
      rw [← L.old]
      simp only [assembledAnchor, assemble, Equiv.symm_apply_apply, Fin.append_right, frozenValue]
    have assembledOrd (j : Fin (X.n + e)) : L.assembledAnchor i (L.perm (Fin.castAdd X.k j)) = L.anchor i j := by
      simp only [assembledAnchor, assemble, Equiv.symm_apply_apply, Fin.append_left]
    rw [← L.assembleAt_coordinates x]
    refine hi _ (fun j => ?_) (fun j => ?_) _ (mem_ball.mpr ?_)
    · rw [← assembledFree, C.retained_original]
      exact hx.2 j
    · rw [← assembledFree]
      exact (dist_le_pi_dist _ _ _).trans_lt hx.1
    · refine ((dist_pi_le_iff dist_nonneg).mpr fun j => ?_).trans_lt hx.1
      rw [← assembledOrd]
      exact dist_le_pi_dist x (L.assembledAnchor i) _
  exact input_derivatives_on L.assembledAnchor_tracks domain unit

theorem tangentAt_eq_comp {g : Space X.k} {z : Space (X.n + e)}
    (inside : L.assembleAt g z ∈ E.field.core.realDomain) :
    L.tangentAt g z = (fderiv ℝ C.atStart (L.assembleAt g z)) ∘L L.assembleLinear :=
  ((C.earlier.analytic_input _ inside).differentiableAt.hasFDerivAt.comp z
    (L.hasFDerivAt_assembleAt g z)).fderiv

theorem assembleAt_near_assembledAnchor (i : ℕ) {R : ℝ} (hR : 0 < R)
    {g : Space X.k} {z : Space (X.n + e)} (hz : dist z (L.anchor i) < R)
    (hg : ∀ j, dist (g j) (L.frozenValue i j) < R) :
    dist (L.assembleAt g z) (L.assembledAnchor i) < R := by
  refine (dist_pi_lt_iff hR).mpr fun j => ?_
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  induction j using Fin.addCases with
  | left j =>
    simpa only [assembledAnchor, assembleAt, assemble, Equiv.symm_apply_apply, Fin.append_left] using
      (dist_le_pi_dist z (L.anchor i) j).trans_lt hz
  | right j =>
    simpa only [assembledAnchor, assembleAt, assemble, Equiv.symm_apply_apply, Fin.append_right, frozenValue] using hg j

theorem assembleAt_mem_root_region (i : ℕ) {c : ℝ} {g : Space X.k}
    {z : Space (X.n + e)} (hroot : ∀ j, g (X.oldFree j) = L.frozenValue i (X.oldFree j))
    (hbox : ∀ j, dist (g j) (L.frozenValue i j) < c * ρ i ^ π)
    (hz : z ∈ ball (L.anchor i) (c * ρ i ^ π)) :
    L.assembleAt g z ∈ region L.assembledAnchor ρ π (frozenSlice E.oldFree L.assembledAnchor) c i := by
  refine ⟨L.assembleAt_near_assembledAnchor i (dist_nonneg.trans_lt (mem_ball.mp hz)) (mem_ball.mp hz) hbox, ?_⟩
  intro j
  change L.assembleAt g z (Fin.natAdd E.n (E.oldFree j)) = L.assembledAnchor i (Fin.natAdd E.n (E.oldFree j))
  rw [← C.retained_original j, ← L.old]
  simp only [assembledAnchor, assembleAt, assemble, Equiv.symm_apply_apply, Fin.append_right]
  exact hroot j

theorem assembleAt_dist_free (g g' : Space X.k) (z : Space (X.n + e)) :
    dist (L.assembleAt g z) (L.assembleAt g' z) ≤ dist g g' := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  induction i using Fin.addCases with
  | left i =>
    simp only [assembleAt, Equiv.symm_apply_apply, Fin.append_left, dist_self, dist_nonneg]
  | right j =>
    simpa only [assembleAt, Equiv.symm_apply_apply, Fin.append_right] using dist_le_pi_dist g g' j

#print axioms assembledAnchor_tracks
#print axioms input_derivatives_across
#print axioms tangentAt_eq_comp
#print axioms assembleAt_mem_root_region
#print axioms assembleAt_dist_free

end Hilbert16.CleanRoom.Layout
