import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapLeftInverse
import Hilbert16.Blueprint.Pending.RequirementMapMono
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionPlan
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
/-!
# Requests along the ordinary zero section

A later request of the zero section is realized by the old request that keeps
the old words, adds the thickened new words and uses the intersection of the
old ordinary room with the thickened new room. Pulling back along the section
is monotone for refinement and for later extensions.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.OrdinaryProducers

variable {m n k : ℕ}

/-- The intersection of two ordinary rooms. -/
def interRoom {N : ℕ} {b : Space N} (A B : OrdinaryRoom N b) : OrdinaryRoom N b where
  smaller := A.smaller ∩ B.smaller
  larger := A.larger ∩ B.larger
  smaller_open := A.smaller_open.inter B.smaller_open
  larger_open := A.larger_open.inter B.larger_open
  smaller_convex := A.smaller_convex.inter B.smaller_convex
  larger_convex := A.larger_convex.inter B.larger_convex
  contains_germ := ⟨A.contains_germ, B.contains_germ⟩
  compact_closure := A.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  larger_compact_closure := A.larger_compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  closure_inside := fun _ hx =>
    ⟨A.closure_inside (closure_mono inter_subset_left hx),
      B.closure_inside (closure_mono inter_subset_right hx)⟩
  slack := min A.slack B.slack
  slack_positive := lt_min A.slack_positive B.slack_positive
  slack_ball := fun x hx =>
    subset_inter
      ((ball_subset_ball (min_le_left _ _)).trans
        (A.slack_ball x (closure_mono inter_subset_left hx)))
      ((ball_subset_ball (min_le_right _ _)).trans
        (B.slack_ball x (closure_mono inter_subset_right hx)))

theorem pullback_refines {A B : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : A.Refines B) : (pullbackPacketRequest A).Refines (pullbackPacketRequest B) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ := h
  refine ⟨h1, h2, fun w hw => ?_, h4, h5, h6, h7, h8, h9, h10, h11, fun z hz => hs hz,
    fun z hz => hl hz, requirements_map_preimage_mono _ hreq⟩
  change w ∈ pullbackDerivativeWords n k _
  exact (mem_pullbackDerivativeWords _ w).2 (h3 ((mem_pullbackDerivativeWords _ w).1 hw))

theorem laterExtension_pullback {A B : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : LaterRequestExtension A B) :
    LaterRequestExtension (pullbackPacketRequest A) (pullbackPacketRequest B) := by
  obtain ⟨href, hjoin, hbuf, hsafe, hcollar, hnorm⟩ := h
  exact ⟨pullback_refines href, hjoin, hbuf, hsafe, hcollar, hnorm⟩

/-! ### Thickening with fixed radii -/

theorem norm_last_le_dist (x y : ComplexSpace (n + 1)) :
    ‖y (Fin.last n) - x (Fin.last n)‖ ≤ dist y x := by
  rw [dist_eq_norm]
  simpa [Pi.sub_apply] using norm_le_pi_norm (y - x) (Fin.last n)

theorem dist_projection_le (x y : ComplexSpace (n + 1)) :
    dist (complexOrdinaryProjection n y) (complexOrdinaryProjection n x) ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.map_sub (complexOrdinaryProjection n) y x]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [complexOrdinaryProjection_apply] using norm_le_pi_norm (y - x) j.castSucc

/-- A lower ordinary room thickened by the inserted coordinate with fixed radii. -/
def thickRoom (R : OrdinaryRoom n 0) : OrdinaryRoom (n + 1) 0 where
  smaller := thickenedOrdinarySet n R.smaller 1
  larger := thickenedOrdinarySet n R.larger 2
  smaller_open := thickenedOrdinarySet_open n R.smaller_open 1
  larger_open := thickenedOrdinarySet_open n R.larger_open 2
  smaller_convex := thickenedOrdinarySet_convex n R.smaller_convex 1
  larger_convex := thickenedOrdinarySet_convex n R.larger_convex 2
  contains_germ := by
    have hzero : complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)) =
        fun j => ((0 : Space (n + 1)) j : ℂ) := by
      rw [complexOrdinarySection_ofReal, ordinaryZeroSection_zero]
    rw [← hzero]
    refine ⟨?_, ?_⟩
    · rw [complexOrdinaryProjection_section]
      exact R.contains_germ
    · rw [complexOrdinarySection_last, norm_zero]
      exact one_pos
  compact_closure := by
    rw [isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_closure, ?_⟩
    obtain ⟨r, hr⟩ :=
      (isBounded_iff_subset_closedBall (0 : ComplexSpace n)).1 R.compact_closure.isBounded
    refine (isBounded_iff_subset_closedBall (0 : ComplexSpace (n + 1))).2 ⟨max r 1, ?_⟩
    intro z hz
    have hzmem := thickenedOrdinarySet_closure_subset n R.smaller 1 hz
    rw [mem_closedBall, dist_eq_norm, sub_zero,
      pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_right r 1))]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hlast : ‖z (Fin.last n)‖ ≤ 1 := by
        simpa [lastOrdinaryCoordinate_apply, mem_closedBall, dist_eq_norm, sub_zero]
          using hzmem.2
      exact hlast.trans (le_max_right _ _)
    · have hproj : complexOrdinaryProjection n z ∈ closedBall (0 : ComplexSpace n) r :=
        hr hzmem.1
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hproj
      have hi : ‖z i.castSucc‖ ≤ r := by
        have hcoord := norm_le_pi_norm (complexOrdinaryProjection n z) i
        simpa [complexOrdinaryProjection_apply] using hcoord.trans hproj
      exact hi.trans (le_max_left _ _)
  larger_compact_closure := by
    rw [isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_closure, ?_⟩
    obtain ⟨r, hr⟩ :=
      (isBounded_iff_subset_closedBall (0 : ComplexSpace n)).1 R.larger_compact_closure.isBounded
    refine (isBounded_iff_subset_closedBall (0 : ComplexSpace (n + 1))).2 ⟨max r 2, ?_⟩
    intro z hz
    have hzmem := thickenedOrdinarySet_closure_subset n R.larger 2 hz
    rw [mem_closedBall, dist_eq_norm, sub_zero,
      pi_norm_le_iff_of_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right r 2))]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hlast : ‖z (Fin.last n)‖ ≤ 2 := by
        simpa [lastOrdinaryCoordinate_apply, mem_closedBall, dist_eq_norm, sub_zero]
          using hzmem.2
      exact hlast.trans (le_max_right _ _)
    · have hproj : complexOrdinaryProjection n z ∈ closedBall (0 : ComplexSpace n) r :=
        hr hzmem.1
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hproj
      have hi : ‖z i.castSucc‖ ≤ r := by
        have hcoord := norm_le_pi_norm (complexOrdinaryProjection n z) i
        simpa [complexOrdinaryProjection_apply] using hcoord.trans hproj
      exact hi.trans (le_max_left _ _)
  closure_inside := by
    intro z hz
    have hzmem := thickenedOrdinarySet_closure_subset n R.smaller 1 hz
    refine ⟨R.closure_inside hzmem.1, ?_⟩
    have hlast : ‖z (Fin.last n)‖ ≤ 1 := by
      simpa [lastOrdinaryCoordinate_apply, mem_closedBall, dist_eq_norm, sub_zero]
        using hzmem.2
    linarith
  slack := min R.slack 1
  slack_positive := lt_min R.slack_positive one_pos
  slack_ball := by
    intro x hx y hy
    have hxmem := thickenedOrdinarySet_closure_subset n R.smaller 1 hx
    have hyx : dist y x < min R.slack 1 := hy
    refine ⟨R.slack_ball _ hxmem.1
      ((dist_projection_le x y).trans_lt (hyx.trans_le (min_le_left _ _))), ?_⟩
    have hdiff := (norm_last_le_dist x y).trans_lt (hyx.trans_le (min_le_right _ _))
    have hxlast : ‖x (Fin.last n)‖ ≤ 1 := by
      simpa [lastOrdinaryCoordinate_apply, mem_closedBall, dist_eq_norm, sub_zero]
        using hxmem.2
    calc ‖y (Fin.last n)‖ = ‖y (Fin.last n) - x (Fin.last n) + x (Fin.last n)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖y (Fin.last n) - x (Fin.last n)‖ + ‖x (Fin.last n)‖ := norm_add_le _ _
      _ < 2 := by linarith

theorem section_mem_thickened {S : Set (ComplexSpace n)} {r : ℝ} (hr : 0 < r)
    (x : ComplexSpace n) :
    complexOrdinarySection n x ∈ thickenedOrdinarySet n S r ↔ x ∈ S := by
  constructor
  · intro h
    simpa [complexOrdinaryProjection_section] using h.1
  · intro h
    refine ⟨by rw [complexOrdinaryProjection_section]; exact h, ?_⟩
    rw [complexOrdinarySection_last, norm_zero]
    exact hr

/-- A lower request sent to the old dimension with the fixed-radius room. -/
def thickRequest (R : PacketRequest m n k (0 : Space n)) :
    PacketRequest m (n + 1) k (0 : Space (n + 1)) :=
  { thickenPacketRequest R with ordinary := thickRoom R.ordinary }

theorem mem_thick_derivatives (R : PacketRequest m n k (0 : Space n))
    (w : List (ComplexDerivativeSlot (n + k))) :
    embedZeroSectionWord n k w ∈ (thickRequest R).derivatives ↔ w ∈ R.derivatives :=
  mem_thicken_derivatives R w

theorem thickRequest_refines {L R : PacketRequest m n k (0 : Space n)} (h : L.Refines R) :
    (thickRequest L).Refines (thickRequest R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ := h
  exact ⟨h1, h2, Finset.map_subset_map.mpr h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun z hz => ⟨hs hz.1, hz.2⟩, fun z hz => ⟨hl hz.1, hz.2⟩, requirements_map_preimage_mono _ hreq⟩

theorem thickRequest_growthExtension {L R : PacketRequest m n k (0 : Space n)}
    (h : L.GrowthExtension R) : (thickRequest L).GrowthExtension (thickRequest R) where
  refines := thickRequest_refines h.refines
  retainedJoins := h.retainedJoins
  derivatives := Finset.map_subset_map.mpr h.derivatives
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

theorem pullback_refines_of_thick (R : PacketRequest m n k (0 : Space n))
    (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) (h : (thickRequest R).Refines W) :
    R.Refines (pullbackPacketRequest W) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ := h
  refine ⟨h1, h2, fun w hw => ?_, h4, h5, h6, h7, h8, h9, h10, h11, fun z hz => ?_,
    fun z hz => ?_, requirements_mem_map_preimage_of_leftInverse (complexOrdinarySection n)
      (complexOrdinaryProjection n) (complexOrdinaryProjection_section n) hreq⟩
  · change w ∈ pullbackDerivativeWords n k _
    exact (mem_pullbackDerivativeWords _ w).2 (h3 ((mem_thick_derivatives R w).2 hw))
  · exact (section_mem_thickened one_pos z).1 (hs hz)
  · exact (section_mem_thickened two_pos z).1 (hl hz)

/-- The old request realizing a later request of the zero section; it keeps the old request's
ordinary domain requirements and adds the thickened ones of the later request. -/
def sectionJoinRequest (W : PacketRequest m (n + 1) k (0 : Space (n + 1)))
    (R' : PacketRequest m n k (0 : Space n)) : PacketRequest m (n + 1) k (0 : Space (n + 1)) :=
  { thickenPacketRequest R' with
    derivatives := W.derivatives ∪ (thickenPacketRequest R').derivatives
    derivatives_sublist := by
      intro w hw v hv
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (W.derivatives_sublist w h v hv)
      · exact Finset.mem_union_right _ ((thickenPacketRequest R').derivatives_sublist w h v hv)
    ordinary := interRoom W.ordinary (thickRoom R'.ordinary)
    ordinaryDomainRequirements :=
      W.ordinaryDomainRequirements ++ (thickenPacketRequest R').ordinaryDomainRequirements }

theorem laterExtension_sectionJoin {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {R' : PacketRequest m n k (0 : Space n)}
    (h : LaterRequestExtension (pullbackPacketRequest W) R') :
    LaterRequestExtension W (sectionJoinRequest W R') := by
  obtain ⟨⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩, hjoin, hbuf, hsafe, hcollar, hnorm⟩ :=
    h
  exact ⟨⟨h1, h2, Finset.subset_union_left, h4, h5, h6, h7, h8, h9, h10, h11,
    fun _ hz => hz.1, fun _ hz => hz.1, fun _ hU => List.mem_append_left _ hU⟩, hjoin, hbuf, hsafe,
    hcollar, hnorm⟩

theorem refines_pullback_sectionJoin (W : PacketRequest m (n + 1) k (0 : Space (n + 1)))
    (R' : PacketRequest m n k (0 : Space n)) :
    R'.Refines (pullbackPacketRequest (sectionJoinRequest W R')) := by
  refine ⟨fun _ h => h, fun _ h => h, fun w hw => ?_, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, fun _ h => h, le_rfl, le_rfl, le_rfl, fun z hz => ?_, fun z hz => ?_,
    requirements_mem_map_preimage_of_leftInverse (complexOrdinarySection n)
      (complexOrdinaryProjection n) (complexOrdinaryProjection_section n)
      fun _ h => List.mem_append_right _ h⟩
  · change w ∈ pullbackDerivativeWords n k _
    exact (mem_pullbackDerivativeWords _ w).2
      (Finset.mem_union_right _ ((mem_thicken_derivatives R' w).2 hw))
  · exact (section_mem_thickened one_pos z).1 hz.2
  · exact (section_mem_thickened two_pos z).1 hz.2

/-- A growth extension of a later lower request thickens to a growth extension
of the old request realizing it. -/
theorem thick_growthExtension_sectionJoin {L R' : PacketRequest m n k (0 : Space n)}
    (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) (h : L.GrowthExtension R') :
    (thickRequest L).GrowthExtension (sectionJoinRequest W R') where
  refines := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ := h.refines
    exact ⟨h1, h2, (Finset.map_subset_map.mpr h3).trans Finset.subset_union_right, h4, h5, h6,
      h7, h8, h9, h10, h11, fun z hz => ⟨hs hz.2.1, hz.2.2⟩, fun z hz => ⟨hl hz.2.1, hz.2.2⟩,
      fun U hU => List.mem_append_right _ (requirements_map_preimage_mono _ hreq U hU)⟩
  retainedJoins := h.retainedJoins
  derivatives := (Finset.map_subset_map.mpr h.derivatives).trans Finset.subset_union_right
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

end Hilbert16.OrdinaryPacketPackages
