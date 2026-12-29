import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OrdinaryProducers.SectionPullback
/-!
# Ordinary rooms along the zero section

The preimage of an ordinary room under the zero section is an ordinary room
in the lower dimension: the section is a linear isometry, so slack balls and
compact closures survive. A lower room thickens to an ordinary room one
dimension higher by allowing the inserted coordinate a positive width.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

variable {n : ℕ}

theorem complexOrdinarySection_last (n : ℕ) (x : ComplexSpace n) :
    complexOrdinarySection n x (Fin.last n) = 0 := by
  simp [complexOrdinarySection_apply, Fin.snoc_last]

theorem complexOrdinarySection_norm (n : ℕ) (x : ComplexSpace n) :
    ‖complexOrdinarySection n x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [complexOrdinarySection_last, norm_zero]
    · have hi : complexOrdinarySection n x i.castSucc = x i := by
        simp [complexOrdinarySection_apply, Fin.snoc_castSucc]
      simpa [hi] using norm_le_pi_norm x i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hi : x i = complexOrdinarySection n x i.castSucc := by
      simp [complexOrdinarySection_apply, Fin.snoc_castSucc]
    simpa [hi] using norm_le_pi_norm (complexOrdinarySection n x) i.castSucc

theorem complexOrdinarySection_dist (n : ℕ) (x y : ComplexSpace n) :
    dist (complexOrdinarySection n x) (complexOrdinarySection n y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm,
    ← ContinuousLinearMap.map_sub (complexOrdinarySection n) x y]
  exact complexOrdinarySection_norm n (x - y)

/-- The ordinary room cut out by the zero section. -/
def pullbackOrdinaryRoom {n : ℕ} (R : OrdinaryRoom (n + 1) 0) : OrdinaryRoom n 0 where
  smaller := complexOrdinarySection n ⁻¹' R.smaller
  larger := complexOrdinarySection n ⁻¹' R.larger
  smaller_open := R.smaller_open.preimage (complexOrdinarySection n).continuous
  larger_open := R.larger_open.preimage (complexOrdinarySection n).continuous
  smaller_convex := by
    intro x hx y hy a b ha hb hab
    change complexOrdinarySection n (a • x + b • y) ∈ R.smaller
    have hlin : complexOrdinarySection n (a • x + b • y) =
        a • complexOrdinarySection n x + b • complexOrdinarySection n y := by
      funext j
      rw [complexOrdinarySection_apply, Pi.add_apply, Pi.smul_apply,
        complexOrdinarySection_apply, complexOrdinarySection_apply]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply]
    rw [hlin]
    exact R.smaller_convex hx hy ha hb hab
  larger_convex := by
    intro x hx y hy a b ha hb hab
    change complexOrdinarySection n (a • x + b • y) ∈ R.larger
    have hlin : complexOrdinarySection n (a • x + b • y) =
        a • complexOrdinarySection n x + b • complexOrdinarySection n y := by
      funext j
      rw [complexOrdinarySection_apply, Pi.add_apply, Pi.smul_apply,
        complexOrdinarySection_apply, complexOrdinarySection_apply]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply]
    rw [hlin]
    exact R.larger_convex hx hy ha hb hab
  contains_germ := by
    show complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)) ∈ R.smaller
    rw [complexOrdinarySection_ofReal, ordinaryZeroSection_zero]
    exact R.contains_germ
  compact_closure := by
    rw [isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_closure, ?_⟩
    obtain ⟨r, hr⟩ :=
      (isBounded_iff_subset_closedBall (0 : ComplexSpace (n + 1))).1
        R.compact_closure.isBounded
    have hpre : complexOrdinarySection n ⁻¹' closure R.smaller ⊆ closedBall 0 r := by
      intro x hx
      have hx0 : complexOrdinarySection n x ∈ closedBall (0 : ComplexSpace (n + 1)) r := hr hx
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hx0 ⊢
      simpa [complexOrdinarySection_norm] using hx0
    have hcl : closure (complexOrdinarySection n ⁻¹' R.smaller) ⊆
        complexOrdinarySection n ⁻¹' closure R.smaller := by
      apply closure_minimal
      · exact preimage_mono subset_closure
      · exact isClosed_closure.preimage (complexOrdinarySection n).continuous
    exact (isBounded_iff_subset_closedBall (0 : ComplexSpace n)).2 ⟨r, hcl.trans hpre⟩
  larger_compact_closure := by
    rw [isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_closure, ?_⟩
    obtain ⟨r, hr⟩ :=
      (isBounded_iff_subset_closedBall (0 : ComplexSpace (n + 1))).1
        R.larger_compact_closure.isBounded
    have hpre : complexOrdinarySection n ⁻¹' closure R.larger ⊆ closedBall 0 r := by
      intro x hx
      have hx0 : complexOrdinarySection n x ∈ closedBall (0 : ComplexSpace (n + 1)) r := hr hx
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hx0 ⊢
      simpa [complexOrdinarySection_norm] using hx0
    have hcl : closure (complexOrdinarySection n ⁻¹' R.larger) ⊆
        complexOrdinarySection n ⁻¹' closure R.larger := by
      apply closure_minimal
      · exact preimage_mono subset_closure
      · exact isClosed_closure.preimage (complexOrdinarySection n).continuous
    exact (isBounded_iff_subset_closedBall (0 : ComplexSpace n)).2 ⟨r, hcl.trans hpre⟩
  closure_inside := by
    intro z hz
    have hcl : closure (complexOrdinarySection n ⁻¹' R.smaller) ⊆
        complexOrdinarySection n ⁻¹' closure R.smaller := by
      apply closure_minimal
      · exact preimage_mono subset_closure
      · exact isClosed_closure.preimage (complexOrdinarySection n).continuous
    exact R.closure_inside (hcl hz)
  slack := R.slack
  slack_positive := R.slack_positive
  slack_ball := by
    intro x hx y hy
    have hcl : closure (complexOrdinarySection n ⁻¹' R.smaller) ⊆
        complexOrdinarySection n ⁻¹' closure R.smaller := by
      apply closure_minimal
      · exact preimage_mono subset_closure
      · exact isClosed_closure.preimage (complexOrdinarySection n).continuous
    have hxS : complexOrdinarySection n x ∈ closure R.smaller := hcl hx
    have hdist : dist (complexOrdinarySection n y) (complexOrdinarySection n x) < R.slack := by
      rw [complexOrdinarySection_dist]
      exact hy
    exact R.slack_ball _ hxS hdist

end Hilbert16.OrdinaryProducers
