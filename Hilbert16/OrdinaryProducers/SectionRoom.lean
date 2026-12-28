import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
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

/-- Drop the last ordinary coordinate. -/
def complexOrdinaryProjection (n : ℕ) : ComplexSpace (n + 1) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j : Fin n => ContinuousLinearMap.proj j.castSucc

theorem complexOrdinaryProjection_apply (n : ℕ) (z : ComplexSpace (n + 1))
    (j : Fin n) : complexOrdinaryProjection n z j = z j.castSucc := rfl

theorem complexOrdinaryProjection_section (n : ℕ) (x : ComplexSpace n) :
    complexOrdinaryProjection n (complexOrdinarySection n x) = x := by
  funext j
  simp [complexOrdinaryProjection_apply, complexOrdinarySection_apply, Fin.snoc_castSucc]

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

/-- The inserted ordinary coordinate. -/
def lastOrdinaryCoordinate (n : ℕ) : ComplexSpace (n + 1) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) (Fin.last n)

theorem lastOrdinaryCoordinate_apply (n : ℕ) (z : ComplexSpace (n + 1)) :
    lastOrdinaryCoordinate n z = z (Fin.last n) := rfl

/-- Points whose retained coordinates lie in `S` and whose inserted coordinate
is shorter than `radius`. -/
def thickenedOrdinarySet (n : ℕ) (S : Set (ComplexSpace n)) (radius : ℝ) :
    Set (ComplexSpace (n + 1)) :=
  {z | complexOrdinaryProjection n z ∈ S ∧ ‖z (Fin.last n)‖ < radius}

theorem thickenedOrdinarySet_eq (n : ℕ) (S : Set (ComplexSpace n)) (radius : ℝ) :
    thickenedOrdinarySet n S radius =
      complexOrdinaryProjection n ⁻¹' S ∩
        lastOrdinaryCoordinate n ⁻¹' ball (0 : ℂ) radius := by
  ext z
  simp [thickenedOrdinarySet, mem_ball, dist_eq_norm, sub_zero,
    lastOrdinaryCoordinate_apply]

theorem thickenedOrdinarySet_open (n : ℕ) {S : Set (ComplexSpace n)}
    (hS : IsOpen S) (radius : ℝ) : IsOpen (thickenedOrdinarySet n S radius) := by
  rw [thickenedOrdinarySet_eq]
  exact (hS.preimage (complexOrdinaryProjection n).continuous).inter
    (isOpen_ball.preimage (lastOrdinaryCoordinate n).continuous)

theorem thickenedOrdinarySet_convex (n : ℕ) {S : Set (ComplexSpace n)}
    (hS : Convex ℝ S) (radius : ℝ) : Convex ℝ (thickenedOrdinarySet n S radius) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hproj : complexOrdinaryProjection n (a • x + b • y) =
        a • complexOrdinaryProjection n x + b • complexOrdinaryProjection n y := by
      funext j
      simp [complexOrdinaryProjection_apply, Pi.add_apply, Pi.smul_apply]
    rw [hproj]
    exact hS hx.1 hy.1 ha hb hab
  · have hlast : ‖(a • x + b • y) (Fin.last n)‖ ≤
        a * ‖x (Fin.last n)‖ + b * ‖y (Fin.last n)‖ := by
      calc
        ‖(a • x + b • y) (Fin.last n)‖ =
            ‖a • x (Fin.last n) + b • y (Fin.last n)‖ := by
          simp [Pi.add_apply, Pi.smul_apply]
        _ ≤ ‖a • x (Fin.last n)‖ + ‖b • y (Fin.last n)‖ := norm_add_le _ _
        _ = a * ‖x (Fin.last n)‖ + b * ‖y (Fin.last n)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact lt_of_le_of_lt hlast <| by
      calc
        a * ‖x (Fin.last n)‖ + b * ‖y (Fin.last n)‖ <
            a * radius + b * radius := by
          rcases eq_or_lt_of_le ha with rfl | ha0
          · simp only [zero_mul, zero_add]
            have hb1 : b = 1 := by linarith
            rw [hb1, one_mul, one_mul]
            exact hy.2
          · rcases eq_or_lt_of_le hb with rfl | hb0
            · simp only [zero_mul, add_zero]
              have ha1 : a = 1 := by linarith
              rw [ha1, one_mul, one_mul]
              exact hx.2
            · exact add_lt_add (mul_lt_mul_of_pos_left hx.2 ha0)
                (mul_lt_mul_of_pos_left hy.2 hb0)
        _ = radius := by rw [← add_mul, hab, one_mul]

theorem thickenedOrdinarySet_closure_subset (n : ℕ) (S : Set (ComplexSpace n))
    (radius : ℝ) :
    closure (thickenedOrdinarySet n S radius) ⊆
      complexOrdinaryProjection n ⁻¹' closure S ∩
        lastOrdinaryCoordinate n ⁻¹' closedBall (0 : ℂ) radius := by
  apply closure_minimal
  · intro z hz
    exact ⟨subset_closure hz.1, mem_closedBall.2 <| le_of_lt <| by
      simpa [lastOrdinaryCoordinate_apply, dist_eq_norm, sub_zero] using hz.2⟩
  · exact (isClosed_closure.preimage (complexOrdinaryProjection n).continuous).inter
      (isClosed_closedBall.preimage (lastOrdinaryCoordinate n).continuous)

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

/-- An ordinary room one dimension higher, with the inserted coordinate free
inside the old slack. -/
def thickenOrdinaryRoom {n : ℕ} (R : OrdinaryRoom n 0) : OrdinaryRoom (n + 1) 0 where
  smaller := thickenedOrdinarySet n R.smaller R.slack
  larger := thickenedOrdinarySet n R.larger (R.slack + R.slack)
  smaller_open := thickenedOrdinarySet_open n R.smaller_open R.slack
  larger_open := thickenedOrdinarySet_open n R.larger_open (R.slack + R.slack)
  smaller_convex := thickenedOrdinarySet_convex n R.smaller_convex R.slack
  larger_convex := thickenedOrdinarySet_convex n R.larger_convex (R.slack + R.slack)
  contains_germ := by
    have hzero : complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)) =
        fun j => ((0 : Space (n + 1)) j : ℂ) := by
      rw [complexOrdinarySection_ofReal, ordinaryZeroSection_zero]
    rw [← hzero]
    refine ⟨?_, ?_⟩
    · rw [complexOrdinaryProjection_section]
      exact R.contains_germ
    · rw [complexOrdinarySection_last]
      simpa [norm_zero] using R.slack_positive
  compact_closure := by
    rw [isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_closure, ?_⟩
    obtain ⟨r, hr⟩ :=
      (isBounded_iff_subset_closedBall (0 : ComplexSpace n)).1 R.compact_closure.isBounded
    have hsub : closure (thickenedOrdinarySet n R.smaller R.slack) ⊆
        closedBall (0 : ComplexSpace (n + 1)) (max r R.slack) := by
      intro z hz
      have hzmem := thickenedOrdinarySet_closure_subset n R.smaller R.slack hz
      rw [mem_closedBall, dist_eq_norm, sub_zero,
        pi_norm_le_iff_of_nonneg ((le_of_lt R.slack_positive).trans (le_max_right r R.slack))]
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hlast : ‖z (Fin.last n)‖ ≤ R.slack := by
          have hzball : z (Fin.last n) ∈ closedBall (0 : ℂ) R.slack := by
            simpa [lastOrdinaryCoordinate_apply] using hzmem.2
          simpa [mem_closedBall, dist_eq_norm, sub_zero] using hzball
        exact hlast.trans (le_max_right _ _)
      · have hproj : complexOrdinaryProjection n z ∈ closedBall (0 : ComplexSpace n) r :=
          hr hzmem.1
        rw [mem_closedBall, dist_eq_norm, sub_zero] at hproj
        have hi : ‖z i.castSucc‖ ≤ r := by
          have hcoord := norm_le_pi_norm (complexOrdinaryProjection n z) i
          simpa [complexOrdinaryProjection_apply] using hcoord.trans hproj
        exact hi.trans (le_max_left _ _)
    exact (isBounded_iff_subset_closedBall (0 : ComplexSpace (n + 1))).2
      ⟨max r R.slack, hsub⟩
  larger_compact_closure := by
    rw [isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_closure, ?_⟩
    obtain ⟨r, hr⟩ :=
      (isBounded_iff_subset_closedBall (0 : ComplexSpace n)).1 R.larger_compact_closure.isBounded
    have hsub : closure (thickenedOrdinarySet n R.larger (R.slack + R.slack)) ⊆
        closedBall (0 : ComplexSpace (n + 1)) (max r (R.slack + R.slack)) := by
      intro z hz
      have hzmem := thickenedOrdinarySet_closure_subset n R.larger (R.slack + R.slack) hz
      rw [mem_closedBall, dist_eq_norm, sub_zero,
        pi_norm_le_iff_of_nonneg ((le_of_lt (add_pos R.slack_positive R.slack_positive)).trans (le_max_right r (R.slack + R.slack)))]
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hlast : ‖z (Fin.last n)‖ ≤ (R.slack + R.slack) := by
          have hzball : z (Fin.last n) ∈ closedBall (0 : ℂ) (R.slack + R.slack) := by
            simpa [lastOrdinaryCoordinate_apply] using hzmem.2
          simpa [mem_closedBall, dist_eq_norm, sub_zero] using hzball
        exact hlast.trans (le_max_right _ _)
      · have hproj : complexOrdinaryProjection n z ∈ closedBall (0 : ComplexSpace n) r :=
          hr hzmem.1
        rw [mem_closedBall, dist_eq_norm, sub_zero] at hproj
        have hi : ‖z i.castSucc‖ ≤ r := by
          have hcoord := norm_le_pi_norm (complexOrdinaryProjection n z) i
          simpa [complexOrdinaryProjection_apply] using hcoord.trans hproj
        exact hi.trans (le_max_left _ _)
    exact (isBounded_iff_subset_closedBall (0 : ComplexSpace (n + 1))).2
      ⟨max r (R.slack + R.slack), hsub⟩
  closure_inside := by
    intro z hz
    have hzmem := thickenedOrdinarySet_closure_subset n R.smaller R.slack hz
    refine ⟨R.closure_inside hzmem.1, ?_⟩
    have hlast : ‖z (Fin.last n)‖ ≤ R.slack := by
      have hzball : z (Fin.last n) ∈ closedBall (0 : ℂ) R.slack := by
        simpa [lastOrdinaryCoordinate_apply] using hzmem.2
      simpa [mem_closedBall, dist_eq_norm, sub_zero] using hzball
    exact lt_of_le_of_lt hlast (lt_add_of_pos_right _ R.slack_positive)
  slack := R.slack
  slack_positive := R.slack_positive
  slack_ball := by
    intro x hx y hy
    have hxmem := thickenedOrdinarySet_closure_subset n R.smaller R.slack hx
    have hproj : dist (complexOrdinaryProjection n y) (complexOrdinaryProjection n x) <
        R.slack := by
      have hle : dist (complexOrdinaryProjection n y) (complexOrdinaryProjection n x) ≤
          dist y x := by
        rw [dist_eq_norm, dist_eq_norm,
          ← ContinuousLinearMap.map_sub (complexOrdinaryProjection n) y x]
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        simpa [complexOrdinaryProjection_apply] using norm_le_pi_norm (y - x) j.castSucc
      exact hle.trans_lt hy
    refine ⟨R.slack_ball _ hxmem.1 hproj, ?_⟩
    have hdiff : ‖y (Fin.last n) - x (Fin.last n)‖ < R.slack := by
      have hle : ‖y (Fin.last n) - x (Fin.last n)‖ ≤ dist y x := by
        rw [dist_eq_norm]
        simpa [Pi.sub_apply] using norm_le_pi_norm (y - x) (Fin.last n)
      exact hle.trans_lt hy
    have hxlast : ‖x (Fin.last n)‖ ≤ R.slack := by
      have hxball : x (Fin.last n) ∈ closedBall (0 : ℂ) R.slack := by
        simpa [lastOrdinaryCoordinate_apply] using hxmem.2
      simpa [mem_closedBall, dist_eq_norm, sub_zero] using hxball
    calc
      ‖y (Fin.last n)‖ = ‖y (Fin.last n) - x (Fin.last n) + x (Fin.last n)‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖y (Fin.last n) - x (Fin.last n)‖ + ‖x (Fin.last n)‖ := norm_add_le _ _
      _ < R.slack + R.slack := add_lt_add_of_lt_of_le hdiff hxlast

theorem pullback_thicken_smaller {n : ℕ} (R : OrdinaryRoom n 0) :
    (pullbackOrdinaryRoom (thickenOrdinaryRoom R)).smaller = R.smaller := by
  ext x
  change complexOrdinarySection n x ∈ thickenedOrdinarySet n R.smaller R.slack ↔ x ∈ R.smaller
  constructor
  · intro hx
    have hx' : complexOrdinaryProjection n (complexOrdinarySection n x) ∈ R.smaller ∧
        ‖complexOrdinarySection n x (Fin.last n)‖ < R.slack := by
      simpa [thickenedOrdinarySet, mem_ofPred] using hx
    simpa [complexOrdinaryProjection_section] using hx'.1
  · intro hx
    have hx' : complexOrdinaryProjection n (complexOrdinarySection n x) ∈ R.smaller ∧
        ‖complexOrdinarySection n x (Fin.last n)‖ < R.slack := by
      refine ⟨?_, ?_⟩
      · rw [complexOrdinaryProjection_section]
        exact hx
      · rw [complexOrdinarySection_last, norm_zero]
        exact R.slack_positive
    simpa [thickenedOrdinarySet, mem_ofPred] using hx'

theorem pullback_thicken_larger {n : ℕ} (R : OrdinaryRoom n 0) :
    (pullbackOrdinaryRoom (thickenOrdinaryRoom R)).larger = R.larger := by
  ext x
  change complexOrdinarySection n x ∈
      thickenedOrdinarySet n R.larger (R.slack + R.slack) ↔ x ∈ R.larger
  constructor
  · intro hx
    have hx' : complexOrdinaryProjection n (complexOrdinarySection n x) ∈ R.larger ∧
        ‖complexOrdinarySection n x (Fin.last n)‖ < R.slack + R.slack := by
      simpa [thickenedOrdinarySet, mem_ofPred] using hx
    simpa [complexOrdinaryProjection_section] using hx'.1
  · intro hx
    have hx' : complexOrdinaryProjection n (complexOrdinarySection n x) ∈ R.larger ∧
        ‖complexOrdinarySection n x (Fin.last n)‖ < R.slack + R.slack := by
      refine ⟨?_, ?_⟩
      · rw [complexOrdinaryProjection_section]
        exact hx
      · rw [complexOrdinarySection_last, norm_zero]
        exact add_pos R.slack_positive R.slack_positive
    simpa [thickenedOrdinarySet, mem_ofPred] using hx'

#print axioms complexOrdinaryProjection_section
#print axioms complexOrdinarySection_norm
#print axioms complexOrdinarySection_dist
#print axioms thickenedOrdinarySet_convex
#print axioms thickenedOrdinarySet_closure_subset
#print axioms pullbackOrdinaryRoom
#print axioms thickenOrdinaryRoom
#print axioms pullback_thicken_smaller
#print axioms pullback_thicken_larger

end Hilbert16.OrdinaryProducers
