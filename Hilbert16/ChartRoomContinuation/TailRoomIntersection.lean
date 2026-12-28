import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
/-! # Intersections of angular rooms beyond a selected column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Blueprint

private def interpolationWeight (U u : ℝ) : ℝ := min 1 (max 0 (u - U))

private theorem interpolationWeight_nonneg (U u : ℝ) : 0 ≤ interpolationWeight U u :=
  le_min zero_le_one (le_max_left _ _)

private theorem interpolationWeight_le_one (U u : ℝ) : interpolationWeight U u ≤ 1 :=
  min_le_left _ _

private theorem interpolationWeight_before {U u : ℝ} (h : u ≤ U) :
    interpolationWeight U u = 0 := by
  simp [interpolationWeight, max_eq_left (sub_nonpos.mpr h)]

private theorem interpolationWeight_after {U u : ℝ} (h : U + 1 ≤ u) :
    interpolationWeight U u = 1 :=
  min_eq_left ((by linarith : 1 ≤ u - U).trans (le_max_right _ _))

private def interpolate (U u a b : ℝ) : ℝ := a + interpolationWeight U u * (b - a)

private theorem interpolate_before {U u : ℝ} (h : u ≤ U) (a b : ℝ) :
    interpolate U u a b = a := by
  simp [interpolate, interpolationWeight_before h]

private theorem interpolate_after {U u : ℝ} (h : U + 1 ≤ u) (a b : ℝ) :
    interpolate U u a b = b := by
  rw [interpolate, interpolationWeight_after h]
  ring

private theorem interpolate_le {U u a b x : ℝ} (ha : a ≤ x) (hb : b ≤ x) :
    interpolate U u a b ≤ x := by
  let w := interpolationWeight U u
  have hw : 0 ≤ w := interpolationWeight_nonneg U u
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr (interpolationWeight_le_one U u)
  change a + w * (b - a) ≤ x
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hb), mul_nonneg hw' (sub_nonneg.mpr ha)]

private theorem lt_interpolate {U u a b x : ℝ} (ha : x < a) (hb : x < b) :
    x < interpolate U u a b := by
  let w := interpolationWeight U u
  have hw : 0 ≤ w := interpolationWeight_nonneg U u
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr (interpolationWeight_le_one U u)
  change x < a + w * (b - a)
  rcases hw.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero]
    exact ha
  · nlinarith [mul_pos h (sub_pos.mpr hb), mul_nonneg hw' (sub_nonneg.mpr ha.le)]

private theorem interpolate_lt {U u a b x : ℝ} (ha : a < x) (hb : b < x) :
    interpolate U u a b < x := by
  have neg := lt_interpolate (U := U) (u := u) (neg_lt_neg ha) (neg_lt_neg hb)
  unfold interpolate at neg ⊢
  linarith only [neg]

private theorem le_interpolate {U u a b x : ℝ} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ interpolate U u a b := by
  have neg := interpolate_le (U := U) (u := u) (neg_le_neg ha) (neg_le_neg hb)
  unfold interpolate at neg ⊢
  linarith only [neg]

/-- Preserve the good and side contours of the original room. Up to the
chosen column both the lower edge and collar are unchanged. After the
interpolation the lower edge is the larger lower edge and the collar is the
smaller collar. In particular every requested owner region is retained in
the second room there.
Source: `03-separation.tex:106–147`, `04-calculus.tex:46–77,95–109`. -/
def BandRoom.tailIntersection {sign : Bool} (A B : BandRoom sign) (U : ℝ)
    (start : B.start ≤ U)
    (good : ∀ u, U < u → B.good u = A.good u) : BandRoom sign := by
  let lower u := interpolate U u (A.lower u) (max (A.lower u) (B.lower u))
  let collarWidth u := interpolate U u (A.collarWidth u) (min (A.collarWidth u) (B.collarWidth u))
  have collar_le (u : ℝ) : collarWidth u ≤ A.collarWidth u :=
    interpolate_le le_rfl (min_le_left _ _)
  refine { A with
    lower := lower
    continuous_lower := ?_
    collarWidth := collarWidth
    collar_positive := ?_
    collar_small := ?_
    ordered := ?_ }
  · have weight : Continuous (interpolationWeight U) :=
      continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
    exact A.continuous_lower.add (weight.mul
      ((A.continuous_lower.max B.continuous_lower).sub A.continuous_lower))
  · intro u hu
    by_cases h : u ≤ U
    · simpa only [collarWidth, interpolate_before h] using A.collar_positive u hu
    · exact lt_interpolate (A.collar_positive u hu)
        (lt_min (A.collar_positive u hu) (B.collar_positive u (start.trans_lt (lt_of_not_ge h))))
  · intro u hu
    exact ⟨(A.collar_small u hu).1, (collar_le u).trans_lt (A.collar_small u hu).2⟩
  · intro u hu
    obtain ⟨oldLower, oldSide, oldUpper⟩ := A.ordered u hu
    refine ⟨?_, ?_, oldUpper⟩
    · by_cases h : u ≤ U
      · simpa only [lower, collarWidth, interpolate_before h] using oldLower
      · have late := lt_of_not_ge h
        have newLower := (B.ordered u (start.trans_lt late)).1
        rw [good u late] at newLower
        have h₀ : A.lower u + A.collarWidth u < A.good u := by linarith
        have h₁ : max (A.lower u) (B.lower u) + min (A.collarWidth u) (B.collarWidth u) <
            A.good u := by
          rcases le_total (A.lower u) (B.lower u) with hab | hba
          · rw [max_eq_right hab]
            linarith [min_le_right (A.collarWidth u) (B.collarWidth u)]
          · rw [max_eq_left hba]
            linarith [min_le_left (A.collarWidth u) (B.collarWidth u)]
        have bound := interpolate_lt (U := U) (u := u) h₀ h₁
        change lower u < A.good u - collarWidth u
        dsimp only [lower, collarWidth, interpolate] at bound ⊢
        linarith only [bound]
    · linarith [collar_le u]

/-- All sample-room points up through the selected column persist.
Source: `04-calculus.tex:223–241,663–673`. -/
theorem BandRoom.tailIntersection_keeps_sample {sign : Bool} (A B : BandRoom sign) (U : ℝ)
    (start : B.start ≤ U) (good : ∀ u, U < u → B.good u = A.good u)
    {z : ℂ} (sample : z.re ≤ U) (hz : z ∈ A.domain) :
    z ∈ (A.tailIntersection B U start good).domain := by
  obtain ⟨hs, hl, hu⟩ := hz
  exact ⟨hs, by simpa only [BandRoom.tailIntersection, interpolate_before sample] using hl, hu⟩

/-- The modified below-side region, collar and fringe are contained in the
corresponding regions of the second room after the interpolation.
Source: `03-separation.tex:106–147`, `04-calculus.tex:46–77,95–109`. -/
theorem BandRoom.tailIntersection_regions {sign : Bool} (A B : BandRoom sign) (U : ℝ)
    (start : B.start ≤ U) (good : ∀ u, U < u → B.good u = A.good u)
    (side : ∀ u, U < u → B.side u = A.side u) {z : ℂ} (late : U + 1 ≤ z.re) :
    let T := A.tailIntersection B U start good
    (z ∈ T.belowSide → z ∈ B.belowSide) ∧ (z ∈ T.collar → z ∈ B.collar) ∧
      (z ∈ T.fringe → z ∈ B.fringe) := by
  dsimp only
  have after : U < z.re := by linarith
  have afterB : B.start < z.re := start.trans_lt after
  have low : (A.tailIntersection B U start good).lower z.re ≥ B.lower z.re := by
    change B.lower z.re ≤ interpolate U z.re (A.lower z.re) (max (A.lower z.re) (B.lower z.re))
    rw [interpolate_after late]
    exact le_max_right _ _
  have width : (A.tailIntersection B U start good).collarWidth z.re ≤ B.collarWidth z.re := by
    change interpolate U z.re (A.collarWidth z.re) (min (A.collarWidth z.re) (B.collarWidth z.re)) ≤ B.collarWidth z.re
    rw [interpolate_after late]
    exact min_le_right _ _
  have band (h : z ∈ (A.tailIntersection B U start good).belowSide) : z ∈ B.belowSide := by
    have original : signedHeight sign z ≤ A.side z.re := h.2
    have hs : signedHeight sign z ≤ B.side z.re := by rwa [side z.re after]
    have above : B.side z.re < B.upper z.re := by
      linarith [(B.ordered z.re afterB).2.2, B.side_positive z.re afterB]
    exact ⟨⟨afterB, low.trans_lt h.1.2.1, hs.trans_lt above⟩, hs⟩
  refine ⟨band, ?_, ?_⟩
  · intro h
    let T := A.tailIntersection B U start good
    have near : |signedHeight sign z - T.good z.re| < T.collarWidth z.re := h.2
    have hs : signedHeight sign z ≤ T.side z.re := by
      linarith [(abs_lt.mp near).2, (T.ordered z.re h.1.1).2.1, T.side_positive z.re h.1.1]
    have close : |signedHeight sign z - B.good z.re| < B.collarWidth z.re := by
      rw [good z.re after]
      exact near.trans_le width
    exact ⟨(band ⟨h.1, hs⟩).1, close⟩
  · intro h
    have part := band ⟨h.1, h.2.2⟩
    refine ⟨part.1, ?_, part.2⟩
    rw [good z.re after]
    exact (sub_le_sub_left width _).trans_lt h.2.1

#print axioms BandRoom.tailIntersection_regions
#print axioms BandRoom.tailIntersection_keeps_sample

end Hilbert16.Blueprint
