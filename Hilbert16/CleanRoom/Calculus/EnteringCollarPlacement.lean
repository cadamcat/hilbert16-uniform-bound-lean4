import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.EnteringContourComparison
import Hilbert16.Separation.GoodPhase
/-! # Placing a target in the predecessor's collar

The overlapping portions of successive rooms transfer the estimate to the
band that enters through the collar. The central part only needs control of
the displacement of the good contour; a matched good contour gives the
full collar when the trial has the canonical width.
Source: `02-flags.tex:581–619`; `03-separation.tex:115–118,155–172`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
  (G : AngularGeometry P) (H : AngularGeometry Q) {sign : Bool}

private theorem BandRoom.mem_collar_of_height {B : BandRoom sign} {z : ℂ}
    (past : B.start < z.re) (height : |signedHeight sign z - B.good z.re| < B.collarWidth z.re) :
    z ∈ B.collar := by
  have edges := B.ordered z.re past
  have side := B.side_positive z.re past
  have sides := abs_lt.mp height
  exact ⟨⟨past, by linarith [edges.1, sides.1], by linarith [edges.2.1, edges.2.2, sides.2]⟩, height⟩

/-- The central half of the canonical collar lies inside the trial's collar
and inside the next band if the good contour moves by at most one eighth
of the canonical width. The reference room keeps its original width. -/
theorem entering_trial_of_central_height {z : ℂ} (j : Fin m) (hj : 0 < j.val)
    (past : H.commonStart < z.re) (startG : G.commonStart < z.re)
    (middle : |signedHeight sign z - (G.room sign ⟨j.val - 1, by omega⟩).good z.re| ≤
      G.epsilon ⟨j.val - 1, by omega⟩ / (8 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2))
    (wide : G.epsilon ⟨j.val - 1, by omega⟩ / (4 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2) ≤
      (H.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re)
    (near : |(G.room sign ⟨j.val - 1, by omega⟩).good z.re - (H.room sign ⟨j.val - 1, by omega⟩).good z.re| ≤
      G.epsilon ⟨j.val - 1, by omega⟩ / (32 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2)) :
    z ∈ (H.room sign ⟨j.val - 1, by omega⟩).collar ∧ z ∈ (H.room sign j).domain := by
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := 4 * (P.rate p z.re) ^ 2
  let width := G.epsilon p / D
  have widthPositive : 0 < width := div_pos (G.epsilon_positive p)
    (by have hp := G.rates_positive sign p z.re (by rwa [G.common_start]); dsimp [D]; positivity)
  have half : G.epsilon p / (8 * (P.rate p z.re) ^ 2) = width / 2 := by
    rw [show (8 : ℝ) * (P.rate p z.re) ^ 2 = D * 2 by unfold D; ring, ← div_div]
  have eighth : G.epsilon p / (32 * (P.rate p z.re) ^ 2) = width / 8 := by
    rw [show (32 : ℝ) * (P.rate p z.re) ^ 2 = D * 8 by unfold D; ring, ← div_div]
  change |signedHeight sign z - (G.room sign p).good z.re| ≤ _ at middle
  change |(G.room sign p).good z.re - (H.room sign p).good z.re| ≤ _ at near
  rw [half] at middle
  rw [eighth] at near
  have triangle := abs_sub_le (signedHeight sign z) ((G.room sign p).good z.re) ((H.room sign p).good z.re)
  have collar : z ∈ (H.room sign p).collar := BandRoom.mem_collar_of_height (by rwa [H.common_start]) (by
    change width ≤ _ at wide
    linarith only [triangle, middle, near, wide, widthPositive])
  exact ⟨collar, H.entering_overlap sign j hj collar⟩

/-- Exact agreement of the good contours places every point of the original
collar in the canonically wide trial collar. -/
theorem entering_trial_of_same_good {z : ℂ} (j : Fin m) (hj : 0 < j.val)
    (past : H.commonStart < z.re)
    (height : (G.room sign ⟨j.val - 1, by omega⟩).good z.re = (H.room sign ⟨j.val - 1, by omega⟩).good z.re)
    (wider : (G.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re ≤
      (H.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re)
    (point : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) :
    z ∈ (H.room sign ⟨j.val - 1, by omega⟩).collar ∧ z ∈ (H.room sign j).domain := by
  have collar := BandRoom.mem_collar_of_height (B := H.room sign ⟨j.val - 1, by omega⟩)
    (show (H.room sign _).start < z.re by rwa [H.common_start]) (by
      rw [← height]
      exact point.2.trans_le wider)
  exact ⟨collar, H.entering_overlap sign j hj collar⟩

/-- Successive bands overlap across the two geometries at their good heights.
For the induction step the displacement of the preceding contour is at most
its trial collar width. No upper bound on the reference collar is needed. -/
theorem common_good_heights_through {u : ℝ} (p : Fin m)
    (pastG : G.commonStart < u) (pastH : H.commonStart < u)
    (compare : ∀ i ≤ p,
      (G.room sign i).lower u < (H.room sign i).good u →
      (H.room sign i).lower u < (G.room sign i).good u →
      |(G.room sign i).good u - (H.room sign i).good u| ≤ (H.room sign i).collarWidth u) :
    ∀ i ≤ p, (G.room sign i).lower u < (H.room sign i).good u ∧
      (H.room sign i).lower u < (G.room sign i).good u ∧
      |(G.room sign i).good u - (H.room sign i).good u| ≤ (H.room sign i).collarWidth u := by
  have startG (i : Fin m) : (G.room sign i).start < u := by rwa [G.common_start]
  have startH (i : Fin m) : (H.room sign i).start < u := by rwa [H.common_start]
  let claim (i : Fin m) : Prop := i ≤ p →
    (G.room sign i).lower u < (H.room sign i).good u ∧
      (H.room sign i).lower u < (G.room sign i).good u ∧
      |(G.room sign i).good u - (H.room sign i).good u| ≤ (H.room sign i).collarWidth u
  change ∀ i, claim i
  refine fun i => (wellFounded_lt (α := Fin m)).induction (C := claim) i ?_
  intro i ih hip
  suffices cross : (G.room sign i).lower u < (H.room sign i).good u ∧
      (H.room sign i).lower u < (G.room sign i).good u from
    ⟨cross.1, cross.2, compare i hip cross.1 cross.2⟩
  by_cases root : i.val = 0
  · have rayG := (G.root_ray i root sign u (startG i)).2.1
    have rayH := (H.root_ray i root sign u (startH i)).2.1
    simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] at rayG rayH
    have goodG := (G.room sign i).collar_small u (startG i)
    have goodH := (H.room sign i).collar_small u (startH i)
    have widthG := (G.room sign i).collar_positive u (startG i)
    have widthH := (H.room sign i).collar_positive u (startH i)
    exact ⟨by linarith [goodH.1], by linarith [goodG.1]⟩
  · have pos : 0 < i.val := Nat.pos_of_ne_zero root
    let prev : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
    have earlier : prev < i := Fin.lt_def.mpr (by dsimp [prev]; omega)
    have step : prev.val + 1 < m := by have := i.isLt; dsimp [prev]; omega
    have next : (⟨prev.val + 1, step⟩ : Fin m) = i := Fin.ext (by dsimp [prev]; omega)
    have diff := abs_le.mp (ih prev earlier (earlier.le.trans hip)).2.2
    have orderG := (G.room sign prev).ordered u (startG prev)
    have orderH := (H.room sign prev).ordered u (startH prev)
    have sideG := (G.room sign prev).side_positive u (startG prev)
    have sideH := (H.room sign prev).side_positive u (startH prev)
    have widthG := (G.room sign i).collar_positive u (startG i)
    have widthH := (H.room sign i).collar_positive u (startH i)
    have nestedG := G.contours_nested sign prev step u pastG
    have nestedH := H.contours_nested sign prev step u pastH
    rw [next] at nestedG nestedH
    rw [G.entering_boundary sign i pos u pastG, H.entering_boundary sign i pos u pastH]
    change (G.room sign prev).good u - (G.room sign prev).collarWidth u < (H.room sign i).good u ∧
      (H.room sign prev).good u - (H.room sign prev).collarWidth u < (G.room sign i).good u
    have widthPrevG := (G.room sign prev).collar_positive u (startG prev)
    have widthPrevH := (H.room sign prev).collar_positive u (startH prev)
    exact ⟨by linarith [diff.2, orderH.2.1], by linarith [diff.1, orderG.2.1]⟩

/-- The good point used in the exact phase match is in the trial room once
the approximate comparison places its height inside the trial collar. -/
theorem reference_good_mem_trial {u : ℝ} {j : Fin m}
    (past : (H.room sign j).start < u)
    (near : |(G.room sign j).good u - (H.room sign j).good u| < (H.room sign j).collarWidth u) :
    atHeight sign u ((G.room sign j).good u) ∈ (H.room sign j).domain := by
  have height : |signedHeight sign (atHeight sign u ((G.room sign j).good u)) -
      (H.room sign j).good (atHeight sign u ((G.room sign j).good u)).re| <
      (H.room sign j).collarWidth (atHeight sign u ((G.room sign j).good u)).re := by
    simpa only [atHeight_re, signedHeight_atHeight] using near
  exact (BandRoom.mem_collar_of_height (by simpa only [atHeight_re] using past) height).1

/-- The good phase at a free predecessor is determined by the common free
logarithm. The earlier geometry only needs to place the smaller good height
inside both rooms. -/
theorem free_good_contour_eq {u : ℝ} {j : Fin m}
    (startG : (G.room sign j).start < u) (startH : (H.room sign j).start < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = Q.rate j u)
    (errorG : G.error.value u < 1) (errorH : H.error.value u < 1)
    (lowerG : (G.room sign j).lower u < (H.room sign j).good u)
    (lowerH : (H.room sign j).lower u < (G.room sign j).good u)
    (free : P.freeLog = Q.freeLog) (hj : j ∈ Set.range F.freeNode) :
    (G.room sign j).good u = (H.room sign j).good u := by
  obtain ⟨l, rfl⟩ := hj
  have shared (x : ℂ) (inG : x ∈ (G.room sign (F.freeNode l)).domain)
      (inH : x ∈ (H.room sign (F.freeNode l)).domain) :
      (G.determination sign (F.freeNode l)).logarithm (F.freeNode l) x =
        (H.determination sign (F.freeNode l)).logarithm (F.freeNode l) x := by
    rw [(G.determination sign (F.freeNode l)).free_identity x (G.domain_inside sign (F.freeNode l) inG),
      (H.determination sign (F.freeNode l)).free_identity x (H.domain_inside sign (F.freeNode l) inH), free]
  rcases le_total ((G.room sign (F.freeNode l)).good u) ((H.room sign (F.freeNode l)).good u) with smaller | smaller
  · have own := good_height_mem_band (G.room sign (F.freeNode l)) startG
    have inside : atHeight sign u ((G.room sign (F.freeNode l)).good u) ∈ (H.room sign (F.freeNode l)).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨startH, lowerH,
        smaller.trans_lt ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band _ startH)).2.2⟩
    exact good_contour_eq_of_log_eq G H startG startH angle rate errorH inside (shared _ own inside)
  · have own := good_height_mem_band (H.room sign (F.freeNode l)) startH
    have inside : atHeight sign u ((H.room sign (F.freeNode l)).good u) ∈ (G.room sign (F.freeNode l)).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨startG, lowerG,
        smaller.trans_lt ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band _ startG)).2.2⟩
    exact (good_contour_eq_of_log_eq H G startH startG angle.symm rate.symm errorG inside (shared _ inside own).symm).symm

#print axioms entering_trial_of_central_height
#print axioms entering_trial_of_same_good
#print axioms common_good_heights_through
#print axioms reference_good_mem_trial
#print axioms free_good_contour_eq

end Hilbert16.CleanRoom
