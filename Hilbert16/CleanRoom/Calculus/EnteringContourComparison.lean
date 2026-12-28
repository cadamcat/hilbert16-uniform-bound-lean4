import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialGoodDisplacement
import Hilbert16.Separation.GoodPhase
/-! # Comparing good contours on an entering column

At the same angle and reference rate two good contours have the same phase.
Comparing the determinations at the lower contour and using the lower
vertical speed controls the difference of the heights. This transfers the
entering collar of a smaller width to the trial's collar.
Source: `02-flags.tex:355–360,581–619`; `03-separation.tex:115–118,155–172`;
`04-calculus.tex:101–127,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.FramePolynomial.ChartRoomAssembly (initialBand_good_height_le_of_phase_deficit)

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
  (G : AngularGeometry P) (H : AngularGeometry Q) {sign : Bool} {j : Fin m} {u : ℝ}

/-- The logarithms need to be compared only at the lower of the two good
contours. The lower edges lie below that contour in both geometries. -/
theorem good_contour_distance_of_log_close
    (startG : (G.room sign j).start < u) (startH : (H.room sign j).start < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = Q.rate j u)
    (errorG : G.error.value u ≤ 1 / 2) (errorH : H.error.value u ≤ 1 / 2)
    (lowerG : (G.room sign j).lower u < (H.room sign j).good u)
    (lowerH : (H.room sign j).lower u < (G.room sign j).good u)
    (close : ∀ t : ℝ, t = min ((G.room sign j).good u) ((H.room sign j).good u) →
      ‖((G.determination sign j).logarithm j (atHeight sign u t)) -
        ((H.determination sign j).logarithm j (atHeight sign u t))‖ ≤ G.epsilon j / (64 * P.rate j u)) :
    |(G.room sign j).good u - (H.room sign j).good u| ≤ G.epsilon j / (32 * (P.rate j u) ^ 2) := by
  let a := (G.room sign j).good u
  let b := (H.room sign j).good u
  let δ := G.epsilon j / (32 * (P.rate j u) ^ 2)
  have ratePositive := G.rates_positive sign j u startG
  have δ0 : 0 ≤ δ := div_nonneg (G.epsilon_positive j).le (by positivity)
  have size : G.epsilon j / (64 * P.rate j u) = P.rate j u / 2 * δ := by
    unfold δ
    field_simp [ratePositive.ne'] <;> ring
  have phase (t : ℝ) (ht : t = min a b) :
      |signedPhase G sign j j u t - signedPhase H sign j j u t| ≤ P.rate j u / 2 * δ := by
    have modulus : |lateralSign sign| = 1 := by cases sign <;> norm_num [lateralSign]
    unfold signedPhase
    rw [← mul_sub, abs_mul, modulus, one_mul, ← Complex.sub_im, ← size]
    exact (Complex.abs_im_le_norm _).trans (close t ht)
  rcases le_total a b with hab | hba
  · have inside : atHeight sign u a ∈ (H.room sign j).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨startH, lowerH,
        hab.trans_lt ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band _ startH)).2.2⟩
    have deficit := (le_abs_self _).trans (phase a (min_eq_left hab).symm)
    have upper := initialBand_good_height_le_of_phase_deficit G H sign j startG startH angle rate errorH δ0 inside
      (by rwa [← rate])
    change |a - b| ≤ δ
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    change b ≤ a + δ at upper
    linarith
  · have inside : atHeight sign u b ∈ (G.room sign j).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨startG, lowerG,
        hba.trans_lt ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band _ startG)).2.2⟩
    have deficit := (neg_le_abs _).trans (phase b (min_eq_right hba).symm)
    have upper := initialBand_good_height_le_of_phase_deficit H G sign j startH startG angle.symm rate.symm errorG δ0 inside
      (by linarith only [deficit])
    change |a - b| ≤ δ
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact sub_le_iff_le_add'.mpr upper

/-- When the logarithm is matched at the reference good height, equal angles
and rates give exactly the same target good contour. -/
theorem good_contour_eq_of_log_eq
    (startG : (G.room sign j).start < u) (startH : (H.room sign j).start < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = Q.rate j u)
    (error : H.error.value u < 1)
    (inside : atHeight sign u ((G.room sign j).good u) ∈ (H.room sign j).domain)
    (same : (G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).good u)) =
      (H.determination sign j).logarithm j (atHeight sign u ((G.room sign j).good u))) :
    (G.room sign j).good u = (H.room sign j).good u := by
  let a := (G.room sign j).good u
  let b := (H.room sign j).good u
  have aslice := ((atHeight_mem_band_iff _ _ _).mp inside).2
  have bslice := ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band _ startH)).2
  have phase : signedPhase G sign j j u a = signedPhase H sign j j u a :=
    congrArg (fun log : ℂ => lateralSign sign * log.im) same
  have cosG : Real.cos (signedPhase G sign j j u a) = G.epsilon j / P.rate j u := by
    cases sign <;> simpa [a, signedPhase, lateralSign, Real.cos_neg] using G.good_equation _ j u startG
  have cosH : Real.cos (signedPhase H sign j j u b) = H.epsilon j / Q.rate j u := by
    cases sign <;> simpa [b, signedPhase, lateralSign, Real.cos_neg] using H.good_equation _ j u startH
  have phaseG := G.good_phase sign j u startG
  have phaseH := H.good_phase sign j u startH
  apply (signedPhase_strictMonoOn H (l := j) startH le_rfl error).injOn aslice bslice
  rw [← phase]
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨phaseG.1.le, phaseG.2.le.trans (by linarith [Real.pi_pos])⟩
  · exact ⟨phaseH.1.le, phaseH.2.le.trans (by linarith [Real.pi_pos])⟩
  · rw [cosG, cosH, angle, rate]

/-- A target in the narrower collar is in the trial collar if the good height
moves by at most one eighth of the trial's canonical width. -/
theorem entering_collar_of_good_contour_distance {z : ℂ}
    (start : (H.room sign j).start < z.re)
    (half : (G.room sign j).collarWidth z.re ≤ G.epsilon j / (8 * (P.rate j z.re) ^ 2))
    (wide : G.epsilon j / (4 * (P.rate j z.re) ^ 2) ≤ (H.room sign j).collarWidth z.re)
    (distance : |(G.room sign j).good z.re - (H.room sign j).good z.re| ≤ G.epsilon j / (32 * (P.rate j z.re) ^ 2))
    (point : z ∈ (G.room sign j).collar) :
    z ∈ (H.room sign j).collar := by
  let D := (4 : ℝ) * (P.rate j z.re) ^ 2
  let width := G.epsilon j / D
  have width0 : 0 ≤ width := div_nonneg (G.epsilon_positive j).le (by positivity)
  have half' : (G.room sign j).collarWidth z.re ≤ width / 2 := by
    have eq : G.epsilon j / (8 * (P.rate j z.re) ^ 2) = width / 2 := by
      rw [show (8 : ℝ) * (P.rate j z.re) ^ 2 = D * 2 by unfold D; ring, ← div_div]
    exact half.trans_eq eq
  have distance' : |(G.room sign j).good z.re - (H.room sign j).good z.re| ≤ width / 8 := by
    have eq : G.epsilon j / (32 * (P.rate j z.re) ^ 2) = width / 8 := by
      rw [show (32 : ℝ) * (P.rate j z.re) ^ 2 = D * 8 by unfold D; ring, ← div_div]
    exact distance.trans_eq eq
  have old := point.2
  have tri := abs_sub_le (signedHeight sign z) ((G.room sign j).good z.re) ((H.room sign j).good z.re)
  have inside : |signedHeight sign z - (H.room sign j).good z.re| < (H.room sign j).collarWidth z.re := by
    change width ≤ _ at wide
    linarith only [tri, old, wide, half', distance', width0]
  have edges := (H.room sign j).ordered z.re start
  have side := (H.room sign j).side_positive z.re start
  have sides := abs_lt.mp inside
  exact ⟨⟨start, by linarith [edges.1, sides.1], by linarith [edges.2.1, edges.2.2, sides.2]⟩, inside⟩

#print axioms good_contour_distance_of_log_close
#print axioms good_contour_eq_of_log_eq
#print axioms entering_collar_of_good_contour_distance

end Hilbert16.CleanRoom
