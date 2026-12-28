import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The fringe of a band lies in the inner part far out

The use of the value leaf. Where the error of a geometry is below one, every point of the fringe of a band has band
phase cosine at most twice the angle over the rate: above the good contour the phase is at least the good phase, whose
cosine is the angle over the rate, and the collar below it is at most a quarter of the angle over the square of the
rate, which the phase crosses at speed at most twice the rate. At every point at or below the side, the barrier at
every weight at most the side weight and at the own side power has real part at least minus the error: there the side
function has nonnegative real part and the later real scales are positive. So a test whose band angle is at most half
of `θ` and whose side weight is at least `A₁` has its fringe, where the error is below one, in the inner part at `θ`,
`A₁` and its own side power; at the side power `2` this is `InnerVertical`.
Source: `02-flags.tex:581–634`; `03-separation.tex:40–56`; `04-calculus.tex:505–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

/-- A point is the point of its own real part at its own signed height. -/
theorem atHeight_re_signedHeight (sign : Bool) (z : ℂ) : atHeight sign z.re (signedHeight sign z) = z := by
  apply Complex.ext <;> cases sign <;> simp [atHeight, signedHeight, lateralSign]

/-- The barrier of a band at a point depends only on the band logarithms there. -/
theorem barrier_eq_of_logarithm_eq {k m : ℕ} {F : FlagSignature m k} {P P' : FreePath F} {B : BandDetermination P} {B' : BandDetermination P'}
    {j : Fin m} {z : ℂ} (h : ∀ l, B.logarithm l z = B'.logarithm l z) (A K : ℝ) :
    B.barrier j A K z = B'.barrier j A K z := by
  unfold BandDetermination.barrier BandDetermination.scale
  simp only [h]

section Geometry

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- **The phase cosine on the fringe.** At a point of the fringe of a band where the error is below one, the cosine of
the band phase is at most twice the angle over the rate. -/
theorem cos_phase_le_of_mem_fringe (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) (herr : G.error.value z.re < 1) :
    Real.cos (((G.determination sign j).logarithm j z).im) ≤ 2 * G.epsilon j / P.rate j z.re := by
  have hzat : atHeight sign z.re (signedHeight sign z) = z := atHeight_re_signedHeight sign z
  have hdom : atHeight sign z.re (signedHeight sign z) ∈ (G.room sign j).domain := by
    rw [hzat]
    exact hz.1
  obtain ⟨hstart, hlow, hup⟩ := (ec_atHeight_mem_band_iff _ _ _).mp hdom
  have hlowv : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re < signedHeight sign z := hz.2.1
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have heps : 0 < G.epsilon j := G.epsilon_positive j
  have hadom : atHeight sign z.re ((G.room sign j).good z.re) ∈ (G.room sign j).domain :=
    ec_good_height_mem_band _ hstart
  obtain ⟨-, hlowa, hupa⟩ := (ec_atHeight_mem_band_iff _ _ _).mp hadom
  have hcosv : Real.cos (((G.determination sign j).logarithm j z).im) =
      Real.cos (ecPhase G sign j j z.re (signedHeight sign z)) := by
    rw [ec_cos_phase, hzat]
  have hcosa : Real.cos (ecPhase G sign j j z.re ((G.room sign j).good z.re)) = G.epsilon j / P.rate j z.re := by
    rw [ec_cos_phase]
    exact G.good_equation sign j z.re hstart
  have hfa0 : 0 < ecPhase G sign j j z.re ((G.room sign j).good z.re) := (G.good_phase sign j z.re hstart).1
  have hfv : ecPhase G sign j j z.re (signedHeight sign z) < Real.pi / 2 :=
    ec_phase_lt_pi_div_two G hdom le_rfl herr
  have hmono := (ec_phase_strictMonoOn G hstart (le_refl j) herr).monotoneOn
  have hr2 : G.epsilon j / P.rate j z.re ≤ 2 * G.epsilon j / P.rate j z.re :=
    div_le_div_of_nonneg_right (by linarith) hrate.le
  rw [hcosv]
  rcases le_or_gt ((G.room sign j).good z.re) (signedHeight sign z) with hav | hva
  · have hle := hmono ⟨hlowa, hupa⟩ ⟨hlow, hup⟩ hav
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hfa0.le (by linarith [Real.pi_pos]) hle
    linarith
  · have hmem (t : ℝ) (ht : t ∈ Icc (signedHeight sign z) ((G.room sign j).good z.re)) :
        atHeight sign z.re t ∈ (G.room sign j).domain :=
      (ec_atHeight_mem_band_iff _ _ _).mpr ⟨hstart, hlow.trans_le ht.1, ht.2.trans_lt hupa⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (ecPhase G sign j j z.re)
      (fun t => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign z.re t) Complex.I)
      hva (fun t ht => (ec_hasDerivAt_phase G (l := j) (hmem t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ec_hasDerivAt_phase G (l := j) (hmem t (Ioo_subset_Icc_self ht)))
    have hspeed := G.angular_speed sign j j (atHeight sign z.re c) le_rfl (hmem c (Ioo_subset_Icc_self hc))
    rw [ec_atHeight_re] at hspeed
    have hfast : fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign z.re c) Complex.I ≤
        2 * P.rate j z.re := by
      have h1 := (abs_le.mp hspeed).2
      have h2 : G.error.value z.re * P.rate j z.re ≤ P.rate j z.re := by
        have := mul_le_mul_of_nonneg_right herr.le hrate.le
        linarith
      linarith
    have hpos : 0 < (G.room sign j).good z.re - signedHeight sign z := by linarith
    have hdiff : ecPhase G sign j j z.re ((G.room sign j).good z.re) - ecPhase G sign j j z.re (signedHeight sign z) ≤
        2 * P.rate j z.re * ((G.room sign j).good z.re - signedHeight sign z) := by
      have hs : fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign z.re c) Complex.I =
          (ecPhase G sign j j z.re ((G.room sign j).good z.re) - ecPhase G sign j j z.re (signedHeight sign z)) /
            ((G.room sign j).good z.re - signedHeight sign z) := hslope
      rw [hs, div_le_iff₀ hpos] at hfast
      exact hfast
    have hquarter := G.collar_width_quarter sign j z.re hstart
    have hgap : (G.room sign j).good z.re - signedHeight sign z ≤ G.epsilon j / (4 * (P.rate j z.re) ^ 2) := by
      linarith
    have hhalf : 2 * P.rate j z.re * (G.epsilon j / (4 * (P.rate j z.re) ^ 2)) =
        G.epsilon j / P.rate j z.re / 2 := by
      field_simp
      ring
    have hstep : 2 * P.rate j z.re * ((G.room sign j).good z.re - signedHeight sign z) ≤
        G.epsilon j / P.rate j z.re / 2 := by
      rw [← hhalf]
      exact mul_le_mul_of_nonneg_left hgap (by linarith)
    have hle := hmono ⟨hlow, hup⟩ ⟨hlowa, hupa⟩ hva.le
    have hlip := Real.abs_cos_sub_cos_le (ecPhase G sign j j z.re (signedHeight sign z))
      (ecPhase G sign j j z.re ((G.room sign j).good z.re))
    have habs : |ecPhase G sign j j z.re (signedHeight sign z) - ecPhase G sign j j z.re ((G.room sign j).good z.re)| =
        ecPhase G sign j j z.re ((G.room sign j).good z.re) - ecPhase G sign j j z.re (signedHeight sign z) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    rw [habs] at hlip
    have hcos := (abs_le.mp hlip).2
    have hr0 : 0 ≤ G.epsilon j / P.rate j z.re := (div_pos heps hrate).le
    have h2r : 2 * G.epsilon j / P.rate j z.re = 2 * (G.epsilon j / P.rate j z.re) := mul_div_assoc _ _ _
    rw [h2r]
    linarith

/-- **The barrier at or below the side.** At a point at or below the side of a band, the barrier at every weight at
most the side weight and at the side power has real part at least minus the error. -/
theorem barrier_re_ge_of_mem_belowSide (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).belowSide) {A₁ : ℝ} (hA : A₁ ≤ G.sideWeight) :
    -G.error.value z.re ≤ ((G.determination sign j).barrier j A₁ G.sidePower z).re := by
  have hdom := hz.1
  have hstart : (G.room sign j).start < z.re := hdom.1
  have hside0 : 0 ≤ (G.sideDefining sign j z).re := by
    rcases lt_or_eq_of_le hz.2 with hlt | heq
    · exact (G.inward_positive sign j z hdom hlt).le
    · have h := G.side_equation sign j z.re hstart
      rw [← heq, atHeight_re_signedHeight] at h
      exact h.ge
  have happrox := G.side_approximation sign j z hdom
  have hre : (G.sideDefining sign j z).re -
      ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re ≤ G.error.value z.re := by
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans happrox
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_filter.mp hi).2.le
    have hbuf := G.retained_buffer sign j i z hji hdom
    have hposlog := G.reference_positive sign j i z.re hstart
    have hdiv : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower := by
      refine div_pos ?_ (pow_pos (by linarith) _)
      simp only [FreePath.scale]
      exact Real.exp_pos _
    linarith
  have hdiffr : ((G.determination sign j).barrier j A₁ G.sidePower z).re =
      ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re +
        (G.sideWeight - A₁) * ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    unfold BandDetermination.barrier
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
    ring
  have hprod := mul_nonneg (sub_nonneg.mpr hA) hsum
  linarith

/-- **The fringe in the inner part, at the own side power.** At a point of the fringe of a band where the error is
below one, for an angle `θ` at least twice the band angle and a weight `A₁` at most the side weight, the band phase has
cosine at most `θ` over the rate and the barrier at `A₁` and the side power is at least `-1`. -/
theorem inner_of_mem_fringe (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) (herr : G.error.value z.re < 1) {θ A₁ : ℝ} (hθ : 2 * G.epsilon j ≤ θ)
    (hA : A₁ ≤ G.sideWeight) :
    Real.cos (((G.determination sign j).logarithm j z).im) ≤ θ / P.rate j z.re ∧
      -1 ≤ ((G.determination sign j).barrier j A₁ G.sidePower z).re := by
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  refine ⟨(cos_phase_le_of_mem_fringe G hz herr).trans (div_le_div_of_nonneg_right hθ hrate.le), ?_⟩
  have h := barrier_re_ge_of_mem_belowSide G ((G.room sign j).fringe_subset_belowSide hz) hA
  linarith

end Geometry

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The inner vertical part of a band of a test: the band phase has cosine at most `θ` over the rate, and the barrier
of the band at the side weight `A₁` and the side power `2` is at least `-1`. -/
def InnerVertical (T : PacketTest F n b R) (θ A₁ : ℝ) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  Real.cos (((T.geometry.determination sign j).logarithm j z).im) ≤ θ / T.path.rate j z.re ∧
    -1 ≤ ((T.geometry.determination sign j).barrier j A₁ 2 z).re

/-- **The fringe of a test of side power `2` in the inner vertical part.** At a point of the fringe of a band where
the error is below one, a test of side power `2` whose band angle is at most half of `θ` and whose side weight is at
least `A₁` has the point in the inner vertical part at `θ` and `A₁`. -/
theorem innerVertical_of_mem_fringe (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) (herr : T.geometry.error.value z.re < 1) {θ A₁ : ℝ}
    (hθ : 2 * T.geometry.epsilon j ≤ θ) (hA : A₁ ≤ T.geometry.sideWeight) (hpower : T.geometry.sidePower = 2) :
    InnerVertical T θ A₁ sign j z := by
  have h := inner_of_mem_fringe T.geometry hz herr hθ hA
  rw [hpower] at h
  exact h

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.cos_phase_le_of_mem_fringe
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_re_ge_of_mem_belowSide
#print axioms Hilbert16.CleanRoom.Cleanup.inner_of_mem_fringe
#print axioms Hilbert16.CleanRoom.Cleanup.innerVertical_of_mem_fringe
