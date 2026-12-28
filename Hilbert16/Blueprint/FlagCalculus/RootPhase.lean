import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
/-! # Principal phases on the retained root band -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Hilbert16.FlagContours

/-- A continuous phase starting at zero cannot leave the central positive
cosine interval without meeting one of its zero boundary values. -/
theorem phase_bounds_of_positive_cosine (f : ℝ → ℝ)
    (continuous : ContinuousOn f (Icc 0 1)) (zero : f 0 = 0)
    (positive : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos (f t)) :
    -(Real.pi / 2) < f 1 ∧ f 1 < Real.pi / 2 := by
  constructor
  · by_contra hn
    have hle : f 1 ≤ -(Real.pi / 2) := le_of_not_gt hn
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      continuous ⟨hle, by rw [zero]; linarith [Real.pi_pos]⟩
    have h := positive t ht
    rw [heq, Real.cos_neg, Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)
  · by_contra hn
    have hle : Real.pi / 2 ≤ f 1 := le_of_not_gt hn
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      continuous ⟨by rw [zero]; linarith [Real.pi_pos], hle⟩
    have h := positive t ht
    rw [heq, Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)

/-- The root band's vertical interval contains the segment from its real
ray to any point of the band. Source: 03-separation.tex:78–112. -/
theorem AngularGeometry.root_vertical_segment {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (j : Fin m) (hroot : j.val = 0)
    (sign : Bool) {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    atHeight sign z.re (t * signedHeight sign z) ∈ (G.room sign j).domain := by
  have hr := G.root_ray j hroot sign z.re hz.1
  have hlo : (G.room sign j).lower z.re < 0 := by
    simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using hr.2.1
  have hup : 0 < (G.room sign j).upper z.re := by
    simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using hr.2.2
  change (G.room sign j).start < (atHeight sign z.re _).re ∧ _
  rw [atHeight_re, signedHeight_atHeight]
  refine ⟨hz.1, ?_, ?_⟩
  · rcases ht.1.eq_or_lt with heq | hpos
    · rw [← heq, zero_mul]; exact hlo
    · nlinarith [mul_pos hpos (sub_pos.mpr hz.2.1),
        mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr hlo.le)]
  · rcases ht.1.eq_or_lt with heq | hpos
    · rw [← heq, zero_mul]; exact hup
    · nlinarith [mul_pos hpos (sub_pos.mpr hz.2.2),
        mul_nonneg (sub_nonneg.mpr ht.2) hup.le]

/-- The retained buffer keeps the one-scale source in its original
principal logarithm branch on the ENTIRE root band, not just the real ray.
Source: 03-separation.tex:78–112; 04-calculus.tex:141–173. -/
theorem AngularGeometry.single_free_principal_phase {P : FreePath singleFreeSignature}
    (G : AngularGeometry P) (sign : Bool) {z : ℂ}
    (hz : z ∈ (G.room sign 0).domain) :
    -(Real.pi / 2) < (P.freeLog z 0).im ∧ (P.freeLog z 0).im < Real.pi / 2 := by
  let line : ℝ → ℂ := fun t => atHeight sign z.re (t * signedHeight sign z)
  have hline : Continuous line := by unfold line atHeight; fun_prop
  have hband : ∀ t ∈ Icc (0 : ℝ) 1, line t ∈ (G.room sign 0).domain :=
    fun _ ht => G.root_vertical_segment 0 rfl sign hz ht
  have hlog : ContinuousOn (fun t => P.freeLog (line t) 0) (Icc 0 1) :=
    (continuous_apply 0).comp_continuousOn
      (P.freeLog_analytic.continuousOn.comp hline.continuousOn
        (fun t ht => G.path_domain sign 0 (hband t ht)))
  have hu : P.start < z.re := lt_of_le_of_lt G.path_start
    (by simpa only [← G.common_start sign 0] using hz.1)
  have hzero : (P.freeLog (line 0) 0).im = 0 := by
    simpa [line, atHeight] using P.freeLog_real z.re hu 0
  have hpositive : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Real.cos (P.freeLog (line t) 0).im := by
    intro t ht
    have hw := hband t ht
    have href := G.reference_positive sign 0 0 (line t).re hw.1
    have hbuffer := G.retained_buffer sign 0 0 (line t) le_rfl hw
    have hpos : 0 < ((G.determination sign 0).scale 0 (line t)).re :=
      lt_of_lt_of_le (div_pos (Real.exp_pos _)
        (pow_pos (by linarith : 0 < 1 + P.referenceLog 0 (line t).re) _)) hbuffer
    have hid := (G.determination sign 0).free_identity (line t)
      (G.domain_inside sign 0 hw) 0
    change (G.determination sign 0).logarithm 0 (line t) = P.freeLog (line t) 0 at hid
    rw [BandDetermination.scale, hid, Complex.exp_re] at hpos
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
  have hphase := phase_bounds_of_positive_cosine (fun t => (P.freeLog (line t) 0).im)
    (Complex.continuous_im.comp_continuousOn hlog) hzero hpositive
  simpa only [line, one_mul, atHeight_signedHeight] using hphase

#print axioms phase_bounds_of_positive_cosine
#print axioms AngularGeometry.root_vertical_segment
#print axioms AngularGeometry.single_free_principal_phase

end Hilbert16.Blueprint
