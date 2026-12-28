import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-!
Retained positive buffers keep the owning phase in its first quadrant
throughout the outer part of each original angular room. The good-contour
equation then gives a quantitative lower bound for the imaginary scale.
Source: §3, lines 379–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every retained scale has strictly positive real part throughout its
original angular room, by its prescribed positive buffer. -/
theorem scale_re_pos_on_band (geometry : AngularGeometry P) {sign : Bool}
    {j r : Fin m} {z : ℂ} (hjr : j ≤ r) (hz : z ∈ (geometry.room sign j).domain) :
    0 < ((geometry.determination sign j).scale r z).re := by
  have href := geometry.reference_positive sign j r z.re hz.1
  have hpos : 0 < P.scale r z.re / (1 + P.referenceLog r z.re) ^ geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpos.trans_le (geometry.retained_buffer sign j r z hjr hz)

/-- The owning phase stays in the first quadrant above good, including
the extra room beyond the old side. Positivity forbids crossing pi/2. -/
theorem signedPhase_mem_first_quadrant_of_ge_good (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u v : ℝ}
    (hu : (geometry.room sign j).start < u)
    (hv : v ∈ Ico ((geometry.room sign j).good u) ((geometry.room sign j).upper u))
    (herror : geometry.error.value u < 1) :
    signedPhase geometry sign j j u v ∈ Ioo 0 (Real.pi / 2) := by
  let good := (geometry.room sign j).good u
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp (good_height_mem_band
    (geometry.room sign j) hu)
  have hband (t : ℝ) (ht : t ∈ Icc good v) :
      atHeight sign u t ∈ (geometry.room sign j).domain :=
    (atHeight_mem_band_iff _ _ _).mpr
      ⟨hu, hgoodmem.2.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
  have hphaseGood := geometry.good_phase sign j u hu
  have hmono := (signedPhase_strictMonoOn geometry hu le_rfl herror).monotoneOn
  have hvband : v ∈ Ioo ((geometry.room sign j).lower u)
      ((geometry.room sign j).upper u) := ⟨hgoodmem.2.1.trans_le hv.1, hv.2⟩
  have hpositive : 0 < signedPhase geometry sign j j u v :=
    hphaseGood.1.trans_le (hmono hgoodmem.2 hvband hv.1)
  refine ⟨hpositive, ?_⟩
  by_contra h
  have hcontinuous : ContinuousOn (signedPhase geometry sign j j u) (Icc good v) :=
    fun t ht => (hasDerivAt_signedPhase geometry (hband t ht)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hphase⟩ := intermediate_value_Icc hv.1 hcontinuous
    ⟨hphaseGood.2.le, le_of_not_gt h⟩
  have hscale := scale_re_pos_on_band geometry le_rfl (hband t ht)
  have hcos : Real.cos (((geometry.determination sign j).logarithm j
      (atHeight sign u t)).im) = 0 := by
    have : Real.cos (signedPhase geometry sign j j u t) = 0 := by
      rw [hphase, Real.cos_pi_div_two]
    cases sign <;> simpa [signedPhase, lateralSign] using this
  simp only [BandDetermination.scale, Complex.exp_re, hcos, mul_zero, lt_self_iff_false] at hscale

/-- Above good, a sufficiently large owning speed makes at least half
the scale norm point in the selected imaginary direction. -/
theorem signed_scale_im_ge_half_norm_of_ge_good (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u v : ℝ}
    (hu : (geometry.room sign j).start < u)
    (hv : v ∈ Ico ((geometry.room sign j).good u) ((geometry.room sign j).upper u))
    (herror : geometry.error.value u < 1)
    (hrate : 2 * geometry.epsilon j ≤ P.rate j u) :
    ‖(geometry.determination sign j).scale j (atHeight sign u v)‖ / 2 ≤
      lateralSign sign * ((geometry.determination sign j).scale j (atHeight sign u v)).im := by
  let phase := signedPhase geometry sign j j u v
  have hphase := signedPhase_mem_first_quadrant_of_ge_good geometry hu hv herror
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp
    (good_height_mem_band (geometry.room sign j) hu)
  have hmono := (signedPhase_strictMonoOn geometry hu le_rfl herror).monotoneOn
  have hle := hmono hgoodmem.2 ⟨hgoodmem.2.1.trans_le hv.1, hv.2⟩ hv.1
  have hphaseGood := geometry.good_phase sign j u hu
  have hcosBound := Real.cos_le_cos_of_nonneg_of_le_pi hphaseGood.1.le
    (hphase.2.le.trans (by linarith [Real.pi_pos])) hle
  have hcosGood : Real.cos (signedPhase geometry sign j j u ((geometry.room sign j).good u)) =
      geometry.epsilon j / P.rate j u := by
    have h := geometry.good_equation sign j u hu
    cases sign <;> simpa [signedPhase, lateralSign] using h
  change Real.cos phase ≤ Real.cos
    (signedPhase geometry sign j j u ((geometry.room sign j).good u)) at hcosBound
  rw [hcosGood] at hcosBound
  have hcosHalf : Real.cos phase ≤ 1 / 2 := hcosBound.trans
    ((div_le_iff₀ (geometry.rates_positive sign j u hu)).mpr (by linarith))
  have hcosPos : 0 ≤ Real.cos phase :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphase.1, Real.pi_pos], hphase.2.le⟩
  have hsinPos : 0 < Real.sin phase :=
    Real.sin_pos_of_pos_of_lt_pi hphase.1 (hphase.2.trans (by linarith [Real.pi_pos]))
  have hsinHalf : 1 / 2 ≤ Real.sin phase := by
    nlinarith [Real.sin_sq_add_cos_sq phase]
  have hsin : Real.sin phase = lateralSign sign * Real.sin
      (((geometry.determination sign j).logarithm j (atHeight sign u v)).im) := by
    cases sign <;> simp [phase, signedPhase, lateralSign]
  have h := mul_le_mul_of_nonneg_left hsinHalf
    (Real.exp_pos (((geometry.determination sign j).logarithm j (atHeight sign u v)).re)).le
  rw [hsin] at h
  simpa only [BandDetermination.scale, Complex.norm_exp, Complex.exp_im,
    div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul] using h

end Hilbert16.Separation

#print axioms Hilbert16.Separation.scale_re_pos_on_band
#print axioms Hilbert16.Separation.signedPhase_mem_first_quadrant_of_ge_good
#print axioms Hilbert16.Separation.signed_scale_im_ge_half_norm_of_ge_good
