import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
import Hilbert16.Separation.GoodPhase
/-! # Retained phases on an entire band room -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The retained lower buffer forces a strictly positive cosine on the full original room. -/
theorem retained_cos_pos (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    {z : ℂ} (hjl : j ≤ l) (hz : z ∈ (G.room sign j).domain) :
    0 < Real.cos (((G.determination sign j).logarithm l z).im) := by
  have hlog := G.reference_positive sign j l z.re hz.1
  have hbuf := G.retained_buffer sign j l z hjl hz
  have hpos : 0 < ((G.determination sign j).scale l z).re :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)) hbuf
  rw [BandDetermination.scale, Complex.exp_re] at hpos
  by_contra h
  have hc : Real.cos (((G.determination sign j).logarithm l z).im) ≤ 0 := le_of_not_gt h
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (Real.exp_pos (((G.determination sign j).logarithm l z).re)).le hc
  linarith

/-- A retained phase cannot cross the first zero of its cosine between the selected good
contour and the top of the original room. -/
theorem owning_phase_lt_half_pi (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u v : ℝ} (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (he : G.error.value u < 1) :
    signedPhase G sign j j u v < Real.pi / 2 := by
  let g := (G.room sign j).good u
  have hu : (G.room sign j).start < u := by simpa only [atHeight_re] using hv.1
  have hg := good_height_mem_band (G.room sign j) hu
  have hgood : signedPhase G sign j j u g < Real.pi / 2 := (G.good_phase sign j u hu).2
  have hmono := (signedPhase_strictMonoOn G hu (le_refl j) he).monotoneOn
  by_cases hvg : v ≤ g
  · exact (hmono ((atHeight_mem_band_iff _ _ _).mp hv).2
      ((atHeight_mem_band_iff _ _ _).mp hg).2 hvg).trans_lt hgood
  have hgv : g ≤ v := (lt_of_not_ge hvg).le
  have hseg : ∀ t ∈ Icc g v, atHeight sign u t ∈ (G.room sign j).domain := by
    intro t ht
    apply (atHeight_mem_band_iff _ _ _).mpr
    have hg' := (atHeight_mem_band_iff _ _ _).mp hg
    have hv' := (atHeight_mem_band_iff _ _ _).mp hv
    exact ⟨hu, hg'.2.1.trans_le ht.1, ht.2.trans_lt hv'.2.2⟩
  have hcont : ContinuousOn (signedPhase G sign j j u) (Icc g v) := by
    intro t ht
    exact (hasDerivAt_signedPhase G (hseg t ht)).continuousAt.continuousWithinAt
  by_contra hnot
  obtain ⟨t, ht, hphase⟩ := intermediate_value_Icc hgv hcont
    (show Real.pi / 2 ∈ Icc (signedPhase G sign j j u g) (signedPhase G sign j j u v) from
      ⟨hgood.le, le_of_not_gt hnot⟩)
  have hcos := retained_cos_pos G (le_refl j) (hseg t ht)
  have hcos' : 0 < Real.cos (signedPhase G sign j j u t) := by
    cases sign <;> simpa [signedPhase, lateralSign] using hcos
  rw [hphase, Real.cos_pi_div_two] at hcos'
  exact (lt_irrefl (0 : ℝ)) hcos'

/-- The relative imaginary-part estimate is the same estimate in signed height coordinates. -/
theorem signed_phase_error (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    {u v : ℝ} (hjl : j ≤ l) (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hvpos : 0 ≤ v) :
    |signedPhase G sign j l u v - v * P.rate l u| ≤ G.error.value u * v * P.rate l u := by
  have h := G.angular_imaginary sign j l (atHeight sign u v) hjl hv
  rw [atHeight_re, atHeight_im] at h
  cases sign with
  | false =>
    have h' : |((G.determination false j).logarithm l (atHeight false u v)).im +
        v * P.rate l u| ≤ G.error.value u * v * P.rate l u := by
      simpa [lateralSign, abs_of_nonneg hvpos, mul_assoc] using h
    simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [show -((G.determination false j).logarithm l (atHeight false u v)).im -
      v * P.rate l u = -(((G.determination false j).logarithm l (atHeight false u v)).im +
        v * P.rate l u) by ring, abs_neg]
    exact h'
  | true =>
    simpa [signedPhase, lateralSign, abs_of_nonneg hvpos, mul_assoc] using h

end Hilbert16.MixedLayers.ChargeLeadTransition
