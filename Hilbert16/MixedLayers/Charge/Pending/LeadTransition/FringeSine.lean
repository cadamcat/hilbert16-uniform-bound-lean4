import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.PhaseRange
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # A sine margin above the inner edge of a good collar -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The owning phase has a fixed sine margin from the lower edge of the good collar through
the full retained room above it. The hypotheses are numerical tails of the common controls. -/
theorem owning_sine_ge_half (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u v : ℝ} (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hheight : (G.room sign j).good u - (G.room sign j).collarWidth u < v)
    (he : G.error.value u ≤ 1 / 10)
    (herr : G.error.value u * G.constant ≤ 1 / 100)
    (heps : G.epsilon j / P.rate j u ≤ 1 / 10) :
    1 / 2 ≤ Real.sin (signedPhase G sign j j u v) := by
  let g := (G.room sign j).good u
  let Λ := P.rate j u
  let e := G.error.value u
  let φ := signedPhase G sign j j u
  have hu : (G.room sign j).start < u := by simpa only [atHeight_re] using hv.1
  have hΛ : 0 < Λ := G.rates_positive sign j u hu
  have he0 : 0 ≤ e := G.error.nonnegative u
  have hsmall := (G.room sign j).collar_small u hu
  have hg0 : 0 < g := hsmall.1
  have hv0 : 0 ≤ v := by dsimp [g] at hg0; linarith [hsmall.2]
  have hg := good_height_mem_band (G.room sign j) hu
  have hmono := (signedPhase_strictMonoOn G hu (le_refl j) (by linarith)).monotoneOn
  have hφ0 : 0 ≤ φ v := signedPhase_nonnegative G hv (le_refl j) hv0 (by linarith)
  have hφtop : φ v < Real.pi / 2 := owning_phase_lt_half_pi G hv (by linarith)
  have hφg0 : 0 < φ g := (G.good_phase sign j u hu).1
  have hcosg : Real.cos (φ g) = G.epsilon j / Λ := by
    have h := G.good_equation sign j u hu
    cases sign <;> simpa [φ, signedPhase, lateralSign, g, Λ] using h
  have hgoodWidth : g * Λ ≤ G.constant := by
    have h := G.angular_width sign j (atHeight sign u g) hg
    have hwidth : g ≤ G.constant / Λ := by
      cases sign <;> simpa [atHeight_im, atHeight_re, lateralSign, abs_of_pos hg0, Λ] using h
    exact (le_div_iff₀ hΛ).mp hwidth
  have hcollar : (G.room sign j).collarWidth u * Λ ≤ (G.epsilon j / Λ) / 4 := by
    calc
      (G.room sign j).collarWidth u * Λ ≤ (G.epsilon j / (4 * Λ ^ 2)) * Λ :=
        mul_le_mul_of_nonneg_right (G.collar_width_quarter sign j u hu) hΛ.le
      _ = _ := by field_simp [hΛ.ne'] <;> ring
  have hcos : Real.cos (φ v) ≤ 1 / 5 := by
    by_cases hgv : g ≤ v
    · have hphase := hmono ((atHeight_mem_band_iff _ _ _).mp hg).2
        ((atHeight_mem_band_iff _ _ _).mp hv).2 hgv
      have h := Real.cos_le_cos_of_nonneg_of_le_pi hφg0.le
        (hφtop.le.trans (by linarith [Real.pi_pos])) hphase
      rw [hcosg] at h
      linarith
    · have hvg : v ≤ g := (lt_of_not_ge hgv).le
      have hphase := hmono ((atHeight_mem_band_iff _ _ _).mp hv).2
        ((atHeight_mem_band_iff _ _ _).mp hg).2 hvg
      have hgvError := signed_phase_error G (le_refl j) hg hg0.le
      have hvError := signed_phase_error G (le_refl j) hv hv0
      have hdiff : φ g - φ v ≤ (g - v) * Λ + e * (g + v) * Λ := by
        have hgUpper := (abs_le.mp hgvError).2
        have hvLower := (abs_le.mp hvError).1
        change |φ g - g * Λ| ≤ e * g * Λ at hgvError
        change |φ v - v * Λ| ≤ e * v * Λ at hvError
        have hgUpper' := (abs_le.mp hgvError).2
        have hvLower' := (abs_le.mp hvError).1
        nlinarith
      have hvgRate : v * Λ ≤ g * Λ := mul_le_mul_of_nonneg_right hvg hΛ.le
      have hsum : e * (g + v) * Λ ≤ 2 * (e * G.constant) := by
        have h := mul_le_mul_of_nonneg_left (show g * Λ + v * Λ ≤ 2 * G.constant by linarith) he0
        nlinarith
      have hdist : (g - v) * Λ ≤ (G.room sign j).collarWidth u * Λ :=
        mul_le_mul_of_nonneg_right (by dsimp [g]; linarith) hΛ.le
      have hdiffSmall : φ g - φ v ≤ 1 / 10 := by
        change e * G.constant ≤ 1 / 100 at herr
        change G.epsilon j / Λ ≤ 1 / 10 at heps
        nlinarith
      have hcosdiff := Real.abs_cos_sub_cos_le (φ v) (φ g)
      have hphaseabs : |φ v - φ g| = φ g - φ v := by
        rw [abs_of_nonpos (sub_nonpos.mpr hphase)]
        ring
      rw [hphaseabs] at hcosdiff
      have hcosUpper := (abs_le.mp hcosdiff).2
      rw [hcosg] at hcosUpper
      linarith
  have hcos0 : 0 ≤ Real.cos (φ v) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hφtop.le
  have hsin0 : 0 ≤ Real.sin (φ v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hcosSq : Real.cos (φ v) ^ 2 ≤ 1 / 25 := by
    nlinarith [mul_nonneg hcos0 (sub_nonneg.mpr hcos)]
  by_contra hn
  have hn' : Real.sin (φ v) < 1 / 2 := lt_of_not_ge hn
  have hsinProd := mul_nonneg hsin0 (sub_nonneg.mpr hn'.le)
  nlinarith [Real.sin_sq_add_cos_sq (φ v)]

end Hilbert16.MixedLayers.ChargeLeadTransition
