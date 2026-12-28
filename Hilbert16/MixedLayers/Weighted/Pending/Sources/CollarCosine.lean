import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.Separation.CollarPhases
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.LargeSlopeCosines
import Hilbert16.Separation.OuterPhase
/-! # Cosine comparisons on entering overlaps -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

/-- Above the lower edge of the good collar of a band room, the cosine of the owning phase is at
most a fixed multiple of `ε_j / Λ_j`. -/
theorem owning_cosine_upper {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain)
    (hlow : (geometry.room sign j).good z.re - (geometry.room sign j).collarWidth z.re ≤
      signedHeight sign z)
    (herror : geometry.error.value z.re ≤ 1 / 2) :
    Real.cos (((geometry.determination sign j).logarithm j z).im) ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / P.rate j z.re) := by
  set u := z.re
  set v := signedHeight sign z
  have hv : atHeight sign u v ∈ (geometry.room sign j).domain := by
    simpa only [u, v, atHeight_signedHeight] using hz
  have hu : (geometry.room sign j).start < u := hz.1
  have hΛ := geometry.rates_positive sign j u hu
  have hε := geometry.epsilon_positive j
  have hπ := Real.pi_pos
  have hC := geometry.constant_positive
  set Λ := P.rate j u
  set err := geometry.error.value u
  have herr0 : 0 ≤ err := geometry.error.nonnegative u
  set good := (geometry.room sign j).good u
  set collar := (geometry.room sign j).collarWidth u
  have hsmall := (geometry.room sign j).collar_small u hu
  have hcollar0 := (geometry.room sign j).collar_positive u hu
  have hcollarup := geometry.collar_width_upper sign j u hu
  have hordered := (geometry.room sign j).ordered u hu
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (geometry.room sign j) hu)
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hv
  set φg := signedPhase geometry sign j j u good with hφg
  have hφgmem : 0 < φg ∧ φg < Real.pi / 2 := geometry.good_phase sign j u hu
  have hcosg : Real.cos φg = geometry.epsilon j / Λ := by
    rw [hφg, cos_signedPhase]; exact geometry.good_equation sign j u hu
  have hy : Real.pi / 2 - φg ≤ Real.pi / 2 * (geometry.epsilon j / Λ) := by
    have hsin : Real.sin (Real.pi / 2 - φg) = geometry.epsilon j / Λ := by
      rw [Real.sin_pi_div_two_sub, hcosg]
    have h := Real.mul_le_sin (by linarith) (by linarith : Real.pi / 2 - φg ≤ Real.pi / 2)
    rw [hsin] at h
    have h2 : 2 / Real.pi * (Real.pi / 2 - φg) * (Real.pi / 2) = Real.pi / 2 - φg := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith
  set w := min v good with hw
  have hwmem : w ∈ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) := by
    constructor
    · rcases le_total v good with h | h
      · rw [hw, min_eq_left h]; exact hvmem.2.1
      · rw [hw, min_eq_right h]; exact hgoodmem.2.1
    · exact (min_le_right _ _).trans_lt hgoodmem.2.2
  have hwv : w ≤ v := min_le_left _ _
  have hwg : w ≤ good := min_le_right _ _
  have hgw : good - w ≤ collar := by
    rcases le_total v good with h | h
    · rw [hw, min_eq_left h]; linarith
    · rw [hw, min_eq_right h]; linarith
  have hmono := (signedPhase_strictMonoOn geometry hu le_rfl (by linarith)).monotoneOn
  have hφw : signedPhase geometry sign j j u w ≤ signedPhase geometry sign j j u v :=
    hmono hwmem ⟨hvmem.2.1, hvmem.2.2⟩ hwv
  have hmv := signedPhase_sub_le geometry (l := j) hu le_rfl hwmem ⟨hgoodmem.2.1, hgoodmem.2.2⟩ hwg
  have hcollarphase : Λ * (1 + err) * (good - w) ≤ 3 / 2 * geometry.constant *
      (geometry.epsilon j / Λ) := by
    have h1 : Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * collar := by
      have hgw0 : 0 ≤ good - w := by linarith
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + err ≤ 3 / 2) hΛ.le
      calc Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * (good - w) :=
            mul_le_mul_of_nonneg_right this hgw0
        _ ≤ Λ * (3 / 2) * collar := mul_le_mul_of_nonneg_left hgw (by positivity)
    have h2 : Λ * (3 / 2) * collar ≤ Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) :=
      mul_le_mul_of_nonneg_left hcollarup (by positivity)
    have h3 : Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) =
        3 / 2 * geometry.constant * (geometry.epsilon j / Λ) := by field_simp
    linarith
  have hφv_low : Real.pi / 2 - signedPhase geometry sign j j u v ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / Λ) := by
    linarith
  have hφv_high : signedPhase geometry sign j j u v < Real.pi / 2 := by
    rcases le_total good v with h | h
    · exact (signedPhase_mem_first_quadrant_of_ge_good geometry hu ⟨h, hvmem.2.2⟩
        (by linarith)).2
    · exact (hmono ⟨hvmem.2.1, hvmem.2.2⟩ ⟨hgoodmem.2.1, hgoodmem.2.2⟩ h).trans_lt hφgmem.2
  have hcos : Real.cos (((geometry.determination sign j).logarithm j (atHeight sign u v)).im) =
      Real.sin (Real.pi / 2 - signedPhase geometry sign j j u v) := by
    rw [← cos_signedPhase, Real.sin_pi_div_two_sub]
  rw [atHeight_signedHeight] at hcos
  rw [hcos]
  exact (Real.sin_le (by linarith)).trans hφv_low


/-- On an entering overlap the cosine of the preceding band is small against any later
retained cosine once its rate gap pays the fixed collar constant. -/
theorem collar_cosine_ratio {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) (hjl : j < l)
    (hlow : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re ≤ signedHeight sign z)
    (hheight : 0 ≤ signedHeight sign z) (herr : G.error.value z.re ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hgap : 6 * (Real.pi / 2 + 3 / 2 * G.constant) * G.epsilon j ≤
      δ * (P.rate j z.re - P.rate l z.re)) :
    Real.cos ((G.determination sign j).logarithm j z).im ≤
      δ * Real.cos ((G.determination sign j).logarithm l z).im := by
  let v := signedHeight sign z
  have hv : atHeight sign z.re v ∈ (G.room sign j).domain := by
    simpa [v, atHeight_signedHeight] using hz
  have hj : 0 < P.rate j z.re := G.rates_positive sign j z.re hz.1
  have hl : 0 < P.rate l z.re := G.rates_positive sign l z.re (by
    rw [G.common_start]
    have h := hz.1
    rwa [G.common_start] at h)
  have horder := G.real_rate_order sign j j l z.re hz.1 hjl
  let d : ℝ := (P.rate j z.re - P.rate l z.re) / P.rate j z.re
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hj.le
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [div_le_one hj]
    linarith
  have hcosj : 0 ≤ Real.cos (signedPhase G sign j j z.re v) :=
    (cos_signedPhase_pos G hv le_rfl).le
  have hmin : d ≤ min 1 (Real.cos (signedPhase G sign j j z.re v) + d) :=
    le_min hd1 (by linarith)
  have hgain := cos_later_ge_min_rate_gap G hv le_rfl hjl hheight herr
  have hgain' : d / 6 ≤ Real.cos ((G.determination sign j).logarithm l z).im := by
    have h := (div_le_div_of_nonneg_right hmin (by norm_num : (0 : ℝ) ≤ 6)).trans hgain
    simpa only [d, cos_signedPhase, v, atHeight_signedHeight] using h
  have hupper := owning_cosine_upper G hz hlow herr
  have hpay : (Real.pi / 2 + 3 / 2 * G.constant) * (G.epsilon j / P.rate j z.re) ≤
      δ * (d / 6) := by
    have heq : δ * (d / 6) =
        (δ * (P.rate j z.re - P.rate l z.re) / 6) / P.rate j z.re := by
      dsimp [d]
      ring
    rw [heq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hj.le
  exact hupper.trans (hpay.trans (mul_le_mul_of_nonneg_left hgain' hδ))

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
