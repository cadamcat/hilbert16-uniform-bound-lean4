import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.CollarPhases
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
/-! # Later cosines on the collars without the constant of the geometry

On a room whose error is at most `1 / 2`, a nonnegative height times the rate of the band is below `π`: up to the good
contour the band phase is below `π / 2` (`good_phase`), from there to the top of the room it stays in the first quadrant
(`signedPhase_mem_first_quadrant_of_ge_good`), and it is at least the height times the rate times `1 / 2`
(`signedPhase_bounds`). With the quarter bound of the collar (`collar_width_quarter`), a later cosine from the lower edge
of the owning collar upward is at most six times `(ε_j + Λ_j - Λ_l)/Λ_j`
(`later_cos_le_from_lower_collar_absolute`), a number in place of `2 + 2 C` with `C` the constant of the geometry.
Source: `02-flags.tex:581–600,636–655`; `03-separation.tex:617–630`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

namespace Hilbert16.CleanRoom

section Phase

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- On a room whose error is at most `1 / 2`, a nonnegative height times the rate of the band is below `π`. -/
theorem room_height_mul_rate_lt_pi (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain) (hvpos : 0 ≤ v)
    (herror : geometry.error.value u ≤ 1 / 2) : v * P.rate j u < Real.pi := by
  have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hv
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (geometry.room sign j) hu)
  have hΛ := geometry.rates_positive sign j u hu
  have herr0 := geometry.error.nonnegative u
  have hgood0 : 0 < (geometry.room sign j).good u := ((geometry.room sign j).collar_small u hu).1
  have key : ∀ t, (geometry.room sign j).good u ≤ t → t < (geometry.room sign j).upper u →
      t * P.rate j u < Real.pi := by
    intro t ht1 ht2
    have htmem : atHeight sign u t ∈ (geometry.room sign j).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨hu, hgoodmem.2.1.trans_le ht1, ht2⟩
    have hq := signedPhase_mem_first_quadrant_of_ge_good geometry hu ⟨ht1, ht2⟩ (by linarith)
    have ht0 : 0 ≤ t := hgood0.le.trans ht1
    have hb := (signedPhase_bounds geometry htmem le_rfl ht0).1
    have hhalf : t * P.rate j u * (1 / 2) ≤ t * P.rate j u * (1 - geometry.error.value u) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht0 hΛ.le)
    linarith [hq.2]
  rcases le_total ((geometry.room sign j).good u) v with h | h
  · exact key v h hvmem.2.2
  · calc v * P.rate j u ≤ (geometry.room sign j).good u * P.rate j u := mul_le_mul_of_nonneg_right h hΛ.le
      _ < Real.pi := key _ le_rfl hgoodmem.2.2

/-- From the lower edge of the owning collar upward, a later cosine is at most six times `(ε_j + Λ_j - Λ_l)/Λ_j`:
a number, read from the quarter bound of the collar and the room below the vertical direction, not from the constant of
the geometry. Source: `03-separation.tex:617–630`. -/
theorem later_cos_le_from_lower_collar_absolute (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hjl : j < l)
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hlow : (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤ v)
    (herror : geometry.error.value u ≤ 1 / 2) :
    Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) ≤
      6 * ((geometry.epsilon j + (P.rate j u - P.rate l u)) / P.rate j u) := by
  have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
  have hΛ := geometry.rates_positive sign j u hu
  have hε := geometry.epsilon_positive j
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  set Λ := P.rate j u with hΛdef
  set Dg := P.rate j u - P.rate l u with hDg
  have hDg0 : 0 < Dg := by
    have := geometry.real_rate_order sign j j l u hu hjl
    linarith
  set err := geometry.error.value u with herr
  have herr0 : 0 ≤ err := geometry.error.nonnegative u
  set good := (geometry.room sign j).good u with hgooddef
  set collar := (geometry.room sign j).collarWidth u with hcollardef
  have hsmall := (geometry.room sign j).collar_small u hu
  have hcollar0 := (geometry.room sign j).collar_positive u hu
  have hcollarq := geometry.collar_width_quarter sign j u hu
  have hordered := (geometry.room sign j).ordered u hu
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (geometry.room sign j) hu)
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hv
  -- the good phase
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
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ Real.pi / 2)
    linarith
  -- the owning phase at the point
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
  have hcollarphase : Λ * (1 + err) * (good - w) ≤ 3 / 8 * (geometry.epsilon j / Λ) := by
    have h1 : Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * collar := by
      have hgw0 : 0 ≤ good - w := by linarith
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + err ≤ 3 / 2) hΛ.le
      calc Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * (good - w) :=
            mul_le_mul_of_nonneg_right this hgw0
        _ ≤ Λ * (3 / 2) * collar := mul_le_mul_of_nonneg_left hgw (by positivity)
    have h2 : Λ * (3 / 2) * collar ≤ Λ * (3 / 2) * (geometry.epsilon j / (4 * Λ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcollarq (by positivity)
    have h3 : Λ * (3 / 2) * (geometry.epsilon j / (4 * Λ ^ 2)) = 3 / 8 * (geometry.epsilon j / Λ) := by
      field_simp; ring
    linarith
  have hφv_low : Real.pi / 2 - signedPhase geometry sign j j u v ≤
      (Real.pi / 2 + 3 / 8) * (geometry.epsilon j / Λ) := by
    linarith
  have hφv_high : signedPhase geometry sign j j u v < Real.pi / 2 := by
    rcases le_total good v with h | h
    · exact (signedPhase_mem_first_quadrant_of_ge_good geometry hu ⟨h, hvmem.2.2⟩
        (by linarith)).2
    · exact (hmono ⟨hvmem.2.1, hvmem.2.2⟩ ⟨hgoodmem.2.1, hgoodmem.2.2⟩ h).trans_lt hφgmem.2
  -- the later phase
  have hvpos : 0 ≤ v := by linarith
  have hψ0 := signedPhase_nonnegative geometry hv hjl.le hvpos (by linarith)
  have hψle := signedPhase_le_owning geometry hv hjl.le hvpos (by linarith)
  obtain ⟨_, hgaphigh⟩ := signedPhase_gap_bounds geometry hv hjl hvpos
  have hvwidth : v ≤ Real.pi / Λ := by
    have h := room_height_mul_rate_lt_pi geometry hv hvpos herror
    rw [le_div_iff₀ hΛ]
    exact h.le
  set ψ := signedPhase geometry sign j l u v with hψ
  have hgapterm : v * Dg * (1 + err) ≤ 3 / 2 * Real.pi * (Dg / Λ) := by
    have hvD : 0 ≤ v * Dg := mul_nonneg hvpos hDg0.le
    have h1 : v * Dg * (1 + err) ≤ v * Dg * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hvD
    have h2 := mul_le_mul_of_nonneg_right hvwidth hDg0.le
    have h3 : Real.pi / Λ * Dg = Real.pi * (Dg / Λ) := by ring
    linarith
  have hupper : Real.pi / 2 - ψ ≤ 6 * ((geometry.epsilon j + Dg) / Λ) := by
    have hsplit : (geometry.epsilon j + Dg) / Λ = geometry.epsilon j / Λ + Dg / Λ := add_div _ _ _
    have hεΛ : 0 ≤ geometry.epsilon j / Λ := by positivity
    have hDΛ : 0 ≤ Dg / Λ := by positivity
    rw [hsplit]
    have h1 : (Real.pi / 2 + 3 / 8) * (geometry.epsilon j / Λ) ≤ 6 * (geometry.epsilon j / Λ) :=
      mul_le_mul_of_nonneg_right (by linarith) hεΛ
    have h2 : 3 / 2 * Real.pi * (Dg / Λ) ≤ 6 * (Dg / Λ) :=
      mul_le_mul_of_nonneg_right (by linarith) hDΛ
    linarith
  have hcos : Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) =
      Real.sin (Real.pi / 2 - ψ) := by
    rw [← cos_signedPhase, Real.sin_pi_div_two_sub]
  rw [hcos]
  exact (Real.sin_le (by linarith)).trans hupper

end Phase

#print axioms room_height_mul_rate_lt_pi
#print axioms later_cos_le_from_lower_collar_absolute

end Hilbert16.CleanRoom
