import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
/-! # Above a collar, read at one point

A fringe point of a given geometry has band phase in `(0, π / 2)` with cosine at most `(51 / 40) ε / Λ`. A second
geometry with the same band logarithm at that point and an angle over its rate at least `51 / 20` times as large sees
the same phase there, so its own phase, monotone along its own vertical line, puts the point strictly above its collar. Only the
values at the point are compared; the two determinations may differ elsewhere.
Source: `03-separation.tex:106–112,244–251,1065–1102`; `02-flags.tex:581–634`; `04-calculus.tex:528–534`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- A phase moving at speed `Λ (1 ± e)` with cosine at most `ε / (2 Λ)` at a height `h`, in `[0, π]` there, lies above
the good height where its cosine is `ε / Λ`, by more than a collar width `ε / (4 Λ ^ 2)`. -/
theorem above_collar_of_cos {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hε : 0 < ε)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b)
    (hcg : Real.cos (φ g) = ε / Λ) (hpg : 0 < φ g ∧ φ g < Real.pi / 2)
    (hph : 0 ≤ φ h ∧ φ h ≤ Real.pi) (hch : Real.cos (φ h) ≤ ε / Λ / 2)
    (hw : w ≤ ε / (4 * Λ ^ 2)) :
    g + w < h := by
  have mono : MonotoneOn φ (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) (f' := f')
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hder v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).1
      have h2 : e * Λ ≤ Λ := by nlinarith
      linarith
  have hd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => (1 + e) * Λ * v - φ v) ((1 + e) * Λ * 1 - f' v) v :=
    fun v hv => ((hasDerivAt_id' v).const_mul ((1 + e) * Λ)).sub (hder v hv)
  have lip : MonotoneOn (fun v => (1 + e) * Λ * v - φ v) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (f' := fun v => (1 + e) * Λ * 1 - f' v)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).2
      show 0 ≤ (1 + e) * Λ * 1 - f' v
      linarith
  have htpos : 0 < ε / Λ := div_pos hε hΛ
  have hphase : φ g < φ h := by
    by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi hph.1 (by linarith [Real.pi_pos, hpg.2]) hle
    linarith
  have hlt : g < h := by
    by_contra hle
    push Not at hle
    have := mono hh hg hle
    linarith
  have hheight : φ h - φ g ≤ (1 + e) * Λ * (h - g) := by
    have h3 : (1 + e) * Λ * g - φ g ≤ (1 + e) * Λ * h - φ h := lip hg hh hlt.le
    have : (1 + e) * Λ * (h - g) = (1 + e) * Λ * h - (1 + e) * Λ * g := by ring
    linarith
  have hdiff : ε / Λ / 2 ≤ φ h - φ g := by
    have h' := (abs_le.1 (Real.abs_cos_sub_cos_le (φ g) (φ h))).2
    rw [hcg, abs_sub_comm, abs_of_pos (by linarith : 0 < φ h - φ g)] at h'
    linarith
  have a1 : Λ * w ≤ ε / Λ / 4 := by
    have h1 : w * (4 * Λ ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).1 hw
    have h2 : Λ * w * (4 * Λ) ≤ ε := by nlinarith
    have h3 : Λ * w ≤ ε / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : ε / (4 * Λ) = ε / Λ / 4 := by ring
    linarith
  have hsum : (1 + e) * Λ * w < ε / Λ / 2 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 he) htpos.le]
  have hX : (1 + e) * Λ * w < (1 + e) * Λ * (h - g) := by linarith
  have hpos : 0 < (1 + e) * Λ := mul_pos (by linarith) hΛ
  have := lt_of_mul_lt_mul_left hX hpos.le
  linarith

end Hilbert16.CleanRoom
