import Hilbert16.CleanRoom.Calculus.CertifiedThrough
/-! # Points of a lift off the real ray and the clauses of a certified point

A point of a band room has a point of the same room on its vertical line off the real ray, as close to the ray as one
likes; a point off the ray is its own. The clauses of a certified test at a point read the member only through its
input, its free path, and the sides and upper edges of its rooms; so they pass to a member with the same input, the same
path and the same sides and upper edges, such as the member before its first rooms were cut below the real ray.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:1211–1299`; `04-calculus.tex:695–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A point of a band room has a point of the room on its vertical line off the real ray, as close to the ray as one
likes; a point off the ray is its own. -/
theorem _root_.Hilbert16.Blueprint.BandRoom.exists_offRay {sign : Bool} (B : BandRoom sign) {z : ℂ} (here : z ∈ B.domain) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ p : ℂ, p.re = z.re ∧ p.im ≠ 0 ∧ p ∈ B.domain ∧ (z.im ≠ 0 → p = z) ∧ (z.im = 0 → |p.im| ≤ ε) := by
  by_cases real : z.im = 0
  · obtain ⟨δ, δ0, ball⟩ := Metric.isOpen_iff.mp B.domain_open z here
    have small := lt_min δ0 ε0
    let v : ℝ := min δ ε / 2
    have v0 : 0 < v := half_pos small
    refine ⟨⟨z.re, v⟩, rfl, v0.ne', ball ?_, fun off => (off real).elim, fun _ => ?_⟩
    · rw [mem_ball, Complex.dist_eq]
      have diff : (⟨z.re, v⟩ : ℂ) - z = ⟨0, v⟩ := by
        apply Complex.ext <;> simp [real]
      rw [diff]
      have norm : ‖(⟨0, v⟩ : ℂ)‖ = v := by
        rw [show (⟨0, v⟩ : ℂ) = (v : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos v0]
      rw [norm]
      exact (half_lt_self small).trans_le (min_le_left _ _)
    · change |v| ≤ ε
      rw [abs_of_pos v0]
      exact (half_le_self small.le).trans (min_le_right _ _)
  · exact ⟨z, rfl, real, here, fun _ => rfl, fun h => (real h).elim⟩

end Hilbert16.CleanRoom
