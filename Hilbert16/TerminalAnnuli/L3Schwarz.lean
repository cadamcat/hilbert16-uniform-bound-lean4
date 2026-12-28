import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3SpecData
/-!
# Fast-only Schwarz bound for the straightened factor

Along the complex line that scales the fast straightened profiles, the
straightened factor is analytic, equal to one at the origin and bounded by
its field bound; the one-variable Schwarz lemma bounds its deviation from
one linearly by the largest fast profile.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

/-- Schwarz bound along a complex line. -/
theorem schwarz_line {n : ℕ} (g : ComplexSpace n → ℂ) (U : Set (ComplexSpace n))
    (hg : AnalyticOnNhd ℂ g U) (w0 v : ComplexSpace n) (R₁ R₂ : ℝ)
    (hU : ∀ μ : ℂ, ‖μ‖ < R₁ → w0 + μ • v ∈ U)
    (hb : ∀ μ : ℂ, ‖μ‖ < R₁ → ‖g (w0 + μ • v) - g w0‖ ≤ R₂)
    (μ0 : ℂ) (hμ0 : ‖μ0‖ < R₁) :
    ‖g (w0 + μ0 • v) - g w0‖ ≤ R₂ / R₁ * ‖μ0‖ := by
  set f : ℂ → ℂ := fun μ => g (w0 + μ • v) with hf
  have hd : DifferentiableOn ℂ f (ball 0 R₁) := by
    intro μ hμ
    have hμ' : ‖μ‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hμ
    have h1 : AnalyticAt ℂ (fun μ : ℂ => w0 + μ • v) μ :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (AnalyticAt.comp (g := g) (f := fun μ : ℂ => w0 + μ • v) (hg _ (hU μ hμ')) h1
      ).differentiableAt.differentiableWithinAt
  have hf0 : f 0 = g w0 := by simp [hf]
  have hmaps : MapsTo f (ball 0 R₁) (closedBall (f 0) R₂) := by
    intro μ hμ
    have hμ' : ‖μ‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hμ
    rw [mem_closedBall, hf0, dist_eq_norm]
    exact hb μ hμ'
  have hmem : μ0 ∈ ball (0 : ℂ) R₁ := by simpa [mem_ball, dist_zero_right] using hμ0
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hmem
  rw [hf0, dist_eq_norm, dist_zero_right] at h
  exact h

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The fast-scaling line through the fast-zero point. -/
theorem fast_line (w : ComplexSpace (k + r + 1)) (μ : ℂ) :
    wo (fast0 S0 w + μ • (w - fast0 S0 w)) = wo w ∧
      ∀ j, wy (fast0 S0 w + μ • (w - fast0 S0 w)) j =
        if j ∈ S0 then wy w j else μ * wy w j := by
  constructor
  · funext i
    simp [wo, fast0]
  · intro j
    by_cases hj : j ∈ S0
    · simp [wy, fast0, hj]
    · simp [wy, fast0, hj]

theorem fast_line_mem (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) (s : ℝ) (hs : 0 < s)
    (hf : ∀ j ∉ S0, ‖wy w j‖ ≤ s) (μ : ℂ) (hμ : ‖μ‖ < T.rF / s) :
    fast0 S0 w + μ • (w - fast0 S0 w) ∈ T.dom := by
  obtain ⟨ho, hsl, _⟩ := hw
  obtain ⟨hwo, hwy⟩ := fast_line w μ
  refine ⟨?_, ?_, ?_⟩
  · show ‖wo _ - T.o0‖ < T.δ / 2
    rw [hwo]; exact ho
  · show ‖slowRestrict S0 (wy _)‖ < T.r0
    have e : slowRestrict S0 (wy (fast0 S0 w + μ • (w - fast0 S0 w))) =
        slowRestrict S0 (wy w) := by
      funext i
      simp only [slowRestrict]
      rw [hwy, if_pos (S0.orderIsoOfFin rfl i).2]
    rw [e]; exact hsl
  · intro j hj
    show ‖wy _ j‖ < T.rF
    rw [hwy, if_neg hj, norm_mul]
    calc ‖μ‖ * ‖wy w j‖ ≤ ‖μ‖ * s := mul_le_mul_of_nonneg_left (hf j hj) (norm_nonneg _)
      _ < T.rF / s * s := mul_lt_mul_of_pos_right hμ hs
      _ = T.rF := by field_simp

/-- Fast-only Schwarz bound of the straightened factor. -/
theorem field_fast_bound (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) (s : ℝ) (hs : 0 < s)
    (hsr : s < T.rF) (hf : ∀ j ∉ S0, ‖wy w j‖ ≤ s) :
    ‖T.field.value w - 1‖ ≤ (T.F.bound * (4 / 3) + 2) / T.rF * s := by
  have hrF := T.rF_pos
  have h1 : T.field.value (fast0 S0 w) = 1 :=
    l3_value_one T _ (T.fast0_mem w hw) (fun j hj => by rw [wy_fast0]; simp [hj])
  have hR₁ : (1 : ℝ) < T.rF / s := by rw [lt_div_iff₀ hs]; linarith
  have h := schwarz_line T.field.value T.dom T.field.analytic (fast0 S0 w)
    (w - fast0 S0 w) (T.rF / s) (T.F.bound * (4 / 3) + 2)
    (fun μ hμ => T.fast_line_mem w hw s hs hf μ hμ)
    (fun μ hμ => by
      have hm := T.fast_line_mem w hw s hs hf μ hμ
      rw [h1]
      calc ‖T.field.value (fast0 S0 w + μ • (w - fast0 S0 w)) - 1‖
          ≤ ‖T.field.value (fast0 S0 w + μ • (w - fast0 S0 w))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ T.F.bound * (4 / 3) + 2 := by
            have hb' := T.field.bounded _ hm
            have e : T.field.bound = T.F.bound * (4 / 3) := rfl
            rw [norm_one]; linarith)
    1 (by rw [norm_one]; exact hR₁)
  rw [one_smul, add_sub_cancel, h1, norm_one, mul_one] at h
  calc ‖T.field.value w - 1‖ ≤ (T.F.bound * (4 / 3) + 2) / (T.rF / s) := h
    _ = (T.F.bound * (4 / 3) + 2) / T.rF * s := by field_simp

#print axioms schwarz_line
#print axioms field_fast_bound

end L3Setup

end Hilbert16.TerminalAnnuli
