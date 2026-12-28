import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# A small shift off the lattice `ℤ / q`, with a uniform distance
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- A real `x` that is not of the form `z / q` with `z : ℤ` has a uniform positive distance `μ`
from the lattice `ℤ / q`. -/
private theorem dist_pos_of_off_lattice (q : ℕ) (hq : 0 < q) (x : ℝ)
    (hx : ∀ z : ℤ, (z : ℝ) / q ≠ x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z : ℤ, μ ≤ |(z : ℝ) / q - x| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, (n : ℝ) < (q : ℝ) * x ∧ (q : ℝ) * x < (n : ℝ) + 1 := by
    refine ⟨⌊(q : ℝ) * x⌋, lt_of_le_of_ne (Int.floor_le _) ?_, Int.lt_floor_add_one _⟩
    intro h
    refine hx ⌊(q : ℝ) * x⌋ ?_
    rw [div_eq_iff hq0]
    linear_combination h
  refine ⟨min ((q : ℝ) * x - n) ((n : ℝ) + 1 - (q : ℝ) * x) / q,
    div_pos (lt_min (by linarith) (by linarith)) hqR, fun z => ?_⟩
  have hz : (z : ℝ) / q - x = ((z : ℝ) - (q : ℝ) * x) / q := by
    field_simp
  rw [hz, abs_div, abs_of_pos hqR]
  gcongr
  rcases le_or_gt z n with h | h
  · have hzR : (z : ℝ) ≤ n := by exact_mod_cast h
    calc min ((q : ℝ) * x - n) ((n : ℝ) + 1 - (q : ℝ) * x)
        ≤ (q : ℝ) * x - n := min_le_left _ _
      _ ≤ -((z : ℝ) - (q : ℝ) * x) := by linarith
      _ ≤ |(z : ℝ) - (q : ℝ) * x| := neg_le_abs _
  · have h' : n + 1 ≤ z := by omega
    have hzR : (n : ℝ) + 1 ≤ z := by exact_mod_cast h'
    calc min ((q : ℝ) * x - n) ((n : ℝ) + 1 - (q : ℝ) * x)
        ≤ (n : ℝ) + 1 - (q : ℝ) * x := min_le_right _ _
      _ ≤ (z : ℝ) - (q : ℝ) * x := by linarith
      _ ≤ |(z : ℝ) - (q : ℝ) * x| := le_abs_self _

/- Proof sketch. Put `x θ := c + θ`. If `x θ₀` is not of the form `z / q` take `θ := θ₀`; otherwise `x θ₀ = z₀ / q` and
take `θ := θ₀ / 2`: then `x (θ₀/2) = z₀/q - θ₀/2` lies strictly between `(z₀ - 1)/q` and `z₀/q` (`0 < θ₀/2 < 1/q`), so it
is not a lattice point. For a non-lattice `x` put `u := Int.fract (q x)` (`0 < u < 1`, `Int.fract_pos` /
`Int.fract_lt_one`, `u ≠ 0` since `q x ∉ ℤ`) and `μ := min u (1 - u) / q > 0`; for `z : ℤ`,
`|z/q - x| = |z - q x| / q` and `|z - q x| = |(z - ⌊q x⌋) - u| ≥ min u (1 - u)` (the integer `z - ⌊q x⌋` is `≤ 0` or
`≥ 1`). -/
/-- For `0 < θ₀ < 1/q` some `θ ∈ [θ₀/2, θ₀]` puts `c + θ` at a positive distance `μ` from the lattice `ℤ / q`. -/
theorem exists_shift_off_lattice (q : ℕ) (hq : 0 < q) (c θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθq : θ₀ < 1 / (q : ℝ)) :
    ∃ θ μ : ℝ, θ₀ / 2 ≤ θ ∧ θ ≤ θ₀ ∧ 0 < μ ∧ ∀ z : ℤ, μ ≤ |(z : ℝ) / q - (c + θ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hA : ∀ z : ℤ, (z : ℝ) / q ≠ c + θ₀
  · obtain ⟨μ, hμ, hμz⟩ := dist_pos_of_off_lattice q hq (c + θ₀) hA
    exact ⟨θ₀, μ, by linarith, le_refl _, hμ, hμz⟩
  · by_cases hB : ∀ z : ℤ, (z : ℝ) / q ≠ c + θ₀ / 2
    · obtain ⟨μ, hμ, hμz⟩ := dist_pos_of_off_lattice q hq (c + θ₀ / 2) hB
      exact ⟨θ₀ / 2, μ, le_refl _, by linarith, hμ, hμz⟩
    · exfalso
      simp only [ne_eq, not_forall, not_not] at hA hB
      obtain ⟨z₀, hz₀⟩ := hA
      obtain ⟨z₁, hz₁⟩ := hB
      have e0 : (z₀ : ℝ) = (c + θ₀) * q := (div_eq_iff hqR.ne').mp hz₀
      have e1 : (z₁ : ℝ) = (c + θ₀ / 2) * q := (div_eq_iff hqR.ne').mp hz₁
      have hk : ((z₀ - z₁ : ℤ) : ℝ) = θ₀ * q / 2 := by
        push_cast
        linear_combination e0 - e1
      have hθq' : θ₀ * q < 1 := by
        have := mul_lt_mul_of_pos_right hθq hqR
        rwa [one_div, inv_mul_cancel₀ hqR.ne'] at this
      have hpos : (0 : ℝ) < ((z₀ - z₁ : ℤ) : ℝ) := by
        rw [hk]
        exact div_pos (mul_pos hθ₀ hqR) two_pos
      have hlt : ((z₀ - z₁ : ℤ) : ℝ) < 1 := by
        rw [hk]
        linarith
      have hpos' : 0 < z₀ - z₁ := by exact_mod_cast hpos
      have hlt' : z₀ - z₁ < 1 := by exact_mod_cast hlt
      omega

end Hilbert16.MixedLayers
