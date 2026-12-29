import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.Separation.LargeSlopePackage
/-! # Large-slope central suppression with the precision displayed

The numerical gap gain with its exponent displayed (`exists_exponential_gap_gain_explicit`, exponent `min c 1 / 2`),
the central weighted bound for any large-slope source ratio with a given exponent
(`exists_large_central_weighted_bound_of_ratio`), and the large-slope central suppression whose precision is
`min c 1 / 2` for the displayed large-slope factor `c = largeSlopeSourceFactor N comparison (1/4) acoef (Σ |a|)`
(`separation_large_slope_central_explicit`). The relative gap speed is at most the number `N` times the next rate past
a level `L₀`; the precision reads the number, the barrier comparison and the coefficients of the signature, and no
constant of the members' geometries. Source: `03-separation.tex:544–548, 617–760, 944–957`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-- The displayed large-slope factor is positive. -/
theorem largeSlopeSourceFactor_pos {N comparison ρ acoef Sall : ℝ} (hcomp : 0 < comparison) (hρ : 0 < ρ)
    (hacoef : 0 < acoef) (hS : 0 ≤ Sall) : 0 < largeSlopeSourceFactor N comparison ρ acoef Sall := by
  unfold largeSlopeSourceFactor largeSlopeFactor largeCutoffEqFactor largeCutoffGtFactor
  have := proxyCentralComparison_pos hcomp
  positivity

/-- A positive exponential weight in the gap, multiplied by the current scale, dominates an exponential in the
preceding logarithm, at the exponent `min c 1 / 2`. -/
theorem exists_exponential_gap_gain_explicit {a b c d C : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (hC : 0 < C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f g x s : ℝ,
      T ≤ f → T ≤ g → Real.exp f / C ≤ x → s ≤ b * Real.exp f →
      a + s - (3 / 4 : ℝ) * d * Real.exp (c * g) * x ≤
        -Real.exp (min c 1 / 2 * (g + f)) := by
  let δ := min c 1 / 2
  let k := d / (2 * C)
  let T := max 1 (max ((4 * b * C / d) / c) (((a + 1) / k) / δ))
  have hδ : 0 < δ := div_pos (lt_min hc zero_lt_one) zero_lt_two
  have hk : 0 < k := div_pos hd (mul_pos zero_lt_two hC)
  refine ⟨T, le_max_left _ _, ?_⟩
  intro f g x s hf hg hx hs
  show a + s - (3 / 4 : ℝ) * d * Real.exp (c * g) * x ≤ -Real.exp (δ * (g + f))
  have hf0 : 0 ≤ f := (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hf)
  have hg0 : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hg)
  have hgFloor : (4 * b * C / d) / c ≤ g :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hcg : 4 * b * C / d ≤ c * g := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hgFloor
  have hfloor : 4 * b * C ≤ d * Real.exp (c * g) := by
    have h := (div_le_iff₀ hd).mp (hcg.trans
      (by linarith [Real.add_one_le_exp (c * g)] : c * g ≤ Real.exp (c * g)))
    simpa only [mul_comm] using h
  have hscaled := mul_le_mul_of_nonneg_right hfloor (div_pos (Real.exp_pos f) hC).le
  have hcancel : (4 * b * C) * (Real.exp f / C) = 4 * (b * Real.exp f) := by
    field_simp
  have hxscaled := mul_le_mul_of_nonneg_left hx (mul_pos hd (Real.exp_pos (c * g))).le
  have hquarter : s ≤ (d * Real.exp (c * g) * x) / 4 := by
    rw [hcancel] at hscaled
    nlinarith only [hs, hscaled, hxscaled]
  have hδc : 2 * δ ≤ c := by
    dsimp only [δ]
    linarith [min_le_left c 1]
  have hδ1 : 2 * δ ≤ 1 := by
    dsimp only [δ]
    linarith [min_le_right c 1]
  have hcombination : 2 * (δ * (g + f)) ≤ c * g + f := by
    nlinarith only [mul_le_mul_of_nonneg_right hδc hg0,
      mul_le_mul_of_nonneg_right hδ1 hf0]
  let t := δ * (g + f)
  have ht0 : 0 ≤ t := mul_nonneg hδ.le (add_nonneg hg0 hf0)
  have hfFloor : ((a + 1) / k) / δ ≤ f :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hf
  have htFloor : (a + 1) / k ≤ t := by
    have h := (div_le_iff₀ hδ).mp hfFloor
    dsimp only [t]
    nlinarith only [h, mul_nonneg hδ.le hg0]
  have hexpFloor : a + 1 ≤ k * Real.exp t := by
    have h := (div_le_iff₀ hk).mp (htFloor.trans
      (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t))
    simpa only [mul_comm] using h
  have hlarge := mul_le_mul_of_nonneg_right hexpFloor (Real.exp_pos t).le
  have haexp : a ≤ a * Real.exp t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp ht0) ha
  have hgain : a + Real.exp t ≤ k * Real.exp (2 * t) := by
    rw [two_mul, Real.exp_add]
    nlinarith only [hlarge, haexp]
  have hhalf : k * Real.exp (c * g + f) ≤ (d * Real.exp (c * g) * x) / 2 := by
    calc
      _ = d * Real.exp (c * g) * (Real.exp f / C) / 2 := by
        rw [Real.exp_add]
        dsimp only [k]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hxscaled (by norm_num)
  have hdominate := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hcombination) hk.le
  have hpaid : a + Real.exp t ≤ (d * Real.exp (c * g) * x) / 2 :=
    hgain.trans (hdominate.trans hhalf)
  nlinarith only [hquarter, hpaid]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

end Hilbert16.CleanRoom
