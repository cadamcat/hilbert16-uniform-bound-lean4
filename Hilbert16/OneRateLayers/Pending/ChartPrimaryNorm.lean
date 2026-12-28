import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Size of a primary combination on a band room
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Terms with `l < i` vanish (`hlow`). For `i ≤ l` (so `j ≤ l`): `‖scale l z‖ = Real.exp (logarithm l z).re` (`Complex.norm_exp`, `BandDetermination.scale`) `≤ Real.exp (T.path.referenceLog l z.re + error) ≤ Real.exp 1 * T.path.scale i z.re` by `T.geometry.angular_real sign j l z (hj.trans hil) hz`, `herr`, and `hgap` (for `l = i` equality of the logs). Then `norm_sum_le`, `norm_mul`, `Complex.norm_real`, `Finset.sum_mul`. -/
/-- On a band room up to the leading node, with small angular error and the later reference logarithms below the leading one, a primary combination is bounded by the sum of its coefficients times `e` times the leading reference scale. -/
theorem chart_primary_norm_le (c : Space m) (i : Fin m) (hlow : ∀ l, l < i → c l = 0)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hj : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re) :
    ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
  have hterm : ∀ l, ‖(c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      |c l| * Real.exp 1 * T.path.scale i z.re := by
    intro l
    by_cases hil : i ≤ l
    · have hreal := (abs_le.mp (T.geometry.angular_real sign j l z (hj.trans hil) hz)).2
      have hbound : ((T.geometry.determination sign j).logarithm l z).re ≤
          T.path.referenceLog l z.re + 1 := by linarith
      have hscale : Real.exp (T.path.referenceLog l z.re) ≤ T.path.scale i z.re := by
        rcases hil.eq_or_lt with h | h
        · subst h
          exact le_of_eq rfl
        · exact Real.exp_le_exp.mpr (hgap l h)
      have hexp : Real.exp ((T.geometry.determination sign j).logarithm l z).re ≤
          Real.exp 1 * T.path.scale i z.re := by
        calc Real.exp ((T.geometry.determination sign j).logarithm l z).re
            ≤ Real.exp (T.path.referenceLog l z.re + 1) := Real.exp_le_exp.mpr hbound
          _ = Real.exp 1 * Real.exp (T.path.referenceLog l z.re) := by
            rw [Real.exp_add]; ring
          _ ≤ Real.exp 1 * T.path.scale i z.re :=
            mul_le_mul_of_nonneg_left hscale (Real.exp_nonneg 1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, BandDetermination.scale,
        Complex.norm_exp]
      calc |c l| * Real.exp ((T.geometry.determination sign j).logarithm l z).re
          ≤ |c l| * (Real.exp 1 * T.path.scale i z.re) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
        _ = |c l| * Real.exp 1 * T.path.scale i z.re := by ring
    · have hc : c l = 0 := hlow l (not_le.mp hil)
      rw [hc]
      simp
  calc ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖
      ≤ ∑ l, ‖(c l : ℂ) * (T.geometry.determination sign j).scale l z‖ := norm_sum_le _ _
    _ ≤ ∑ l, |c l| * Real.exp 1 * T.path.scale i z.re := Finset.sum_le_sum fun l _ => hterm l
    _ = (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
      rw [Finset.sum_mul, Finset.sum_mul]

end Hilbert16.OneRateLayers
