import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Finite triangular background bounds

Source: 02-flags.tex:735–764; 03-separation.tex:132–147,556–574.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- The exponential is Lipschitz with constant exp R on the left half-plane
Re z ≤ R. Endpoint real-part bounds therefore suffice. -/
theorem norm_exp_sub_exp_le_of_re_le {x y : ℂ} {R : ℝ}
    (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | z.re ≤ R})
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by simpa only [Complex.norm_exp] using Real.exp_le_exp.mpr hz)
    (convex_halfSpace_re_le R) hy hx

theorem triangular_recurrence_bound {m : ℕ} (a : Fin m → Fin m → ℝ)
    (d b : Fin m → ℝ) (base : Fin m) {K B : ℝ}
    (ha : ∀ i l, 0 ≤ a i l) (htri : ∀ i l, l ≤ i → a i l = 0)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hrow : ∀ i, base ≤ i → (∑ l, a i l) ≤ K)
    (hbackground : ∀ i, base ≤ i → b i ≤ B)
    (hrec : ∀ i, base ≤ i → d i ≤ (∑ l, a i l * d l) + b i) :
    ∀ i, base ≤ i → d i ≤ B * (1 + K) ^ (m - i.val) := by
  have hR : 1 ≤ 1 + K := by linarith
  have h : ∀ t : ℕ, ∀ i : Fin m, m - i.val = t → base ≤ i →
      d i ≤ B * (1 + K) ^ (m - i.val) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i hit hbase
      have hsum : (∑ l, a i l * d l) ≤
          (∑ l, a i l) * (B * (1 + K) ^ (m - i.val - 1)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro l _
        by_cases hil : i < l
        · have hlt : m - l.val < t := by have := l.isLt; change i.val < l.val at hil; omega
          have hb := ih _ hlt l rfl (hbase.trans hil.le)
          have hpow : (1 + K) ^ (m - l.val) ≤ (1 + K) ^ (m - i.val - 1) :=
            pow_le_pow_right₀ hR (by change i.val < l.val at hil; omega)
          exact mul_le_mul_of_nonneg_left
            (hb.trans (mul_le_mul_of_nonneg_left hpow hB)) (ha i l)
        · simp only [htri i l (le_of_not_gt hil), zero_mul, le_refl]
      have hpower : 0 ≤ B * (1 + K) ^ (m - i.val - 1) :=
        mul_nonneg hB (pow_nonneg (by linarith) _)
      have hBpower : B ≤ B * (1 + K) ^ (m - i.val - 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hB
      calc
        d i ≤ (∑ l, a i l * d l) + b i := hrec i hbase
        _ ≤ (∑ l, a i l) * (B * (1 + K) ^ (m - i.val - 1)) + B :=
          add_le_add hsum (hbackground i hbase)
        _ ≤ K * (B * (1 + K) ^ (m - i.val - 1)) + B * (1 + K) ^ (m - i.val - 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (hrow i hbase) hpower) hBpower
        _ = B * (1 + K) ^ (m - i.val) := by
          have hdepth : m - i.val = (m - i.val - 1) + 1 := by have := i.isLt; omega
          conv_rhs => rw [hdepth, pow_succ]
          ring
  exact fun i hi => h _ i rfl hi

noncomputable def flagCoefficientNormSum {m k : ℕ} (F : FlagSignature m k) : ℝ :=
  ∑ r, ∑ l, |F.coefficient r l|

theorem triangular_multiplier_le_exp {S f : ℝ} (q : ℕ) (hS : 0 ≤ S) (hf : 1 ≤ f) :
    Real.exp (f + 1) * (1 + S * Real.exp (f + 1)) ^ q ≤
      Real.exp (((q + 1 : ℕ) : ℝ) * (Real.log (1 + S) + 2) * f) := by
  let Z := Real.exp (f + 1)
  let X := (1 + S) * Z
  have hZ : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hZX : Z ≤ X := by dsimp only [X]; nlinarith
  have hRX : 1 + S * Z ≤ X := by dsimp only [X]; nlinarith
  have hX : X = Real.exp (Real.log (1 + S) + (f + 1)) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have hlog := Real.log_nonneg (show 1 ≤ 1 + S by linarith)
  calc
    _ ≤ X * X ^ q := mul_le_mul hZX
      (pow_le_pow_left₀ (by positivity) hRX q) (pow_nonneg (by positivity) _) (by positivity)
    _ = X ^ (q + 1) := by rw [pow_succ]; ring
    _ = Real.exp (((q + 1 : ℕ) : ℝ) * (Real.log (1 + S) + (f + 1))) := by
      rw [hX, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr
      (by have hinner : Real.log (1 + S) + (f + 1) ≤ (Real.log (1 + S) + 2) * f := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (q + 1))])

end Hilbert16.PackageProofs.SourceRatios
