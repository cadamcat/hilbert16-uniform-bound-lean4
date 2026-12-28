import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Geometric moments for inverse-ratio coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Put lambda = -log(eta)/2 > 0 and r = exp(-lambda) < 1. The exponential
series bound x^q/q! <= exp x at x=lambda*(M+1) gives
(M+1)^q <= q! lambda^(-q) exp(lambda*(M+1)). After multiplication by eta^M the right side
is q! lambda^(-q) exp(lambda) r^M. Comparison with the geometric series proves summability
and the bound with K=max 1 (max lambda^(-1) (exp(lambda)/(1-r))).
Use nonnegativity to compare real tsums; no asymptotics or numerical approximations.
The proof should fit within 160 lines. -/
/-- Geometric charge weights give a factorial bound on every fixed moment.
Source: `08-mixed.tex:742–753`; the same estimate is used in `:1073–1137`. -/
theorem geometric_moment_factorial_bound (eta : ℝ) (heta : 0 < eta) (heta1 : eta < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ,
      Summable (fun M : ℕ => eta ^ M * (1 + (M : ℝ)) ^ q) ∧
        (∑' M : ℕ, eta ^ M * (1 + (M : ℝ)) ^ q) ≤ K ^ (q + 1) * (q.factorial : ℝ) := by
  let lam : ℝ := -Real.log eta / 2
  have hlam : 0 < lam := by
    dsimp [lam]
    have hlog : Real.log eta < 0 := Real.log_neg heta heta1
    linarith
  have hlog : Real.log eta = -2 * lam := by
    dsimp [lam]
    ring
  let r : ℝ := Real.exp (-lam)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact Real.exp_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hratio : eta * Real.exp lam = r := by
    dsimp [r]
    rw [← Real.exp_log heta, ← Real.exp_add]
    congr 1
    linarith
  have hexpM (M : ℕ) :
      Real.exp (lam * (1 + (M : ℝ))) = Real.exp lam * Real.exp lam ^ M := by
    have harg : lam * (1 + (M : ℝ)) = lam + (M : ℝ) * lam := by ring
    rw [harg, Real.exp_add, Real.exp_nat_mul]
  let B : ℝ := Real.exp lam * (1 - r)⁻¹
  let K : ℝ := max 1 (max lam⁻¹ B)
  have hKpos : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKlam : lam⁻¹ ≤ K := by
    dsimp [K]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hKB : B ≤ K := by
    dsimp [K]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hgeom : Summable (fun M : ℕ => r ^ M) :=
    summable_geometric_of_lt_one hr0 hr1
  refine ⟨K, hKpos, ?_⟩
  intro q
  let Cq : ℝ := (q.factorial : ℝ) * lam⁻¹ ^ q * Real.exp lam
  have hdom (M : ℕ) :
      eta ^ M * (1 + (M : ℝ)) ^ q ≤ Cq * r ^ M := by
    have hfact : 0 < (q.factorial : ℝ) := by positivity
    have hx : 0 ≤ lam * (1 + (M : ℝ)) := by positivity
    have hexp := Real.pow_div_factorial_le_exp (lam * (1 + (M : ℝ))) hx q
    have hscaled :
        (1 + (M : ℝ)) ^ q ≤
          (q.factorial : ℝ) * lam⁻¹ ^ q * Real.exp (lam * (1 + (M : ℝ))) := by
      have hmul : (lam * (1 + (M : ℝ))) ^ q ≤
          Real.exp (lam * (1 + (M : ℝ))) * (q.factorial : ℝ) :=
        (div_le_iff₀ hfact).mp hexp
      calc
        (1 + (M : ℝ)) ^ q =
            (lam * (1 + (M : ℝ))) ^ q * lam⁻¹ ^ q := by
              rw [mul_pow]
              calc
                (1 + (M : ℝ)) ^ q =
                    (1 + (M : ℝ)) ^ q * (lam ^ q * lam⁻¹ ^ q) := by
                      rw [← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, mul_one]
                _ = lam ^ q * (1 + (M : ℝ)) ^ q * lam⁻¹ ^ q := by ring
        _ ≤ (Real.exp (lam * (1 + (M : ℝ))) * (q.factorial : ℝ)) * lam⁻¹ ^ q :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg (inv_nonneg.mpr hlam.le) q)
        _ = (q.factorial : ℝ) * lam⁻¹ ^ q * Real.exp (lam * (1 + (M : ℝ))) := by ring
    calc
      eta ^ M * (1 + (M : ℝ)) ^ q ≤
          eta ^ M * ((q.factorial : ℝ) * lam⁻¹ ^ q *
            Real.exp (lam * (1 + (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left hscaled (pow_nonneg heta.le M)
      _ = Cq * r ^ M := by
        rw [hexpM M]
        dsimp [Cq]
        calc
          eta ^ M * ((q.factorial : ℝ) * lam⁻¹ ^ q *
              (Real.exp lam * Real.exp lam ^ M)) =
              (eta ^ M * Real.exp lam ^ M) *
                ((q.factorial : ℝ) * lam⁻¹ ^ q * Real.exp lam) := by ring
          _ = (eta * Real.exp lam) ^ M *
                ((q.factorial : ℝ) * lam⁻¹ ^ q * Real.exp lam) := by
            rw [← mul_pow]
          _ = ((q.factorial : ℝ) * lam⁻¹ ^ q * Real.exp lam) * r ^ M := by
            rw [hratio]
            ring
  have hmajor : Summable (fun M : ℕ => Cq * r ^ M) := hgeom.mul_left Cq
  have htarget0 (M : ℕ) : 0 ≤ eta ^ M * (1 + (M : ℝ)) ^ q := by
    positivity
  have hs : Summable (fun M : ℕ => eta ^ M * (1 + (M : ℝ)) ^ q) :=
    Summable.of_nonneg_of_le htarget0 hdom hmajor
  have hbase : lam⁻¹ ^ q * B ≤ K ^ (q + 1) := by
    calc
      lam⁻¹ ^ q * B ≤ K ^ q * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKlam q) (by positivity)
      _ ≤ K ^ q * K := mul_le_mul_of_nonneg_left hKB (by positivity)
      _ = K ^ (q + 1) := by rw [pow_succ]
  have htsum :
      (∑' M : ℕ, eta ^ M * (1 + (M : ℝ)) ^ q) ≤ Cq * (1 - r)⁻¹ := by
    calc
      (∑' M : ℕ, eta ^ M * (1 + (M : ℝ)) ^ q) ≤
          ∑' M : ℕ, Cq * r ^ M := hs.tsum_le_tsum hdom hmajor
      _ = Cq * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  refine ⟨hs, ?_⟩
  calc
    (∑' M : ℕ, eta ^ M * (1 + (M : ℝ)) ^ q) ≤ Cq * (1 - r)⁻¹ := htsum
    _ = (q.factorial : ℝ) * (lam⁻¹ ^ q * B) := by
      dsimp [Cq, B]
      ring
    _ ≤ (q.factorial : ℝ) * K ^ (q + 1) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = K ^ (q + 1) * (q.factorial : ℝ) := by ring

end Hilbert16.MixedLayers
