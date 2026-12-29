import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
/-!
# Closure of polylogarithmic jet bounds

Pointwise closure of `JetsAt` under sums, products and exponentials.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Set Filter
open scoped Topology

variable {S : ℕ} {u : ℝ}

theorem JetsAt.exp {C : ℝ} {P : ℕ} {h : ℝ → ℝ} (hh : JetsAt S C P h u) (h1 : 1 ≤ h u)
    (hs : Smooth h) (hC : 0 ≤ C) :
    JetsAt S ((S.factorial : ℝ) * 4 ^ S * (1 + C) ^ S) (S * (P + 1))
      (fun t => Real.exp (h t)) u := by
  intro r hr hrS
  set M := C * h u * plog P (h u) with hM_def
  have hpl := one_le_plog h1 P
  have hM0 : 0 ≤ M := by positivity
  have hb := abs_iteratedDeriv_exp_le hs r u hM0 (fun t ht1 htr => hh t ht1 (htr.trans hrS))
  have hhp : 1 ≤ h u * plog P (h u) := by nlinarith
  have h1M : 1 + M ≤ (1 + C) * (1 + h u) ^ (P + 1) := by
    have := mul_plog_le h1 P
    have : M ≤ C * (1 + h u) ^ (P + 1) := by
      rw [hM_def, mul_assoc]; exact mul_le_mul_of_nonneg_left this hC
    nlinarith
  have hbase : 1 ≤ (1 + C) * (1 + h u) ^ (P + 1) := by
    have : 1 ≤ (1 + h u) ^ (P + 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hpow : (1 + M) ^ r ≤ ((1 + C) * (1 + h u) ^ (P + 1)) ^ S :=
    (pow_le_pow_left₀ (by linarith) h1M r).trans (pow_le_pow_right₀ hbase hrS)
  have hfact : (r.factorial : ℝ) * 4 ^ r ≤ (S.factorial : ℝ) * 4 ^ S := by
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hrS
    · exact pow_le_pow_right₀ (by norm_num) hrS
    · positivity
    · positivity
  refine hb.trans ?_
  have he := Real.exp_pos (h u)
  show _ ≤ (S.factorial : ℝ) * 4 ^ S * (1 + C) ^ S * Real.exp (h u) *
    plog (S * (P + 1)) (Real.exp (h u))
  rw [plog_exp]
  have hsplit : ((1 + C) * (1 + h u) ^ (P + 1)) ^ S = (1 + C) ^ S * (1 + h u) ^ (S * (P + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm (P + 1) S]
  calc Real.exp (h u) * ((r.factorial : ℝ) * 4 ^ r * (1 + M) ^ r)
      ≤ Real.exp (h u) * ((S.factorial : ℝ) * 4 ^ S * ((1 + C) * (1 + h u) ^ (P + 1)) ^ S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfact hpow (by positivity) (by positivity)) he.le
    _ = _ := by rw [hsplit]; ring

/-- The exponential gap `x₀ e^(t - a)`. -/
def expGap (x₀ a : ℝ) (t : ℝ) : ℝ := x₀ * Real.exp (t - a)

theorem expGap_smooth (x₀ a : ℝ) : Smooth (expGap x₀ a) :=
  fun _ => contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))

theorem deriv_expGap (x₀ a : ℝ) : deriv (expGap x₀ a) = expGap x₀ a := by
  funext t
  unfold expGap
  have : HasDerivAt (fun t => x₀ * Real.exp (t - a)) (x₀ * Real.exp (t - a)) t := by
    have h1 : HasDerivAt (fun t : ℝ => t - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa using (h1.exp).const_mul x₀
  exact this.deriv

theorem expGap_pos {x₀ : ℝ} (hx : 0 < x₀) (a t : ℝ) : 0 < expGap x₀ a t :=
  mul_pos hx (Real.exp_pos _)

end Hilbert16.PackageProofs.PathEstimates
