import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
/-!
# Closure of polylogarithmic jet bounds

Pointwise closure of `JetsAt` under sums, products and exponentials.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

variable {S : ℕ} {u : ℝ}

theorem JetsAt.nonneg_const {C : ℝ} {P : ℕ} {g : ℝ → ℝ} (h : JetsAt S C P g u) (hS : 1 ≤ S)
    (hg : 1 ≤ g u) : 0 ≤ C := by
  by_contra hneg
  push Not at hneg
  have hg0 : 0 < g u := by linarith
  have h1 := one_le_plog hg P
  have : C * g u * plog P (g u) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hg0) (by linarith)
  linarith [abs_nonneg (iteratedDeriv 1 g u), h 1 le_rfl hS]

/-- A bound for all orders `0..S`, including the value itself. -/
theorem JetsAt.abs_le_all {C : ℝ} {P : ℕ} {g : ℝ → ℝ} (h : JetsAt S C P g u) (hC : 0 ≤ C)
    (hg : 1 ≤ g u) (r : ℕ) (hr : r ≤ S) :
    |iteratedDeriv r g u| ≤ (C + 1) * g u * plog P (g u) := by
  have h1 := one_le_plog hg P
  have hg0 : 0 < g u := by linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [iteratedDeriv_zero, abs_of_pos hg0]
    have h2 : g u * 1 ≤ g u * ((C + 1) * plog P (g u)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hg0.le
    linarith [show (C + 1) * g u * plog P (g u) = g u * ((C + 1) * plog P (g u)) by ring]
  · refine (h r hr0 hr).trans ?_
    nlinarith

theorem JetsAt.add {C C' : ℝ} {P P' : ℕ} {f g : ℝ → ℝ} (hf : JetsAt S C P f u)
    (hg : JetsAt S C' P' g u) (hf1 : 1 ≤ f u) (hg1 : 1 ≤ g u) (hfs : Smooth f) (hgs : Smooth g) :
    JetsAt S (C + C') (max P P') (fun t => f t + g t) u := by
  intro r hr hrS
  have hC := hf.nonneg_const (le_trans hr hrS) hf1
  have hC' := hg.nonneg_const (le_trans hr hrS) hg1
  have hsum : 1 ≤ f u + g u := by linarith
  rw [show (fun t => f t + g t) = f + g from rfl,
    iteratedDeriv_add (hfs.contDiffAt r u) (hgs.contDiffAt r u)]
  have e1 : plog P (f u) ≤ plog (max P P') (f u + g u) :=
    (plog_mono_pow hf1 (le_max_left P P')).trans (plog_mono hf1 (by linarith) _)
  have e2 : plog P' (g u) ≤ plog (max P P') (f u + g u) :=
    (plog_mono_pow hg1 (le_max_right P P')).trans (plog_mono hg1 (by linarith) _)
  have hpl := plog_nonneg hsum (max P P')
  calc |iteratedDeriv r f u + iteratedDeriv r g u|
      ≤ |iteratedDeriv r f u| + |iteratedDeriv r g u| := abs_add_le _ _
    _ ≤ C * f u * plog P (f u) + C' * g u * plog P' (g u) :=
        add_le_add (hf r hr hrS) (hg r hr hrS)
    _ ≤ C * (f u + g u) * plog (max P P') (f u + g u) +
          C' * (f u + g u) * plog (max P P') (f u + g u) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC) e1
            (plog_nonneg hf1 _) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC') e2
            (plog_nonneg hg1 _) (by positivity)
    _ = (C + C') * (f u + g u) * plog (max P P') (f u + g u) := by ring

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

theorem JetsAt.mul {C C' : ℝ} {P P' : ℕ} {f g : ℝ → ℝ} (hf : JetsAt S C P f u)
    (hg : JetsAt S C' P' g u) (hf1 : 1 ≤ f u) (hg1 : 1 ≤ g u) (hfs : Smooth f) (hgs : Smooth g)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    JetsAt S (2 ^ S * ((C + 1) * (C' + 1))) (P + P') (fun t => f t * g t) u := by
  intro r hr hrS
  have hfg : 1 ≤ f u * g u := by nlinarith
  have e1 : plog P (f u) ≤ plog P (f u * g u) := plog_mono hf1 (by nlinarith) P
  have e2 : plog P' (g u) ≤ plog P' (f u * g u) := plog_mono hg1 (by nlinarith) P'
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * |iteratedDeriv i f u| * |iteratedDeriv (r - i) g u| ≤
        (r.choose i : ℝ) * ((C + 1) * (C' + 1) * (f u * g u) * plog (P + P') (f u * g u)) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have b1 := hf.abs_le_all hC hf1 i (hi'.trans hrS)
    have b2 := hg.abs_le_all hC' hg1 (r - i) ((Nat.sub_le r i).trans hrS)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |iteratedDeriv i f u| * |iteratedDeriv (r - i) g u|
        ≤ ((C + 1) * f u * plog P (f u)) * ((C' + 1) * g u * plog P' (g u)) :=
          mul_le_mul b1 b2 (abs_nonneg _) (by have := plog_nonneg hf1 P; positivity)
      _ ≤ ((C + 1) * f u * plog P (f u * g u)) * ((C' + 1) * g u * plog P' (f u * g u)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left e1 (by positivity)
          · exact mul_le_mul_of_nonneg_left e2 (by positivity)
          · have := plog_nonneg hg1 P'; positivity
          · have := plog_nonneg hfg P; positivity
      _ = (C + 1) * (C' + 1) * (f u * g u) * plog (P + P') (f u * g u) := by
          rw [plog_add]; ring
  refine (abs_iteratedDeriv_mul_le hfs hgs r u).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hchoose : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = 2 ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hchoose]
  have h2 : (2 : ℝ) ^ r ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) hrS
  have hnn : 0 ≤ (C + 1) * (C' + 1) * (f u * g u) * plog (P + P') (f u * g u) := by
    have := plog_nonneg hfg (P + P'); positivity
  calc (2 : ℝ) ^ r * ((C + 1) * (C' + 1) * (f u * g u) * plog (P + P') (f u * g u))
      ≤ 2 ^ S * ((C + 1) * (C' + 1) * (f u * g u) * plog (P + P') (f u * g u)) :=
        mul_le_mul_of_nonneg_right h2 hnn
    _ = _ := by ring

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

theorem iteratedDeriv_expGap (x₀ a : ℝ) (r : ℕ) : iteratedDeriv r (expGap x₀ a) = expGap x₀ a := by
  induction r with
  | zero => exact iteratedDeriv_zero
  | succ r ih => rw [iteratedDeriv_succ, ih, deriv_expGap]

theorem expGap_pos {x₀ : ℝ} (hx : 0 < x₀) (a t : ℝ) : 0 < expGap x₀ a t :=
  mul_pos hx (Real.exp_pos _)

theorem JetsAt.of_expGap {x₀ a : ℝ} (hx : 0 < x₀) : JetsAt S 1 0 (expGap x₀ a) u := by
  intro r _ _
  rw [iteratedDeriv_expGap, abs_of_pos (expGap_pos hx a u)]
  simp [plog]

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
