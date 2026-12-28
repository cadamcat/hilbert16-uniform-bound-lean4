import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogDefectWeights
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-!
# Growth of the triangular logarithm defect weights

A depth induction bounds the exact recursive weights using the same later
scales and the fixed coefficients of the flag.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem logDefectWeight_logBound {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j r l : Fin m)
    {z : ℂ} (hjr : j ≤ r) {L C₀ : ℝ} (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀)
    (hcoeff : ∀ a b : Fin m, logPlusNorm ((F.coefficient a b : ℝ) : ℂ) ≤ C₀)
    (hscale : ∀ a : Fin m, j ≤ a →
      logPlusNorm ((geometry.determination sign j).scale a z) ≤ L) :
    logPlusNorm (logDefectWeight geometry sign j r l z) ≤
      (m + 1 : ℝ) ^ (m - r.val + 6) * (L + C₀ + 1) := by
  classical
  let q : ℝ := (m + 1 : ℕ)
  let M : ℝ := L + C₀ + 1
  have hq1 : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [hL, hC₀]
  have hlog2 : Real.log 2 ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) he
      _ = 1 := Real.log_exp _
  have hmpos : 1 ≤ (m : ℝ) := by
    have hm : 0 < m := by omega
    exact_mod_cast (Nat.succ_le_iff.mpr hm)
  have haux : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d → ∀ l : Fin m,
      j ≤ r → logPlusNorm (logDefectWeight geometry sign j r l z) ≤
        q ^ (d + 6) * M := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hmeasure l hstart
      by_cases hfree : r ∈ Set.range F.freeNode
      · rw [logDefectWeight]
        simp [hfree, logPlusNorm]
        positivity
      · have hdpos : 1 ≤ d := by have := r.isLt; omega
        let Q : ℝ := q ^ (d + 5)
        have hQlarge : (3 * (m : ℝ) + 1) ≤ Q := by
          have hpow : q ^ 2 ≤ q ^ (d + 5) :=
            pow_le_pow_right₀ hq1 (by omega)
          have hq2 : (3 * (m : ℝ) + 1) ≤ q ^ 2 := by
            dsimp [q]
            push_cast
            have hm0 : 0 ≤ (m : ℝ) := by positivity
            have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
            nlinarith [mul_nonneg hm0 hm1]
          dsimp [Q]
          exact hq2.trans hpow
        have hQgap : (2 * (m : ℝ) + 1) ≤ Q - m := by linarith [hQlarge]
        have hQM : (2 * (m : ℝ) + 1) ≤ (Q - m) * M := by
          calc
            _ ≤ Q - m := hQgap
            _ = (Q - m) * 1 := by ring
            _ ≤ (Q - m) * M :=
              mul_le_mul_of_nonneg_left hM1 (by linarith [hQgap])
        have hdelta : logPlusNorm (if r = l then (1 : ℂ) else 0) = 0 := by
          by_cases hrl : r = l <;> simp [hrl, logPlusNorm]
        have hterm (a : Fin m) :
            logPlusNorm (if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                logDefectWeight geometry sign j a l z else 0) ≤
              (1 + Q) * M := by
          by_cases hlt : r.val < a.val
          · have hja : j ≤ a := by
              apply Fin.le_iff_val_le_val.mpr
              have hjrval := Fin.le_iff_val_le_val.mp hstart
              omega
            have hchild : logPlusNorm (logDefectWeight geometry sign j a l z) ≤
                q ^ (m - a.val + 6) * M :=
              ih (m - a.val) (by omega) a rfl l hja
            have hchildPow : q ^ (m - a.val + 6) ≤ Q := by
              dsimp [Q]
              apply pow_le_pow_right₀ hq1
              omega
            have hM0 : 0 ≤ M := le_trans (by norm_num) hM1
            have hscale' := hscale a hja
            have hcoeff' := hcoeff r a
            have hproduct : logPlusNorm ((F.coefficient r a : ℂ) *
                (geometry.determination sign j).scale a z *
                  logDefectWeight geometry sign j a l z) ≤
                C₀ + L + Q * M := by
              have hm1 := logPlusNorm_mul_le
                ((F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z)
                (logDefectWeight geometry sign j a l z)
              have hm2 := logPlusNorm_mul_le (F.coefficient r a : ℂ)
                ((geometry.determination sign j).scale a z)
              have hchild' := hchild.trans
                (mul_le_mul_of_nonneg_right hchildPow hM0)
              nlinarith [hm1, hm2, hcoeff', hscale', hchild']
            have hbranch : logPlusNorm (if h : r.val < a.val then
                (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                  logDefectWeight geometry sign j a l z else 0) ≤ (1 + Q) * M := by
              have hMbound : C₀ + L + Q * M ≤ (1 + Q) * M := by
                dsimp [M]
                nlinarith [hL, hC₀]
              simpa [hlt] using hproduct.trans hMbound
            exact hbranch
          · have hQ0 : 0 ≤ Q := by positivity
            have hM0 : 0 ≤ M := le_trans (by norm_num) hM1
            have hright : 0 ≤ (1 + Q) * M :=
              mul_nonneg (add_nonneg (by norm_num) hQ0) hM0
            simpa [hlt, logPlusNorm] using hright
        have htermSum :
            (∑ a : Fin m, logPlusNorm (if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                logDefectWeight geometry sign j a l z else 0)) ≤
              (m : ℝ) * (1 + Q) * M := by
          calc
            _ ≤ ∑ a : Fin m, (1 + Q) * M :=
              Finset.sum_le_sum fun a _ => hterm a
            _ = (m : ℝ) * (1 + Q) * M := by simp [mul_assoc]
        have hsum : logPlusNorm (∑ a : Fin m,
            (if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                logDefectWeight geometry sign j a l z else 0)) ≤
              (m : ℝ) * (1 + Q) * M + (m : ℝ) * Real.log 2 := by
          have hsum0 := logPlusNorm_sum_finset_le (Finset.univ : Finset (Fin m))
            (fun a => if h : r.val < a.val then
              (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                logDefectWeight geometry sign j a l z else 0)
          have hsum0' : logPlusNorm (∑ a : Fin m,
              (if h : r.val < a.val then
                (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                  logDefectWeight geometry sign j a l z else 0)) ≤
              (∑ a : Fin m, logPlusNorm (if h : r.val < a.val then
                (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                  logDefectWeight geometry sign j a l z else 0)) +
                (m : ℝ) * Real.log 2 := by simpa using hsum0
          nlinarith [hsum0', htermSum]
        rw [logDefectWeight]
        simp [hfree]
        have hQeq : q ^ (d + 6) = q * Q := by
          dsimp [Q]
          rw [show d + 6 = (d + 5) + 1 by omega, pow_succ]
          ring
        have htarget :
            1 + (m : ℝ) * (1 + Q) * M + m ≤ q ^ (d + 6) * M := by
          rw [hQeq]
          dsimp [q]
          push_cast
          nlinarith [hQM]
        have hdelta0 : logPlusNorm (if r = l then (1 : ℂ) else 0) = 0 := hdelta
        calc
          logPlusNorm ((if r = l then (1 : ℂ) else 0) +
              ∑ a : Fin m, (if h : r.val < a.val then
                (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                  logDefectWeight geometry sign j a l z else 0)) ≤
              Real.log 2 + logPlusNorm (if r = l then (1 : ℂ) else 0) +
                logPlusNorm (∑ a : Fin m, if h : r.val < a.val then
                  (F.coefficient r a : ℂ) * (geometry.determination sign j).scale a z *
                    logDefectWeight geometry sign j a l z else 0) :=
            logPlusNorm_add_le _ _
          _ ≤ q ^ (d + 6) * M := by
            rw [hdelta0]
            nlinarith [hsum, hlog2, htarget]
  simpa [q, M] using haux (m - r.val) r rfl l hjr

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
