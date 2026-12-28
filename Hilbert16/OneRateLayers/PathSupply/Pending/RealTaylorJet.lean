import Hilbert16.Blueprint.Controls
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem hasDerivAt_mul_local {f g : ℝ → ℂ} {x : ℝ}
    {f' g' : ℂ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y : ℝ => f y * g y) (f' * g x + f x * g') x := by
  have hmul :=
    ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  simpa [Function.comp_def, add_comm] using hmul.hasDerivAt

private theorem hasDerivAt_realPow_local (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ n)
      ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
  induction n with
  | zero =>
      simpa [pow_zero] using (hasFDerivAt_const (1 : ℂ) x).hasDerivAt
  | succ n ih =>
      have hreal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
        convert Complex.ofRealCLM.hasFDerivAt.hasDerivAt using 1
        · funext t
          exact Complex.ofRealCLM_apply t
        · rfl
      have hstep : HasDerivAt (fun t : ℝ => (t : ℂ) ^ n * (t : ℂ))
          ((n : ℂ) * (x : ℂ) ^ (n - 1) * (x : ℂ) + (x : ℂ) ^ n) x :=
        by simpa only [mul_one] using hasDerivAt_mul_local ih hreal
      have hcoef :
          (n : ℂ) * (x : ℂ) ^ (n - 1) * (x : ℂ) + (x : ℂ) ^ n =
            (n + 1 : ℂ) * (x : ℂ) ^ n := by
        cases n with
        | zero => simp
        | succ k =>
            simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ]
            ring
      rw [hcoef] at hstep
      simpa [pow_succ] using hstep

private theorem hasDerivAt_scaledPow_local (c : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => c * (t : ℂ) ^ n)
      (c * ((n : ℂ) * (x : ℂ) ^ (n - 1))) x := by
  have hconst : HasDerivAt (fun _ : ℝ => c) 0 x :=
    (hasFDerivAt_const c x).hasDerivAt
  simpa using hasDerivAt_mul_local hconst (hasDerivAt_realPow_local n x)

private theorem deriv_sum_local {ι : Type*} {s : Finset ι}
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    deriv (fun y : ℝ => ∑ i ∈ s, f i y) x = ∑ i ∈ s, f' i := by
  have hsum := HasFDerivAt.fun_sum (fun i hi => (hf i hi).hasFDerivAt)
  simpa using hsum.hasDerivAt.deriv

private theorem realJet_succ_local (k : ℕ) (f : ℝ → ℂ) :
    realJet (k + 1) f = deriv (realJet k f) := by
  simp only [realJet, Function.iterate_succ', Function.comp_apply]

/- Proof sketch. `realTaylor J ref u` is the polynomial `v ↦ ∑ h ∈ range (J + 1),
(I v)^h / h! * c_h` with constants `c_h := realJet h ref u`. Induction on `a` (generalizing nothing):
`a = 0` by reindexing (`Finset.sum_congr`, `pow_add`…); step: `realJet (a + 1) = deriv (realJet a)`;
differentiate the finite sum termwise (`deriv_sum`, `deriv_const_mul`, `HasDerivAt` of
`fun v : ℝ => (v : ℂ) ^ h`), the `h = 0` term vanishes and the rest reindexes
(`Finset.sum_range_succ'`), using `(h + 1)! = (h + 1) * h!`. -/
/-- Real jets of a real Taylor continuation. -/
theorem realJet_realTaylor (J : ℕ) (ref : ℝ → ℂ) (u : ℝ) (a : ℕ) (v : ℝ) :
    realJet a (realTaylor J ref u) v =
      ∑ h ∈ Finset.range (J + 1 - a), Complex.I ^ (h + a) * (v : ℂ) ^ h /
        (h.factorial : ℂ) * realJet (h + a) ref u := by
  induction a generalizing v with
  | zero =>
      change realTaylor J ref u v = _
      unfold realTaylor
      refine Finset.sum_congr rfl ?_
      intro h hh
      simp only [Nat.add_zero]
      rw [mul_pow]
  | succ a ih =>
      let c : ℕ → ℂ := fun h =>
        Complex.I ^ (h + a) / (h.factorial : ℂ) * realJet (h + a) ref u
      have hrepr : realJet a (realTaylor J ref u) =
          fun x : ℝ => ∑ h ∈ Finset.range (J + 1 - a), c h * (x : ℂ) ^ h := by
        funext x
        rw [ih x]
        refine Finset.sum_congr rfl ?_
        intro h hh
        dsimp [c]
        ring
      rw [realJet_succ_local, hrepr]
      by_cases ha : a ≤ J
      · let m := J - a
        have hlen : J + 1 - a = m + 1 := by
          dsimp [m]
          omega
        have hnext : J + 1 - (a + 1) = m := by
          dsimp [m]
          omega
        rw [hlen, hnext]
        rw [deriv_sum_local
          (fun h x => c h * (x : ℂ) ^ h)
          (fun h => c h * ((h : ℂ) * (v : ℂ) ^ (h - 1))) v
          (fun h hh => hasDerivAt_scaledPow_local (c h) h v)]
        rw [Finset.sum_range_succ' (fun h => c h * ((h : ℂ) * (v : ℂ) ^ (h - 1))) m]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl ?_
        intro h hh
        have hexp : (h + 1) + a = h + (a + 1) := by omega
        dsimp [c]
        rw [hexp, Nat.factorial_succ]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfact : (h.factorial : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_pos h).ne'
        field_simp
      · have hgt : J < a := Nat.lt_of_not_ge ha
        have hlen : J + 1 - a = 0 := by omega
        have hnext : J + 1 - (a + 1) = 0 := by omega
        rw [hlen, hnext]
        simp

end Hilbert16.OneRateLayers.PathSupply
