import Hilbert16.MixedLayers.SmallActualDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma normalized_iteratedDeriv_mul {f g : ℂ → ℂ} {j : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv j (f * g) 0 / (j.factorial : ℂ) =
      ∑ i ∈ Finset.range (j + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) g 0 / ((j - i).factorial : ℂ)) := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose :
      (j.choose i : ℂ) * (i.factorial : ℂ) * ((j - i).factorial : ℂ) =
        (j.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have hcoef : (j.choose i : ℂ) / (j.factorial : ℂ) =
      1 / ((i.factorial : ℂ) * ((j - i).factorial : ℂ)) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne']
    exact hchoose
  calc
    (j.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0 *
        (j.factorial : ℂ)⁻¹ =
        ((j.choose i : ℂ) / (j.factorial : ℂ)) *
          (iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0) := by ring
    _ = (1 / ((i.factorial : ℂ) * ((j - i).factorial : ℂ))) *
          (iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0) := by rw [hcoef]
    _ = (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) g 0 / ((j - i).factorial : ℂ)) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne']

/-- Source: `08-mixed.tex:529–553,737–753`.

Use normalized Leibniz for h^p*f. At0 all derivatives of the monomial vanish except order p, whose normalized derivative is1. The binomial/factorial identity cancels the surviving factor; when q<p the entire finite sum is0.
Constants: analytic germ only; exact identity for all p,q including0. -/
theorem normalized_iteratedDeriv_mul_pow_zero (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (p q : ℕ) :
    iteratedDeriv q (fun h => h ^ p * f h) 0 / (q.factorial : ℂ) =
      if p ≤ q then iteratedDeriv (q - p) f 0 / ((q - p).factorial : ℂ) else 0 := by
  have hprod := normalized_iteratedDeriv_mul (f := fun h : ℂ => h ^ p) (g := f)
    (j := q) (analyticAt_id.pow p) hf
  have hpow (i : ℕ) : iteratedDeriv i (fun h : ℂ => h ^ p) 0 =
      if i = p then (p.factorial : ℂ) else 0 := by
    simpa using (iteratedDeriv_fun_pow_zero (n := i) (m := p))
  have hfun : (fun h : ℂ => h ^ p * f h) = (fun h : ℂ => h ^ p) * f := by
    funext h
    rfl
  have hprod' :
      iteratedDeriv q (fun h : ℂ => h ^ p * f h) 0 / (q.factorial : ℂ) =
        ∑ i ∈ Finset.range (q + 1),
          (iteratedDeriv i (fun h : ℂ => h ^ p) 0 / (i.factorial : ℂ)) *
            (iteratedDeriv (q - i) f 0 / ((q - i).factorial : ℂ)) := by
    rw [hfun]
    exact hprod
  by_cases hpq : p ≤ q
  · have hmem : p ∈ Finset.range (q + 1) := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hpq)
    have hsum :
        (∑ i ∈ Finset.range (q + 1),
          (iteratedDeriv i (fun h : ℂ => h ^ p) 0 / (i.factorial : ℂ)) *
            (iteratedDeriv (q - i) f 0 / ((q - i).factorial : ℂ))) =
          (iteratedDeriv p (fun h : ℂ => h ^ p) 0 / (p.factorial : ℂ)) *
            (iteratedDeriv (q - p) f 0 / ((q - p).factorial : ℂ)) := by
      apply Finset.sum_eq_single p
      · intro i hi hip
        simp [hpow, hip]
      · intro hnot
        exact (hnot hmem).elim
    rw [hprod', hsum]
    simp [hpow, hpq, Nat.cast_ne_zero.mpr (Nat.factorial_pos p).ne']
  · have hqp : q < p := Nat.lt_of_not_ge hpq
    have hsum :
        (∑ i ∈ Finset.range (q + 1),
          (iteratedDeriv i (fun h : ℂ => h ^ p) 0 / (i.factorial : ℂ)) *
            (iteratedDeriv (q - i) f 0 / ((q - i).factorial : ℂ))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hip : i ≠ p := by omega
      simp [hpow, hip]
    rw [hprod', hsum]
    simp [hpq]

end Hilbert16.MixedLayers
