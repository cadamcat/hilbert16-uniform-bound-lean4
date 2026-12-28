import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.GapDynamics
/-!
Persistence of large gaps on short backward windows. From
`g' ≤ C g (1 + log g)^P`, the quantity `(1 + log g)^{1-N}` (for `N ≥ 2`,
`N ≥ P`) changes at most at rate `(N-1) C`, so a gap that is very large at a
target stays above any fixed level throughout a short backward window.
Source: §3, lines 574–616, 640–712.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- On an interval where the gap is at least one, `1/(1 + log g)^{N-1}` grows
backward at most at rate `(N-1) C`. -/
theorem inv_log_gap_pow_le (geometry : AngularGeometry P) {i l : Fin m} (hil : i < l)
    (N : ℕ) (hN : geometry.polylogPower ≤ N) (hN1 : 1 ≤ N)
    {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hg1 : ∀ v ∈ Icc s u, 1 ≤ P.referenceLog i v - P.referenceLog l v) :
    1 / (1 + Real.log (P.referenceLog i s - P.referenceLog l s)) ^ (N - 1) ≤
      1 / (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ (N - 1) +
        (N - 1 : ℝ) * geometry.constant * (u - s) := by
  have hC := geometry.constant_positive
  set g := fun v => P.referenceLog i v - P.referenceLog l v with hg
  have hgpos (v : ℝ) (hv : v ∈ Icc s u) : 0 < g v := by linarith [hg1 v hv]
  have hL1 (v : ℝ) (hv : v ∈ Icc s u) : 1 ≤ 1 + Real.log (g v) := by
    linarith [Real.log_nonneg (hg1 v hv)]
  have hderiv (v : ℝ) (hv : v ∈ Icc s u) :
      HasDerivAt (fun w => ((1 + Real.log (g w)) ^ (N - 1))⁻¹ + (N - 1 : ℝ) * geometry.constant * w)
        (-(((N - 1 : ℕ) : ℝ) * (1 + Real.log (g v)) ^ (N - 1 - 1) *
          ((P.rate i v - P.rate l v) / g v)) / ((1 + Real.log (g v)) ^ (N - 1)) ^ 2 +
          (N - 1 : ℝ) * geometry.constant * 1) v := by
    have hgd : HasDerivAt g (P.rate i v - P.rate l v) v :=
      (hasDerivAt_referenceLog P i v).sub (hasDerivAt_referenceLog P l v)
    have hlog := ((hgd.log (hgpos v hv).ne').const_add 1)
    have hpow := hlog.pow (N - 1)
    have hinv := hpow.inv (pow_pos (by linarith [hL1 v hv]) _).ne'
    have hlin := (hasDerivAt_id v).const_mul ((N - 1 : ℝ) * geometry.constant)
    exact hinv.add hlin
  -- the derivative is nonnegative: monotone, so the left value is at most the right value
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s u)
    (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    (by
      intro v hv
      have hv' := interior_subset hv
      rw [(hderiv v hv').deriv, neg_div, mul_one]
      have hv0 : geometry.commonStart < v := hs.trans_le hv'.1
      set L := 1 + Real.log (g v) with hLdef
      have hL := hL1 v hv'
      have hLpos : 0 < L := by linarith
      have hrate := (geometry.real_gap_bounds true i i l v
        (by rw [geometry.common_start]; exact hv0) hil).2
      have hspeed0 : 0 ≤ P.rate i v - P.rate l v := by
        have := geometry.real_rate_order true i i l v (by rw [geometry.common_start]; exact hv0) hil
        linarith
      have hquot : (P.rate i v - P.rate l v) / g v ≤ geometry.constant * L ^ N := by
        rw [div_le_iff₀ (hgpos v hv')]
        have hpow : (1 + Real.log (g v)) ^ geometry.polylogPower ≤ L ^ N :=
          pow_le_pow_right₀ hL hN
        calc P.rate i v - P.rate l v ≤ geometry.constant * g v *
            (1 + Real.log (g v)) ^ geometry.polylogPower := hrate
          _ ≤ geometry.constant * g v * L ^ N :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le (hgpos v hv').le)
          _ = geometry.constant * L ^ N * g v := by ring
      have hN' : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN1
      have hkey : ((N - 1 : ℕ) : ℝ) * L ^ (N - 1 - 1) * ((P.rate i v - P.rate l v) / g v) /
          (L ^ (N - 1)) ^ 2 ≤ (N - 1 : ℝ) * geometry.constant := by
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN1]; simp
        rw [div_le_iff₀ (by positivity), hcast]
        have hN0 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          linarith
        rcases Nat.lt_or_ge N 2 with hN2 | hN2
        · have : N = 1 := by omega
          subst this
          simp
        · have hpowsplit : (L ^ (N - 1)) ^ 2 = L ^ (N - 1 - 1) * L ^ N := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [hpowsplit]
          have h1 := mul_le_mul_of_nonneg_left hquot
            (mul_nonneg hN0 (pow_nonneg hLpos.le (N - 1 - 1)))
          calc ((N : ℝ) - 1) * L ^ (N - 1 - 1) * ((P.rate i v - P.rate l v) / g v) ≤
              ((N : ℝ) - 1) * L ^ (N - 1 - 1) * (geometry.constant * L ^ N) := h1
            _ = ((N : ℝ) - 1) * geometry.constant * (L ^ (N - 1 - 1) * L ^ N) := by ring
      linarith)
  have := hmono ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu
  simp only at this
  rw [one_div, one_div]
  linarith

/-- A gap that is very large at the right end of a short window stays above
any level throughout the window. -/
theorem gap_ge_of_window (geometry : AngularGeometry P) {i l : Fin m} (hil : i < l)
    (N : ℕ) (hN : geometry.polylogPower ≤ N) (hN1 : 1 ≤ N)
    {s u T : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u) (hT : 1 ≤ T)
    (hsmall : 1 / (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ (N - 1) +
        (N - 1 : ℝ) * geometry.constant * (u - s) < 1 / (1 + Real.log T) ^ (N - 1))
    (hu1 : T ≤ P.referenceLog i u - P.referenceLog l u) :
    T ≤ P.referenceLog i s - P.referenceLog l s := by
  set g := fun v => P.referenceLog i v - P.referenceLog l v with hg
  have hgmono := gap_strictMonoOn geometry hil
  have hgcont : Continuous g := ((P.referenceLog_smooth i).continuous).sub
    ((P.referenceLog_smooth l).continuous)
  by_contra hlt
  have hlt' := not_le.mp hlt
  obtain ⟨v1, hv1, hgv1⟩ := intermediate_value_Icc hsu hgcont.continuousOn ⟨hlt'.le, hu1⟩
  have hv10 : geometry.commonStart < v1 := hs.trans_le hv1.1
  have hge : ∀ w ∈ Icc v1 u, 1 ≤ g w := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h, hgv1]; exact hT
    · have := hgmono hv10 (hv10.trans h) h
      simp only at this
      change g v1 < g w at this
      linarith
  have hineq := inv_log_gap_pow_le geometry hil N hN hN1 hv10 hv1.2 hge
  change 1 / (1 + Real.log (g v1)) ^ (N - 1) ≤ 1 / (1 + Real.log (g u)) ^ (N - 1) +
    (N - 1 : ℝ) * geometry.constant * (u - v1) at hineq
  rw [hgv1] at hineq
  have hC := geometry.constant_positive
  have hN0 : (0 : ℝ) ≤ (N - 1 : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hw : (N - 1 : ℝ) * geometry.constant * (u - v1) ≤ (N - 1 : ℝ) * geometry.constant * (u - s) :=
    mul_le_mul_of_nonneg_left (by linarith [hv1.1]) (mul_nonneg hN0 hC.le)
  change 1 / (1 + Real.log (g u)) ^ (N - 1) + (N - 1 : ℝ) * geometry.constant * (u - s) <
    1 / (1 + Real.log T) ^ (N - 1) at hsmall
  linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.gap_ge_of_window
