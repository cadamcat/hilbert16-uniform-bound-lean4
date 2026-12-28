import Hilbert16.TerminalModels.BoundedScalarExistence
import Hilbert16.TerminalModels.ScalarTrapping
/-! # Full-interval stable solutions with a uniform smaller state interval -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric
open scoped NNReal

/-- Truncation is used only for existence. Inward boundary derivatives keep
the resulting solution in a smaller interval, where it solves the exact
original stable equation. The state bound is independent of the damping
parameter. Source: 07-regular.tex:119–129. -/
theorem exists_stable_scalar_solution (g : ℝ × ℝ → ℝ) (R B q : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hq : 0 ≤ q) (hforce : B < q * (R / 2))
    (L : ℝ≥0) (hLip : LipschitzOnWith L g (Icc (0, -R) (1, R)))
    (hbound : ∀ x ∈ Icc (0, -R) (1, R), |g x| ≤ B)
    (v₀ : ℝ) (hv₀ : |v₀| ≤ R / 2) :
    ∃ v : ℝ → ℝ, v 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-q * v t + g (t, v t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |v t| ≤ R / 2 := by
  let cv := scalarClamp (-R) R (by linarith only [hR])
  let ct := scalarClamp (0 : ℝ) 1 zero_le_one
  have hcv : LipschitzWith 1 cv := scalarClamp_lipschitz _ _ _
  have hct : LipschitzWith 1 ct := scalarClamp_lipschitz _ _ _
  have hcv_mem (v : ℝ) : cv v ∈ Icc (-R) R := scalarClamp_mem _ _ _ v
  have hct_mem (t : ℝ) : ct t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem _ _ _ t
  have hbox (t v : ℝ) : (ct t, cv v) ∈ Icc (0, -R) (1, R) :=
    ⟨⟨(hct_mem t).1, (hcv_mem v).1⟩, ⟨(hct_mem t).2, (hcv_mem v).2⟩⟩
  let f : ℝ → ℝ → ℝ := fun t v => -q * cv v + g (ct t, cv v)
  let Q : ℝ≥0 := ⟨q, hq⟩
  have hslow (t : ℝ) : LipschitzWith L (fun v => g (ct t, cv v)) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    calc
      dist (g (ct t, cv v)) (g (ct t, cv w)) ≤ L * dist (ct t, cv v) (ct t, cv w) :=
        hLip.dist_le_mul _ (hbox t v) _ (hbox t w)
      _ = L * dist (cv v) (cv w) := by
        simp only [Prod.dist_eq, dist_self]
        congr 1
        exact max_eq_right dist_nonneg
      _ ≤ L * dist v w := mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using hcv.dist_le_mul v w) L.coe_nonneg
  have hfLip (t : ℝ) : LipschitzWith (Q + L) (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    have hlin : dist (-q * cv v) (-q * cv w) ≤ q * dist v w := by
      calc
        dist (-q * cv v) (-q * cv w) = q * dist (cv v) (cv w) := by
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_neg, abs_of_nonneg hq, Real.dist_eq]
        _ ≤ q * dist v w := mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using hcv.dist_le_mul v w) hq
    have hadd := dist_add_add_le (-q * cv v) (g (ct t, cv v))
      (-q * cv w) (g (ct t, cv w))
    have hslow' := (hslow t).dist_le_mul v w
    change dist (f t v) (f t w) ≤ (q + (L : ℝ)) * dist v w
    dsimp only [f] at *
    nlinarith only [hadd, hlin, hslow']
  have hfcont (v : ℝ) : Continuous (fun t => f t v) := by
    have hmap : Continuous (fun t : ℝ => (ct t, cv v)) :=
      hct.continuous.prodMk continuous_const
    exact continuous_const.add (hLip.continuousOn.comp_continuous hmap (fun t => hbox t v))
  have hfbound (t v : ℝ) : |f t v| ≤ q * R + B := by
    have hv := abs_le.mpr (hcv_mem v)
    have hg := hbound _ (hbox t v)
    calc
      |f t v| ≤ |-q * cv v| + |g (ct t, cv v)| := abs_add_le _ _
      _ = q * |cv v| + |g (ct t, cv v)| := by rw [abs_mul, abs_neg, abs_of_nonneg hq]
      _ ≤ q * R + B := add_le_add (mul_le_mul_of_nonneg_left hv hq) hg
  let F : ℝ≥0 := ⟨q * R + B, add_nonneg (mul_nonneg hq hR.le) hB⟩
  obtain ⟨v, hinitial, hv⟩ := exists_scalar_solution_on_unit_interval f F (Q + L)
    (fun t _ => hfLip t) (fun v => (hfcont v).continuousOn) (fun t _ => hfbound t) v₀
  have hfexact (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : z ∈ Icc (-R) R) :
      f t z = -q * z + g (t, z) := by
    have hcvt : cv z = z := scalarClamp_eq_self _ _ _ hz
    have hctt : ct t = t := scalarClamp_eq_self _ _ _ ht
    simp only [f, hcvt, hctt]
  have hhalf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : |z| ≤ R / 2) :
      (t, z) ∈ Icc (0, -R) (1, R) := by
    have habs := abs_le.mp hz
    exact ⟨⟨ht.1, by linarith only [habs.1, hR]⟩,
      ⟨ht.2, by linarith only [habs.2, hR]⟩⟩
  have htrapped : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (-(R / 2)) (R / 2) := by
    apply scalar_solution_trapped f v 0 1 (-(R / 2)) (R / 2) hv
    · rw [hinitial]
      exact abs_le.mp hv₀
    · intro t ht
      have ht' := Ico_subset_Icc_self ht
      have hz : |-(R / 2)| ≤ R / 2 := by rw [abs_neg, abs_of_pos (half_pos hR)]
      have hg := (abs_le.mp (hbound _ (hhalf t ht' _ hz))).1
      rw [hfexact t ht' _ ⟨by linarith only [hR], by linarith only [hR]⟩]
      linarith only [hforce, hg]
    · intro t ht
      have ht' := Ico_subset_Icc_self ht
      have hz : |R / 2| ≤ R / 2 := le_of_eq (abs_of_pos (half_pos hR))
      have hg := (abs_le.mp (hbound _ (hhalf t ht' _ hz))).2
      rw [hfexact t ht' _ ⟨by linarith only [hR], by linarith only [hR]⟩]
      linarith only [hforce, hg]
  refine ⟨v, hinitial, ?_, fun t ht => abs_le.mpr (htrapped t ht)⟩
  intro t ht
  have hz := htrapped t ht
  have hder := hv t ht
  rw [hfexact t ht _ ⟨by linarith only [hz.1, hR], by linarith only [hz.2, hR]⟩] at hder
  exact hder

#print axioms exists_stable_scalar_solution

end Hilbert16.TerminalModels
