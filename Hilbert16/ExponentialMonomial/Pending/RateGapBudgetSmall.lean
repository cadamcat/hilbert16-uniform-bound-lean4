import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.FringeRooms
/-! # Small descending scale budgets under an exponential fringe error -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/- Source: 04-calculus.tex:299–304,324–329.
Keep the small background budget inside the descending recursion. Choose a
fixed D at least one and at least exp(1) times one plus every coefficient-row
sum. Put V=exp(x+1), Q=D*V. Once M*Q^(m+1) is small, descend to show each
budget at node i is at most M*Q^(m-i.val): the next exponent beta is at most
one, so exp(beta) is at most exp(1). The scalar condition follows because
exp(x)/x^5 dominates every affine function of x. Only the final segment at p
needs bounds on scaleNorm; earlier values are never used in its recursion.
-/
/-- A strictly later node is smaller in the descending node measure. -/
private theorem later_node_smaller' {m : ℕ} {i l : Fin m} (h : i < l) :
    (measure fun t : Fin m => m - t.val).rel l i := by
  show m - l.val < m - i.val
  exact Nat.sub_lt_sub_left i.isLt h

/-- An exponentially small fringe error dominates every finite triangular
scale amplification, uniformly on a final segment of nodes.
Source: 04-calculus.tex:299–304,324–329. -/
theorem rateGapBudget_uniform_small {m k : ℕ} (F : FlagSignature m k)
    (C a c : ℝ) (hC : 0 ≤ C) (ha : 0 < a) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ S : ℝ,
      Real.exp x / (c * x ^ 5) ≤ S →
      ∀ (p : Fin m) (scaleNorm : Fin m → ℝ),
        (∀ l, p ≤ l → 0 ≤ scaleNorm l ∧ scaleNorm l ≤ Real.exp (x + 1)) →
        ∀ l, p ≤ l → rateGapBudget F (C * Real.exp (-a * S)) scaleNorm l ≤ 1 := by
  classical
  -- A fixed constant that dominates every coefficient-row sum.
  set D0 : ℝ := 1 + ∑ i : Fin m, ∑ l : Fin m, ‖(F.coefficient i l : ℂ)‖ with hD0
  have hD0_one : 1 ≤ D0 := by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ l : Fin m, ‖(F.coefficient i l : ℂ)‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
    rw [hD0]
    linarith
  have hD0_nonneg : 0 ≤ D0 := le_trans zero_le_one hD0_one
  have hrow : ∀ i : Fin m,
      (∑ l ∈ Finset.univ.filter (i < ·), ‖(F.coefficient i l : ℂ)‖) ≤ D0 := by
    intro i
    have hsub : (∑ l ∈ Finset.univ.filter (fun l => i < l),
          ‖(F.coefficient i l : ℂ)‖) ≤ ∑ l : Fin m, ‖(F.coefficient i l : ℂ)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun l _ _ => norm_nonneg _)
    have hsingle : (∑ l : Fin m, ‖(F.coefficient i l : ℂ)‖) ≤
        ∑ j : Fin m, ∑ l : Fin m, ‖(F.coefficient j l : ℂ)‖ :=
      Finset.single_le_sum (f := fun j : Fin m => ∑ l : Fin m, ‖(F.coefficient j l : ℂ)‖)
        (fun j _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)
    rw [hD0]
    linarith
  -- The geometric factor and the finite constant attached to it.
  set A : ℝ := D0 * (100 * (D0 + 1)) ^ m with hA
  have hA_nonneg : 0 ≤ A := by
    rw [hA]
    have h : (0 : ℝ) < 100 * (D0 + 1) := by linarith
    exact mul_nonneg hD0_nonneg (pow_nonneg h.le m)
  set L : ℝ := Real.log (C * (A + 1)) with hL
  -- The scalar threshold: an affine function of `x` over `a`.
  set B : ℝ := 5040 * c * ((m : ℝ) + |L|) / a with hB
  have hB_nonneg : 0 ≤ B := by
    rw [hB]
    have h1 : (0 : ℝ) ≤ (m : ℝ) + |L| := by positivity
    have h2 : (0 : ℝ) ≤ c := hc.le
    have h3 : (0 : ℝ) ≤ 5040 * c := mul_nonneg (by norm_num) h2
    have h4 : (0 : ℝ) ≤ 5040 * c * ((m : ℝ) + |L|) := mul_nonneg h3 h1
    exact div_nonneg h4 ha.le
  -- Scalar onset: the exponential quotient beats every affine bound.
  have hscalar : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x : ℝ, T₀ ≤ x →
      (m : ℝ) * (x + 2) + L ≤ a * (Real.exp x / (c * x ^ 5)) := by
    refine ⟨max 2 (2 * B + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
    intro x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxB : 2 * B + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx2
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
    have hexp : x ^ 7 / 5040 ≤ Real.exp x := by
      have h := Real.pow_div_factorial_le_exp x hxpos.le 7
      norm_num at h
      exact h
    have hden : (0 : ℝ) < c * x ^ 5 := mul_pos hc (pow_pos hxpos 5)
    -- `a` times the factorial bound against the quotient.
    have h1 : a * (x ^ 7 / 5040) / (c * x ^ 5) ≤ a * (Real.exp x / (c * x ^ 5)) := by
      have hstep := mul_le_mul_of_nonneg_left hexp (div_nonneg ha.le hden.le)
      calc a * (x ^ 7 / 5040) / (c * x ^ 5)
          = (a / (c * x ^ 5)) * (x ^ 7 / 5040) := by ring
        _ ≤ (a / (c * x ^ 5)) * Real.exp x := hstep
        _ = a * (Real.exp x / (c * x ^ 5)) := by ring
    have h2 : a * (x ^ 7 / 5040) / (c * x ^ 5) = a * x ^ 2 / (5040 * c) := by
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp
    -- The polynomial quotient dominates the affine bound.
    have h3 : (m : ℝ) * (x + 2) + L ≤ a * x ^ 2 / (5040 * c) := by
      have hc5040 : (0 : ℝ) < 5040 * c := mul_pos (by norm_num) hc
      have hBa : B * a = 5040 * c * ((m : ℝ) + |L|) := by
        rw [hB]
        field_simp
      have hPx : B * a * (x + 2) ≤ a * x ^ 2 := by
        have hPle : B ≤ x / 2 := by linarith
        have hstep : B * (x + 2) ≤ (x / 2) * (x + 2) :=
          mul_le_mul_of_nonneg_right hPle (by linarith)
        have hstep2 : (x / 2) * (x + 2) ≤ x ^ 2 := by nlinarith [hx2]
        calc B * a * (x + 2) = a * (B * (x + 2)) := by ring
          _ ≤ a * ((x / 2) * (x + 2)) := mul_le_mul_of_nonneg_left hstep ha.le
          _ ≤ a * x ^ 2 := mul_le_mul_of_nonneg_left hstep2 ha.le
      have habs : (m : ℝ) * (x + 2) + L ≤ ((m : ℝ) + |L|) * (x + 2) := by
        have h1 : (m : ℝ) * (x + 2) + L ≤ (m : ℝ) * (x + 2) + |L| := by
          linarith [le_abs_self L]
        have h2 : (m : ℝ) * (x + 2) + |L| ≤ ((m : ℝ) + |L|) * (x + 2) := by
          have h3 : (0 : ℝ) ≤ |L| := abs_nonneg L
          nlinarith [hx2, h3]
        linarith
      have hdiv : ((m : ℝ) + |L|) * (x + 2) ≤ a * x ^ 2 / (5040 * c) := by
        rw [le_div_iff₀ hc5040]
        have hPx' : 5040 * c * ((m : ℝ) + |L|) * (x + 2) ≤ a * x ^ 2 := by
          rw [← hBa]
          exact hPx
        nlinarith [hPx']
      linarith
    calc (m : ℝ) * (x + 2) + L ≤ a * x ^ 2 / (5040 * c) := h3
      _ = a * (x ^ 7 / 5040) / (c * x ^ 5) := h2.symm
      _ ≤ a * (Real.exp x / (c * x ^ 5)) := h1
  obtain ⟨T, hT, hTprop⟩ := hscalar
  refine ⟨T, hT, ?_⟩
  intro x hxT S hS p scaleNorm hscale l hl
  have hx1 : (1 : ℝ) ≤ x := le_trans hT hxT
  set M : ℝ := C * Real.exp (-a * S) with hM
  have hM_nonneg : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hC (Real.exp_pos _).le
  set R : ℝ := 100 * (D0 + 1) * Real.exp (x + 2) with hR
  have hR_one : 1 ≤ R := by
    rw [hR]
    have h1 : (0 : ℝ) < Real.exp (x + 2) := Real.exp_pos _
    have h2 : (1 : ℝ) ≤ 100 * (D0 + 1) := by linarith
    have h3 : (1 : ℝ) ≤ Real.exp (x + 2) := Real.one_le_exp (by linarith)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (100 * (D0 + 1)) * Real.exp (x + 2) :=
          mul_le_mul h2 h3 zero_le_one (by linarith)
  have hR_nonneg : 0 ≤ R := le_trans zero_le_one hR_one
  -- The hypothesis that the small background kills the whole recursion.
  have hMsmall : M * (D0 * R ^ m + 1) ≤ 1 := by
    have hx2_nonneg : (0 : ℝ) ≤ (m : ℝ) * (x + 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    have hAR : D0 * R ^ m = A * Real.exp ((m : ℝ) * (x + 2)) := by
      rw [hR, hA, mul_pow, ← Real.exp_nat_mul]
      ring
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · rw [hM, ← hC0]
      simp
    · have hE1 : 1 ≤ Real.exp ((m : ℝ) * (x + 2)) := Real.one_le_exp hx2_nonneg
      have hstep1 : D0 * R ^ m + 1 ≤ (A + 1) * Real.exp ((m : ℝ) * (x + 2)) := by
        rw [hAR]
        nlinarith [hE1, hA_nonneg]
      have hstep2 : M * (D0 * R ^ m + 1) ≤
          C * (A + 1) * Real.exp ((m : ℝ) * (x + 2) - a * S) := by
        rw [hM]
        have hkey : C * Real.exp (-a * S) * ((A + 1) * Real.exp ((m : ℝ) * (x + 2))) =
            C * (A + 1) * Real.exp ((m : ℝ) * (x + 2) - a * S) := by
          rw [show (m : ℝ) * (x + 2) - a * S = (m : ℝ) * (x + 2) + -a * S by ring,
            Real.exp_add]
          ring
        calc C * Real.exp (-a * S) * (D0 * R ^ m + 1)
            ≤ C * Real.exp (-a * S) * ((A + 1) * Real.exp ((m : ℝ) * (x + 2))) :=
              mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hC (Real.exp_pos _).le)
          _ = C * (A + 1) * Real.exp ((m : ℝ) * (x + 2) - a * S) := hkey
      have hstep3 : C * (A + 1) * Real.exp ((m : ℝ) * (x + 2) - a * S) ≤
          C * (A + 1) * Real.exp ((m : ℝ) * (x + 2) - a * (Real.exp x / (c * x ^ 5))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg hC (by linarith [hA_nonneg]))
        have h1 : a * (Real.exp x / (c * x ^ 5)) ≤ a * S :=
          mul_le_mul_of_nonneg_left hS ha.le
        linarith
      have hpos : (0 : ℝ) < C * (A + 1) := by
        have h1 : (0 : ℝ) < A + 1 := by linarith
        exact mul_pos hCpos h1
      have hstep4 : C * (A + 1) *
          Real.exp ((m : ℝ) * (x + 2) - a * (Real.exp x / (c * x ^ 5))) =
          Real.exp (L + ((m : ℝ) * (x + 2) - a * (Real.exp x / (c * x ^ 5)))) := by
        rw [hL, Real.exp_add, Real.exp_log hpos]
      have hstep5 : Real.exp (L + ((m : ℝ) * (x + 2) -
          a * (Real.exp x / (c * x ^ 5)))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        linarith [hTprop x hxT]
      linarith [hstep2, hstep3, hstep4, hstep5]
  -- Descending induction on the final segment.
  have hmain : ∀ i : Fin m, p ≤ i →
      0 ≤ rateGapBudget F M scaleNorm i ∧
        rateGapBudget F M scaleNorm i ≤ M * R ^ (m - i.val) := by
    intro i
    apply (measure fun t : Fin m => m - t.val).wf.induction i
    intro i ih hi
    by_cases hfree : i ∈ Set.range F.freeNode
    · rw [rateGapBudget_free F M scaleNorm hfree]
      exact ⟨le_rfl, mul_nonneg hM_nonneg (pow_nonneg hR_nonneg _)⟩
    · rw [rateGapBudget_dependent F M scaleNorm hfree]
      set beta : ℝ := (∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M with hbeta
      have hbeta_nonneg : 0 ≤ beta := by
        rw [hbeta]
        refine add_nonneg (Finset.sum_nonneg fun l hl' => ?_) hM_nonneg
        have hlt : i < l := (Finset.mem_filter.mp hl').2
        exact mul_nonneg (norm_nonneg _)
          (ih l (later_node_smaller' hlt) (le_trans hi hlt.le)).1
      have hsum : (∑ l ∈ Finset.univ.filter (i < ·),
          ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) ≤
          D0 * (M * R ^ (m - i.val - 1)) := by
        have hterm : ∀ l ∈ Finset.univ.filter (fun l => i < l),
            ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l ≤
              ‖(F.coefficient i l : ℂ)‖ * (M * R ^ (m - i.val - 1)) := by
          intro l hl'
          have hlt : i < l := (Finset.mem_filter.mp hl').2
          have hb := (ih l (later_node_smaller' hlt) (le_trans hi hlt.le)).2
          have hpow : R ^ (m - l.val) ≤ R ^ (m - i.val - 1) := by
            refine pow_le_pow_right₀ hR_one ?_
            omega
          exact mul_le_mul_of_nonneg_left
            (le_trans hb (mul_le_mul_of_nonneg_left hpow hM_nonneg)) (norm_nonneg _)
        have hsum_le : (∑ l ∈ Finset.univ.filter (fun l => i < l),
            ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) ≤
            (∑ l ∈ Finset.univ.filter (fun l => i < l),
              ‖(F.coefficient i l : ℂ)‖) * (M * R ^ (m - i.val - 1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hterm
        exact le_trans hsum_le (mul_le_mul_of_nonneg_right (hrow i)
          (mul_nonneg hM_nonneg (pow_nonneg hR_nonneg _)))
      have hbeta_le : beta ≤ M * (D0 * R ^ (m - i.val - 1) + 1) := by
        rw [hbeta]
        have hstep : (∑ l ∈ Finset.univ.filter (i < ·),
            ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M ≤
            D0 * (M * R ^ (m - i.val - 1)) + M := add_le_add hsum le_rfl
        have heq : D0 * (M * R ^ (m - i.val - 1)) + M =
            M * (D0 * R ^ (m - i.val - 1) + 1) := by ring
        rw [heq] at hstep
        exact hstep
      have hbeta_le_1 : beta ≤ 1 := by
        refine le_trans hbeta_le ?_
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hM_nonneg) hMsmall
        have hpow : R ^ (m - i.val - 1) ≤ R ^ m :=
          pow_le_pow_right₀ hR_one (by omega)
        have hstep : D0 * R ^ (m - i.val - 1) ≤ D0 * R ^ m :=
          mul_le_mul_of_nonneg_left hpow hD0_nonneg
        linarith
      have hb2 : beta ≤ M * (2 * (D0 * R ^ (m - i.val - 1))) := by
        refine le_trans hbeta_le ?_
        refine mul_le_mul_of_nonneg_left ?_ hM_nonneg
        have hp : 1 ≤ D0 * R ^ (m - i.val - 1) := by
          have h1 : 1 ≤ R ^ (m - i.val - 1) := one_le_pow₀ hR_one
          nlinarith [hD0_one, h1]
        linarith
      constructor
      · exact mul_nonneg (hscale i hi).1 (mul_nonneg hbeta_nonneg (Real.exp_nonneg _))
      · have hexp_one : Real.exp beta ≤ Real.exp 1 := Real.exp_le_exp.mpr hbeta_le_1
        have hcoef : 2 * D0 * Real.exp (x + 2) ≤ R := by
          have h2 : 2 * D0 ≤ 100 * (D0 + 1) := by linarith
          have h3 : (0 : ℝ) < Real.exp (x + 2) := Real.exp_pos _
          calc 2 * D0 * Real.exp (x + 2) = (2 * D0) * Real.exp (x + 2) := by ring
            _ ≤ (100 * (D0 + 1)) * Real.exp (x + 2) :=
                mul_le_mul_of_nonneg_right h2 h3.le
            _ = R := by rw [hR]
        calc scaleNorm i * (beta * Real.exp beta)
            ≤ Real.exp (x + 1) * (beta * Real.exp beta) :=
              mul_le_mul_of_nonneg_right (hscale i hi).2
                (mul_nonneg hbeta_nonneg (Real.exp_nonneg _))
          _ ≤ Real.exp (x + 1) *
                ((M * (2 * (D0 * R ^ (m - i.val - 1)))) * Real.exp 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact mul_le_mul hb2 hexp_one (Real.exp_nonneg _)
                (mul_nonneg hM_nonneg (mul_nonneg (by norm_num)
                  (mul_nonneg hD0_nonneg (pow_nonneg hR_nonneg _))))
          _ = (Real.exp (x + 1) * Real.exp 1) *
                (M * (2 * (D0 * R ^ (m - i.val - 1)))) := by ring
          _ = Real.exp (x + 2) * (M * (2 * (D0 * R ^ (m - i.val - 1)))) := by
              rw [← Real.exp_add, show x + 1 + 1 = x + 2 by ring]
          _ = (2 * D0 * Real.exp (x + 2)) * (M * R ^ (m - i.val - 1)) := by ring
          _ ≤ R * (M * R ^ (m - i.val - 1)) :=
              mul_le_mul_of_nonneg_right hcoef
                (mul_nonneg hM_nonneg (pow_nonneg hR_nonneg _))
          _ = M * R ^ (m - i.val) := by
              have hk : m - i.val = (m - i.val - 1) + 1 := by omega
              conv_rhs => rw [hk, pow_succ]
              ring
  have hfin := (hmain l hl).2
  have hpow : R ^ (m - l.val) ≤ R ^ m := pow_le_pow_right₀ hR_one (Nat.sub_le _ _)
  have hstep : M * R ^ (m - l.val) ≤ M * R ^ m :=
    mul_le_mul_of_nonneg_left hpow hM_nonneg
  have hMRm : M * R ^ m ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM_nonneg) hMsmall
    have h1 : R ^ m ≤ D0 * R ^ m := by
      calc R ^ m = 1 * R ^ m := (one_mul _).symm
        _ ≤ D0 * R ^ m := mul_le_mul_of_nonneg_right hD0_one (pow_nonneg hR_nonneg _)
    linarith
  linarith [hfin, hstep, hMRm]

end Hilbert16.ExponentialMonomial
