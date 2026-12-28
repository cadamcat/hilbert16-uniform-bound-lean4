import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # Factors of a charge coefficient from its outer series and its inner factor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A coefficient `F = Out R · In R` (at every anchor `R`) whose outer part is the truncated outer series of
`O` and whose inner part is the inner factor of `I`, both up to `e^{-c |Q|}` at the anchors comparable to `|Q|`,
has outer and inner factors.
Proof sketch: `outer := O.outer`, `outerFormal := O.outerFormal`, `inner := I.inner`, …; `formalRadius := min`,
`gevrey := max` (bounds are monotone in `gevrey ≥ 1`, analyticity restricts to the smaller ball). For `link`:
`proportion₀ := min p_O (1 / (2 g_O))`, `T := max (max T_O T_I) 1`; at the actual arguments `ζ = chargeArguments d q Q`
(`hargs`: `ζ ∈ ball 0 (2 r)` and the cap) `‖∑_{j<J} O.outer j q ζ w Q⁻¹^j‖ ≤ g_O ∑_j (g_O J / ‖Q‖)^j ≤ 2 g_O`
(`O.outer_bound`, `j! ≤ J^j`, `J ≤ p ‖Q‖`), `‖In R q Q w‖ ≤ g_I + C_I` (`I.inner_bound`, `hI`), `q` lies in the inner
room (first and fourth conditions of the wide room) and `‖ζ 0‖ ≤ ‖ζ‖ < 2 r`; then
`‖F - Σ · inner‖ ≤ ‖Out - Σ‖ ‖In‖ + ‖Σ‖ ‖In - inner‖` (`hF`). Source: `06-additive.tex:1065–1089`. -/
theorem slowChargeFactors_of_parts {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    {Out In : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hF : ∀ R q Q w, F q Q w = Out R q Q w * In R q Q w)
    (O : SlowChargeOuter r θ₀ α₀ room upper) (I : SlowChargeInner d r θ₀ α₀ room upper)
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ R : ℝ,
      R ≤ 4 * 2 * ‖Q‖ → chargeArguments d q Q ∈ Metric.ball 0 (2 * r) ∧
        ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖)
    (hO : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖Out R q Q w - ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)))
    (hI : ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖In R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ ≤
            constant * Real.exp (-(decay * ‖Q‖))) :
    Nonempty (SlowChargeFactors d r θ₀ s₀ α₀ room upper F) := by
  obtain ⟨pO, hpO, hOb⟩ := hO
  obtain ⟨TI, dI, cI, hdI, hcI, hIb⟩ := hI
  have hgO : 0 < O.gevrey := lt_of_lt_of_le one_pos O.one_le_gevrey
  have hgI : 0 < I.gevrey := lt_of_lt_of_le one_pos I.one_le_gevrey
  have hGO : O.gevrey ≤ max O.gevrey I.gevrey := le_max_left _ _
  have hGI : I.gevrey ≤ max O.gevrey I.gevrey := le_max_right _ _
  refine Nonempty.intro
    { outer := O.outer
      outerFormal := O.outerFormal
      inner := I.inner
      innerFormal := I.innerFormal
      innerInfinite := I.innerInfinite
      formalRadius := min O.formalRadius I.formalRadius
      formalRadius_gt := lt_min O.formalRadius_gt I.formalRadius_gt
      gevrey := max O.gevrey I.gevrey
      one_le_gevrey := O.one_le_gevrey.trans hGO
      outer_analytic := O.outer_analytic
      outer_bound := ?outer_bound
      outerFormal_analytic := ?outerFormal_analytic
      outerFormal_bound := ?outerFormal_bound
      outer_formal := ?outer_formal
      inner_analytic := I.inner_analytic
      inner_bound := ?inner_bound
      inner_anchor := I.inner_anchor
      innerFormal_analytic := ?innerFormal_analytic
      innerFormal_bound := ?innerFormal_bound
      inner_formal := I.inner_formal
      innerInfinite_analytic := I.innerInfinite_analytic
      innerInfinite_bound := I.innerInfinite_bound
      inner_infinite := I.inner_infinite
      infinite_formal := I.infinite_formal
      link := ?link }
  case outer_bound =>
    intro j q ζ w hq hζ hw
    exact (O.outer_bound j q ζ w hq hζ hw).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgO.le hGO _) (Nat.cast_nonneg _))
  case outerFormal_analytic =>
    intro j k
    exact (O.outerFormal_analytic j k).mono
      (Set.prod_mono (Metric.ball_subset_ball (min_le_left O.formalRadius I.formalRadius))
        subset_rfl)
  case outerFormal_bound =>
    intro j k ζ w hζ hw
    exact (O.outerFormal_bound j k ζ w
      (Metric.ball_subset_ball (min_le_left O.formalRadius I.formalRadius) hζ) hw).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgO.le hGO _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
  case outer_formal =>
    obtain ⟨p₀, hp₀, hp⟩ := O.outer_formal
    refine ⟨p₀, hp₀, fun p hp0 hpp => ?_⟩
    obtain ⟨dO, cO, hdO, hcO, h⟩ := hp p hp0 hpp
    refine ⟨dO, cO, hdO, hcO, fun j q ζ w hq hζ hw J hJ₁ hJ₂ => ?_⟩
    refine (h j q ζ w hq hζ hw J hJ₁ hJ₂).trans ?_
    have hpow : O.gevrey ^ (j + 1) ≤ (max O.gevrey I.gevrey) ^ (j + 1) :=
      pow_le_pow_left₀ hgO.le hGO _
    have hexp : 0 ≤ Real.exp (-(dO * ‖q‖)) := (Real.exp_pos _).le
    have h1 : cO * O.gevrey ^ (j + 1) ≤ cO * (max O.gevrey I.gevrey) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left hpow hcO.le
    have h2 : cO * O.gevrey ^ (j + 1) * (j.factorial : ℝ) ≤
        cO * (max O.gevrey I.gevrey) ^ (j + 1) * (j.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 hexp
  case inner_bound =>
    intro R q z w hq hR hz hw hc
    exact (I.inner_bound R q z w hq hR hz hw hc).trans hGI
  case innerFormal_analytic =>
    intro k
    exact (I.innerFormal_analytic k).mono
      (Set.prod_mono (Metric.ball_subset_ball (min_le_right O.formalRadius I.formalRadius))
        subset_rfl)
  case innerFormal_bound =>
    intro k z w hz hw
    exact (I.innerFormal_bound k z w
      (lt_of_lt_of_le hz (min_le_right O.formalRadius I.formalRadius)) hw).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgI.le hGI _) (Nat.cast_nonneg _))
  case link =>
    refine ⟨min pO (1 / (2 * O.gevrey)), lt_min hpO (one_div_pos.mpr (by linarith)),
      fun p hp0 hpp => ?_⟩
    have hpO' : p ≤ pO := hpp.trans (min_le_left _ _)
    have hpg : p ≤ 1 / (2 * O.gevrey) := hpp.trans (min_le_right _ _)
    obtain ⟨TO, dO, cO, hdO, hcO, hOp⟩ := hOb p hp0 hpO'
    refine ⟨max (max TO TI) 1, min dO dI, cO * (I.gevrey + cI) + 2 * O.gevrey * cI,
      lt_min hdO hdI, add_pos (mul_pos hcO (by linarith)) (mul_pos (mul_pos two_pos hgO) hcI),
      fun q Q hqQ hT w hw R hR1 hR2 hqR J hJ1 hJ2 => ?_⟩
    have hqin : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
    have hTO : TO < ‖Q‖ := lt_of_le_of_lt ((le_max_left TO TI).trans (le_max_left _ _)) hT
    have hTI' : TI < ‖Q‖ := lt_of_le_of_lt ((le_max_right TO TI).trans (le_max_left _ _)) hT
    have hT1 : 1 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
    have hQpos : 0 < ‖Q‖ := lt_trans one_pos hT1
    have hQne : ‖Q‖ ≠ 0 := hQpos.ne'
    obtain ⟨hζ, hcap⟩ := hargs q Q hqQ R hR2
    have hz0 : ‖chargeArguments d q Q 0‖ < 2 * r :=
      lt_of_le_of_lt (norm_le_pi_norm (chargeArguments d q Q) 0) (mem_ball_zero_iff.mp hζ)
    have hterm : ∀ j ∈ Finset.range J,
        ‖O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤ O.gevrey * (1 / (2 : ℝ)) ^ j := by
      intro j hj
      have hjJ : j ≤ J := (Finset.mem_range.mp hj).le
      have hfac : (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by
        exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hjJ j)
      have hinv : 0 ≤ ‖Q‖⁻¹ := inv_nonneg.mpr (norm_nonneg Q)
      have hJx : (J : ℝ) * ‖Q‖⁻¹ ≤ p := by
        have h' : (J : ℝ) * ‖Q‖⁻¹ ≤ (p * ‖Q‖) * ‖Q‖⁻¹ := mul_le_mul_of_nonneg_right hJ2 hinv
        rwa [mul_assoc, mul_inv_cancel₀ hQne, mul_one] at h'
      have hgp : O.gevrey * p ≤ 1 / 2 := by
        have h' := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * O.gevrey)).mp hpg
        calc O.gevrey * p = p * (2 * O.gevrey) / 2 := by ring
          _ ≤ 1 / 2 := by linarith
      have hbase : O.gevrey * ((J : ℝ) * ‖Q‖⁻¹) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hJx hgO.le).trans hgp
      have hbase0 : 0 ≤ O.gevrey * ((J : ℝ) * ‖Q‖⁻¹) :=
        mul_nonneg hgO.le (mul_nonneg (Nat.cast_nonneg _) hinv)
      have hb := O.outer_bound j q (chargeArguments d q Q) w hqin hζ hw
      calc ‖O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖
          = ‖O.outer j q (chargeArguments d q Q) w‖ * ‖Q‖⁻¹ ^ j := by
            rw [norm_mul, norm_pow, norm_inv]
        _ ≤ (O.gevrey ^ (j + 1) * (j.factorial : ℝ)) * ‖Q‖⁻¹ ^ j :=
            mul_le_mul_of_nonneg_right hb (pow_nonneg hinv _)
        _ ≤ (O.gevrey ^ (j + 1) * (J : ℝ) ^ j) * ‖Q‖⁻¹ ^ j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac (pow_nonneg hgO.le _)) (pow_nonneg hinv _)
        _ = O.gevrey * (O.gevrey * ((J : ℝ) * ‖Q‖⁻¹)) ^ j := by ring
        _ ≤ O.gevrey * (1 / (2 : ℝ)) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase j) hgO.le
    have hsum : ‖∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖
        ≤ 2 * O.gevrey := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range J, ‖O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖
          ≤ ∑ j ∈ Finset.range J, O.gevrey * (1 / (2 : ℝ)) ^ j := Finset.sum_le_sum hterm
        _ = O.gevrey * ∑ j ∈ Finset.range J, (1 / (2 : ℝ)) ^ j := by rw [Finset.mul_sum]
        _ ≤ O.gevrey * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) hgO.le
        _ = 2 * O.gevrey := by ring
    have hOp' := hOp q Q hqQ hTO w hw R hR1 hR2 hqR J hJ1 hJ2
    have hIbd := hIb q Q hqQ hTI' w hw R hR1 hR2 hqR
    have hinB := I.inner_bound R q (chargeArguments d q Q 0) w hqin hqR hz0 hw hcap
    have hcI' : cI * Real.exp (-(dI * ‖Q‖)) ≤ cI :=
      mul_le_of_le_one_right hcI.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdI.le (norm_nonneg Q))))
    have hIn : ‖In R q Q w‖ ≤ I.gevrey + cI := by
      calc ‖In R q Q w‖
          = ‖I.inner R q (chargeArguments d q Q 0) w
              + (In R q Q w - I.inner R q (chargeArguments d q Q 0) w)‖ := by
            congr 1; ring
        _ ≤ ‖I.inner R q (chargeArguments d q Q 0) w‖
              + ‖In R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ := norm_add_le _ _
        _ ≤ I.gevrey + cI := add_le_add hinB (hIbd.trans hcI')
    calc ‖F q Q w - (∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j)
          * I.inner R q (chargeArguments d q Q 0) w‖
        = ‖(Out R q Q w - ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j)
              * In R q Q w
            + (∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j)
              * (In R q Q w - I.inner R q (chargeArguments d q Q 0) w)‖ := by
          rw [hF R q Q w]
          congr 1
          ring
      _ ≤ ‖(Out R q Q w - ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j)
              * In R q Q w‖
            + ‖(∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j)
              * (In R q Q w - I.inner R q (chargeArguments d q Q 0) w)‖ := norm_add_le _ _
      _ = ‖Out R q Q w - ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖
              * ‖In R q Q w‖
            + ‖∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖
              * ‖In R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (cO * Real.exp (-(dO * ‖Q‖))) * (I.gevrey + cI)
            + (2 * O.gevrey) * (cI * Real.exp (-(dI * ‖Q‖))) :=
          add_le_add
            (mul_le_mul hOp' hIn (norm_nonneg _) (mul_nonneg hcO.le (Real.exp_pos _).le))
            (mul_le_mul hsum hIbd (norm_nonneg _) (by linarith))
      _ ≤ (cO * (I.gevrey + cI) + 2 * O.gevrey * cI) * Real.exp (-(min dO dI * ‖Q‖)) := by
          have he1 : Real.exp (-(dO * ‖Q‖)) ≤ Real.exp (-(min dO dI * ‖Q‖)) :=
            Real.exp_le_exp.mpr
              (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left dO dI) (norm_nonneg Q)))
          have he2 : Real.exp (-(dI * ‖Q‖)) ≤ Real.exp (-(min dO dI * ‖Q‖)) :=
            Real.exp_le_exp.mpr
              (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right dO dI) (norm_nonneg Q)))
          have hK1 : 0 ≤ cO * (I.gevrey + cI) := mul_nonneg hcO.le (by linarith)
          have hK2 : 0 ≤ 2 * O.gevrey * cI := mul_nonneg (by linarith) hcI.le
          calc (cO * Real.exp (-(dO * ‖Q‖))) * (I.gevrey + cI)
                + (2 * O.gevrey) * (cI * Real.exp (-(dI * ‖Q‖)))
              = (cO * (I.gevrey + cI)) * Real.exp (-(dO * ‖Q‖))
                + (2 * O.gevrey * cI) * Real.exp (-(dI * ‖Q‖)) := by ring
            _ ≤ (cO * (I.gevrey + cI)) * Real.exp (-(min dO dI * ‖Q‖))
                + (2 * O.gevrey * cI) * Real.exp (-(min dO dI * ‖Q‖)) :=
              add_le_add (mul_le_mul_of_nonneg_left he1 hK1) (mul_le_mul_of_nonneg_left he2 hK2)
            _ = (cO * (I.gevrey + cI) + 2 * O.gevrey * cI) * Real.exp (-(min dO dI * ‖Q‖)) := by
              ring

end Hilbert16.AdditiveA
