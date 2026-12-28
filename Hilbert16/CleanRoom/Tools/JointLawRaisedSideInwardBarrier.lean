import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.SideDeriv
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # Positivity of the raised barrier inward of its selected zero -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours Set
open Hilbert16.Separation (atHeight_mem_band_iff signedPhase_strictMonoOn signedPhase_nonnegative signedPhase_lt_pi_div_two)
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem inwardSide_negativeHeight_cos (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u t : ℝ}
    (inside : atHeight sign u t ∈ (G.room sign j).domain) (error : G.error.value u ≤ 1 / 100)
    (lower : -(1 / P.rate j u) ≤ t) (negative : t < 0) :
    1 / 2 ≤ Real.cos (th (G.determination sign j) sign j u t) := by
  have past : (G.room sign j).start < u := by simpa only [atHeight_re] using inside.1
  have rate := G.rates_positive sign j u past
  have delta := G.angular_imaginary sign j j (atHeight sign u t) le_rfl inside
  rw [atHeight_re, abs_atHeight_im] at delta
  have height : |t| * P.rate j u ≤ 1 := (le_div_iff₀ rate).mp (by rwa [abs_of_neg negative, neg_le])
  have phase : |((G.determination sign j).logarithm j (atHeight sign u t)).im| ≤ 101 / 100 := by
    calc
      _ ≤ |((G.determination sign j).logarithm j (atHeight sign u t)).im -
        (atHeight sign u t).im * P.rate j u| + |(atHeight sign u t).im * P.rate j u| := by
          nth_rw 1 [← sub_add_cancel ((G.determination sign j).logarithm j (atHeight sign u t)).im
            ((atHeight sign u t).im * P.rate j u)]
          exact abs_add_le _ _
      _ ≤ 1 / 100 + 1 := by
        apply add_le_add _ ?_
        · rw [mul_assoc] at delta
          exact delta.trans ((mul_le_mul_of_nonneg_left height (G.error.nonnegative u)).trans_eq (mul_one _) |>.trans error)
        · rwa [abs_mul, abs_atHeight_im, abs_of_pos rate]
      _ = _ := by norm_num
  have same : |th (G.determination sign j) sign j u t| =
      |((G.determination sign j).logarithm j (atHeight sign u t)).im| := by
    simp only [th, lg, abs_mul, abs_lateralSign, one_mul]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    (same.trans_le (phase.trans (by linarith [Real.pi_gt_d2])))

/-- Below the raised zero, a small phase directly pays the raised
barrier. Where the sine is large, the strict derivative bound gives
the same positivity up to the zero on the actual angular slice.
Source: 02-flags.tex:581–630,659–697. -/
theorem raisedSide_barrier_positive_inward_at_power (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u t side w K shift : ℝ} (powerLower : 2 ≤ K) (shiftBound : shift ≤ G.error.value u)
    (inside : atHeight sign u t ∈ (G.room sign j).domain)
    (sideInside : atHeight sign u side ∈ (G.room sign j).domain) (below : t < side)
    (lower : -(1 / P.rate j u) ≤ t) (error : G.error.value u ≤ 1 / 100)
    (large : 11 ≤ P.referenceLog j u)
    (later : w * (∑ l ∈ Finset.univ.filter (j < ·),
        ((G.determination sign j).scale l (atHeight sign u t)).re) ≤
      Real.exp (rl (G.determination sign j) sign j u t) / 32)
    (zero : ((G.determination sign j).barrier j w K (atHeight sign u side)).re - shift = 0)
    (derivative : ∀ v, atHeight sign u v ∈ (G.room sign j).domain →
      1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u v) →
      ∃ d, HasDerivAt (fun x => ((G.determination sign j).barrier j w K (atHeight sign u x)).re - shift) d v ∧ d < 0) :
    0 < ((G.determination sign j).barrier j w K (atHeight sign u t)).re - shift := by
  let B := G.room sign j
  let L := G.determination sign j
  let phase := th L sign j u
  let barrier (v : ℝ) := (L.barrier j w K (atHeight sign u v)).re - shift
  have past : B.start < u := by simpa only [atHeight_re] using inside.1
  have realLarge : 10 ≤ (lg L sign j u t).re := by
    have near := (abs_le.mp (G.angular_real sign j j (atHeight sign u t) le_rfl inside)).1
    rw [atHeight_re] at near
    change 10 ≤ (L.logarithm j (atHeight sign u t)).re
    linarith
  by_cases cosLarge : 1 / 2 ≤ Real.cos (phase t)
  · have own : Real.exp (rl L sign j u t) / 2 ≤ (L.scale j (atHeight sign u t)).re := by
      rw [scale_re_eq, div_eq_mul_one_div (Real.exp _)]
      exact mul_le_mul_of_nonneg_left cosLarge (Real.exp_pos _).le
    have normLarge := realLarge.trans (Complex.re_le_norm _)
    have logNe : lg L sign j u t ≠ 0 := by intro h; rw [h, Complex.zero_re] at realLarge; linarith
    have marginUpper : (margin L j K (atHeight sign u t)).re ≤ Real.exp (rl L sign j u t) / 100 := by
      apply (Complex.re_le_norm _).trans
      change ‖Complex.exp (lg L sign j u t) / Complex.exp ((K : ℂ) * Complex.log (lg L sign j u t))‖ ≤ _
      rw [norm_exp_div_cpowK _ _ logNe, div_eq_mul_one_div (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc
        _ ≤ ‖lg L sign j u t‖ ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [powerLower])
        _ = 1 / ‖lg L sign j u t‖ ^ 2 := by rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_cast
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    rw [barrier_re]
    change 0 < (L.scale j (atHeight sign u t)).re -
      w * (∑ l ∈ Finset.univ.filter (j < ·), (L.scale l (atHeight sign u t)).re) -
      (margin L j K (atHeight sign u t)).re - shift
    change w * (∑ l ∈ Finset.univ.filter (j < ·), (L.scale l (atHeight sign u t)).re) ≤
      Real.exp (rl L sign j u t) / 32 at later
    have hp := Real.exp_pos (rl L sign j u t)
    have shiftPaid : shift ≤ Real.exp (rl L sign j u t) / 100 := by
      have expLarge := Real.exp_le_exp.mpr (show 0 ≤ rl L sign j u t from by
        change 0 ≤ (lg L sign j u t).re; linarith)
      rw [Real.exp_zero] at expLarge
      linarith only [shiftBound, error, expLarge]
    linarith only [own, later, marginUpper, shiftPaid, hp]
  · have tNonnegative : 0 ≤ t := by
      by_contra! h
      exact cosLarge (inwardSide_negativeHeight_cos G inside error lower h)
    have onRoom (v : ℝ) (held : v ∈ Icc t side) : atHeight sign u v ∈ B.domain := by
      obtain ⟨_, lo, _⟩ := (atHeight_mem_band_iff _ _ _).mp inside
      obtain ⟨_, _, hi⟩ := (atHeight_mem_band_iff _ _ _).mp sideInside
      exact (atHeight_mem_band_iff B u v).mpr ⟨past, lo.trans_le held.1, held.2.trans_lt hi⟩
    have positivePhase (v : ℝ) (held : v ∈ Icc t side) : 0 ≤ phase v ∧ phase v < Real.pi / 2 :=
      ⟨signedPhase_nonnegative G (onRoom v held) le_rfl (tNonnegative.trans held.1) (by linarith),
        signedPhase_lt_pi_div_two G (onRoom v held) le_rfl (by linarith)⟩
    have firstBounds := positivePhase t (left_mem_Icc.mpr below.le)
    have sine : 1 / 2 ≤ Real.sin (phase t) := by
      have nonnegative := Real.sin_nonneg_of_nonneg_of_le_pi firstBounds.1 (by linarith [firstBounds.2, Real.pi_pos])
      have cosNonnegative := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, firstBounds.1], firstBounds.2⟩).le
      have absCos : |Real.cos (phase t)| ≤ 1 / 2 := by
        rw [abs_of_nonneg cosNonnegative]
        exact le_of_not_ge cosLarge
      have h := sin_ge_of_cos_le firstBounds.1 (by linarith [firstBounds.2, Real.pi_pos]) absCos (by norm_num)
      linarith
    have sineAt (v : ℝ) (held : v ∈ Icc t side) : 1 / 2 ≤ Real.sin (phase v) := by
      have monotone := (signedPhase_strictMonoOn G past (le_refl j) (by linarith)).monotoneOn
      have compare : phase t ≤ phase v := monotone ((atHeight_mem_band_iff _ _ _).mp inside).2
        ((atHeight_mem_band_iff _ _ _).mp (onRoom v held)).2 held.1
      exact sine.trans (Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, firstBounds.1], firstBounds.2.le⟩
        ⟨by linarith [Real.pi_pos, (positivePhase v held).1], (positivePhase v held).2.le⟩ compare)
    have decreasing : StrictAntiOn barrier (Icc t side) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc t side)
      · intro v held
        obtain ⟨_, deriv, _⟩ := derivative v (onRoom v held) (sineAt v held)
        exact deriv.continuousAt.continuousWithinAt
      · intro v held
        have included := interior_subset held
        obtain ⟨_, deriv, strict⟩ := derivative v (onRoom v included) (sineAt v included)
        rwa [deriv.deriv]
    have gt := decreasing (left_mem_Icc.mpr below.le) (right_mem_Icc.mpr below.le) below
    rw [show barrier side = 0 from zero] at gt
    exact gt

/-- The inward sign at the earlier band's prescribed power. -/
theorem raisedSide_barrier_positive_inward (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u t side w : ℝ} (inside : atHeight sign u t ∈ (G.room sign j).domain)
    (sideInside : atHeight sign u side ∈ (G.room sign j).domain) (below : t < side)
    (lower : -(1 / P.rate j u) ≤ t) (error : G.error.value u ≤ 1 / 100)
    (large : 11 ≤ P.referenceLog j u)
    (later : w * (∑ l ∈ Finset.univ.filter (j < ·),
        ((G.determination sign j).scale l (atHeight sign u t)).re) ≤
      Real.exp (rl (G.determination sign j) sign j u t) / 32)
    (zero : ((G.determination sign j).barrier j w G.sidePower (atHeight sign u side)).re = 0)
    (derivative : ∀ v, atHeight sign u v ∈ (G.room sign j).domain →
      1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u v) →
      ∃ d, HasDerivAt (fun x => ((G.determination sign j).barrier j w G.sidePower (atHeight sign u x)).re) d v ∧ d < 0) :
    0 < ((G.determination sign j).barrier j w G.sidePower (atHeight sign u t)).re := by
  have d (v : ℝ) (h : atHeight sign u v ∈ (G.room sign j).domain)
      (sine : 1 / 2 ≤ Real.sin (th (G.determination sign j) sign j u v)) :
      ∃ x, HasDerivAt (fun t => ((G.determination sign j).barrier j w G.sidePower
        (atHeight sign u t)).re - 0) x v ∧ x < 0 := by
    simpa only [sub_zero] using derivative v h sine
  simpa only [sub_zero] using raisedSide_barrier_positive_inward_at_power G G.sidePower_lower
    (G.error.nonnegative u) inside sideInside below lower error large later (by simpa only [sub_zero] using zero) d

#print axioms raisedSide_barrier_positive_inward_at_power
#print axioms raisedSide_barrier_positive_inward

end Hilbert16.CleanRoom.JointGrowth
