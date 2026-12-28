import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
import Hilbert16.PackageProofs.RetainedContours.Construction.Contour
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # A common numerical regime for prepared contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

private theorem fixedPolylog_eventually_le {C : ℝ} (Cnonnegative : 0 ≤ C) (power : ℕ) :
    ∃ floor : ℝ, ∀ f : ℝ, floor ≤ f → C * (1 + Real.log f) ^ power ≤ f := by
  obtain ⟨clock, bound⟩ := polylog_over_scale_le_of_clock power
  let u := max clock (2 * Real.log (1 + C))
  have Cpos : 0 < 1 + C := by linarith
  have large := Real.exp_le_exp.mpr (show Real.log (1 + C) ≤ u / 2 by
    have := le_max_right clock (2 * Real.log (1 + C))
    dsimp only [u]
    linarith only [this])
  rw [Real.exp_log Cpos] at large
  have pays : C * Real.exp (-u / 2) ≤ 1 := by
    have paid := mul_le_mul_of_nonneg_right large (Real.exp_pos (-u / 2)).le
    rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero] at paid
    linarith only [paid, (Real.exp_pos (-u / 2)).le]
  refine ⟨Real.exp u, fun f hf => ?_⟩
  have scale := bound u f (le_max_left _ _) hf
  have fPositive := (Real.exp_pos u).trans_le hf
  calc
    _ ≤ C * (Real.exp (-u / 2) * f) := mul_le_mul_of_nonneg_left scale Cnonnegative
    _ = (C * Real.exp (-u / 2)) * f := (mul_assoc _ _ _).symm
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right pays fPositive.le

/-- A common numerical logarithm and gap floor supplies the contour
regime at each actual column. The cutoff depends on the prescribed
weight and margin and on the common finite constants.
Source: `02-flags.tex:581–619,659–697`; `04-calculus.tex:46–77`. -/
theorem preparedContour_regime_of_logGapFloor (m : ℕ) {C w εmin : ℝ}
    (Cnonnegative : 0 ≤ C) (weight : 0 < w) (epsilon : 0 < εmin) (power : ℕ) :
    ∃ floor : ℝ, ∀ {k : ℕ} {F : FlagSignature m k} {P : FreePath F}
      {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
      (H : PathEstimates P D N width start) (u : ℝ), start < u → H.error.value u ≤ 1 / 100 →
      (∀ i, floor ≤ P.referenceLog i u) →
      (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      Regime H C power w εmin u := by
  obtain ⟨nodeFloor, atNode⟩ :=
    fixedPolylog_eventually_le (show 0 ≤ 1000 * (m : ℝ) * w * C / εmin by positivity) power
  obtain ⟨derivativeFloor, atDerivative⟩ :=
    fixedPolylog_eventually_le (show 0 ≤ 66 * (4 * C) ^ 5 by positivity) (power * 5)
  let weightGap := 100 * ((m : ℝ) + 1) * w
  have weightPositive : 0 < weightGap := by dsimp only [weightGap]; positivity
  have decay : Tendsto (fun g : ℝ => 2 * Real.exp (-g) +
      (8 * C) * (g ^ (power + 1) * Real.exp (-g))) atTop (𝓝 0) := by
    have zero := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2
    have later := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (power + 1)).const_mul (8 * C)
    simpa only [pow_zero, one_mul, mul_zero, add_zero] using zero.add later
  obtain ⟨gapFloor, atGap⟩ := eventually_atTop.mp
    (decay.eventually (Iio_mem_nhds (div_pos epsilon weightPositive)))
  let floor := max 100 (max nodeFloor (max derivativeFloor (max gapFloor (2 / εmin))))
  refine ⟨floor, ?_⟩
  intro k F P D N width start H u later error nodes gaps
  refine ⟨later, error, ?_, ?_⟩
  · intro i
    let f := P.referenceLog i u
    have ready := nodes i
    have hundred : 100 ≤ f := (le_max_left _ _).trans ready
    have fOne : 1 ≤ f := (by norm_num : (1 : ℝ) ≤ 100).trans hundred
    have node := atNode f ((le_max_left _ _).trans ((le_max_right _ _).trans ready))
    have derivative := atDerivative f ((le_max_left _ _).trans
      ((le_max_right nodeFloor _).trans ((le_max_right _ _).trans ready)))
    change 100 ≤ f ∧ 1000 * (m : ℝ) * w * C * (1 + Real.log f) ^ power ≤ εmin * f ∧
      66 * (4 * C * (1 + Real.log f) ^ power) ^ 5 ≤ f ^ 3
    refine ⟨hundred, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ epsilon] at node
      exact node.trans_eq (mul_comm _ _)
    · rw [mul_pow, ← pow_mul, ← mul_assoc]
      exact derivative.trans (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr fOne) (mul_nonneg (zero_le_one.trans fOne) (by linarith : 0 ≤ f + 1))])
  · intro i j order
    let g := P.referenceLog i u - P.referenceLog j u
    have ready := gaps i j order
    have ten : 10 ≤ g := (by norm_num : (10 : ℝ) ≤ 100).trans ((le_max_left _ _).trans ready)
    have gOne : 1 ≤ g := (by norm_num : (1 : ℝ) ≤ 10).trans ten
    have gPos := zero_lt_one.trans_le gOne
    have joined : max gapFloor (2 / εmin) ≤ g := (le_max_right _ _).trans ((le_max_right nodeFloor _).trans
      ((le_max_right _ _).trans ready))
    have gCut : gapFloor ≤ g := (le_max_left _ _).trans joined
    have upper : (1 + Real.log g) ^ power ≤ g ^ power :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg gOne])
        (by linarith only [Real.log_le_sub_one_of_pos gPos]) _
    let ratio := 2 * Real.exp (-g) * (1 + 4 * C * g * (1 + Real.log g) ^ power)
    have ratioNonnegative : 0 ≤ ratio := by
      have logNonnegative := Real.log_nonneg gOne
      dsimp only [ratio]
      positivity
    have ratioBound : ratio ≤ 2 * Real.exp (-g) + 8 * C * (g ^ (power + 1) * Real.exp (-g)) := by
      have upperProd := mul_le_mul_of_nonneg_left upper
        (show 0 ≤ (2 * Real.exp (-g)) * (4 * C * g) by positivity)
      dsimp only [ratio]
      rw [pow_succ]
      linarith only [upperProd]
    have small := (ratioBound.trans_lt (atGap g gCut)).le
    have paid := (le_div_iff₀ weightPositive).mp small
    change max 10 (2 / εmin) ≤ g ∧ 100 * (m : ℝ) * w * ratio ≤ εmin
    refine ⟨max_le ten ((le_max_right _ _).trans joined), ?_⟩
    have weightLe : 100 * (m : ℝ) * w ≤ weightGap := by
      dsimp only [weightGap]
      nlinarith only [weight.le]
    exact (mul_le_mul_of_nonneg_right weightLe ratioNonnegative).trans
      (by simpa only [mul_comm ratio weightGap] using paid)

#print axioms preparedContour_regime_of_logGapFloor

end Hilbert16.CleanRoom
