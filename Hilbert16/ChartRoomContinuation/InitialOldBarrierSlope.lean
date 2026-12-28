import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialOldLogSlope
import Hilbert16.CleanRoom.Tools.InitialRoomLogSlope
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDerivPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-! # The speed of the original side barrier -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- A bound on the later scales controls their contribution to the
vertical derivative of the original side barrier. Source
`02-flags.tex:352–364,602–630,659–697`. -/
theorem initialOldRoom_barrier_derivative_bound_of_scale_ratio
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u t : ℝ} (inside : atHeight sign u t ∈ (G.room sign j).domain)
    (error : G.error.value u ≤ 1 / 100) (refLarge : 5 ≤ P.referenceLog j u)
    {α : ℝ} (ratioNonnegative : 0 ≤ α)
    (laterScale : ∀ i, j < i → Real.exp (P.referenceLog i u) ≤ α * Real.exp (P.referenceLog j u)) :
    ∃ d, HasDerivAt
      (fun s => ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u s)).re) d t ∧
        |d| ≤ (3 + G.sideWeight * ((m : ℝ) * α)) *
          (Real.exp (P.referenceLog j u + G.error.value u) *
            ((1 + 2 * G.error.value u) * P.rate j u)) := by
  let L := G.determination sign j
  let z := atHeight sign u t
  let e := G.error.value u
  let X := Real.exp (P.referenceLog j u + e) * ((1 + 2 * e) * P.rate j u)
  have roomLate : (G.room sign j).start < u := by simpa only [atHeight_re] using inside.1
  have rate : 0 < P.rate j u := G.rates_positive sign j u roomLate
  have eNonneg : 0 ≤ e := G.error.nonnegative u
  have Xnonneg : 0 ≤ X := by dsimp only [X]; positivity
  have logBounds (i : Fin m) (order : j ≤ i) :
      |rl L sign i u t - P.referenceLog i u| ≤ e := by
    have h := G.angular_real sign j i z order inside
    simpa only [z, atHeight_re, rl, lg, L, e] using h
  have scaleBound (i : Fin m) (order : j ≤ i) {c : ℝ} (cNonnegative : 0 ≤ c)
      (scale : Real.exp (P.referenceLog i u) ≤ c * Real.exp (P.referenceLog j u)) :
      Real.exp (rl L sign i u t) * ‖dlg L sign i u t‖ ≤ c * X := by
    have speed := initialOldRoom_norm_logarithm_derivative G order inside
    have rateLe : P.rate i u ≤ P.rate j u := by
      rcases order.lt_or_eq with h | h
      · exact (G.real_rate_order sign j j i u roomLate h).le
      · rw [← h]
    have speedLe := speed.trans (mul_le_mul_of_nonneg_left rateLe (by positivity : 0 ≤ 1 + 2 * e))
    have valueLe : rl L sign i u t ≤ P.referenceLog i u + e := by
      linarith only [(abs_le.mp (logBounds i order)).2]
    have expLe : Real.exp (rl L sign i u t) ≤ c * Real.exp (P.referenceLog j u + e) := by
      refine (Real.exp_le_exp.mpr valueLe).trans ?_
      rw [Real.exp_add, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right scale (Real.exp_pos _).le
    exact (mul_le_mul expLe speedLe (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)
  have ownScale : Real.exp (rl L sign j u t) * ‖dlg L sign j u t‖ ≤ X := by
    simpa only [one_mul] using scaleBound j le_rfl (c := 1) zero_le_one (by rw [one_mul])
  let later := Finset.univ.filter (j < ·)
  let realDeriv (i : Fin m) := (Complex.exp (lg L sign i u t) * dlg L sign i u t).re
  have realTerm (i : Fin m) {c : ℝ}
      (bound : Real.exp (rl L sign i u t) * ‖dlg L sign i u t‖ ≤ c) :
      |realDeriv i| ≤ c := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp]
    exact bound
  have sumBound : |∑ i ∈ later, realDeriv i| ≤ ((m : ℝ) * α) * X := by
    calc
      _ ≤ ∑ i ∈ later, |realDeriv i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ later, α * X := by
        apply Finset.sum_le_sum
        intro i hi
        have ij := (Finset.mem_filter.mp hi).2
        exact realTerm i (scaleBound i ij.le ratioNonnegative (laterScale i ij))
      _ = (later.card : ℝ) * (α * X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (α * X) := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mul_nonneg ratioNonnegative Xnonneg)
      _ = _ := by ring
  have realLarge : 4 ≤ (lg L sign j u t).re := by
    change 4 ≤ rl L sign j u t
    have err : e ≤ 1 / 100 := error
    linarith only [(abs_le.mp (logBounds j le_rfl)).1, refLarge, err]
  have normLarge : 4 ≤ ‖lg L sign j u t‖ := realLarge.trans (Complex.re_le_norm _)
  have slit : lg L sign j u t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (lt_of_lt_of_le (by norm_num) realLarge)
  have Lnorm : 1 ≤ ‖lg L sign j u t‖ := (by norm_num : (1 : ℝ) ≤ 4).trans normLarge
  have marginBound : ‖margin L j G.sidePower z‖ ≤ Real.exp (rl L sign j u t) := by
    change ‖Complex.exp (lg L sign j u t) /
      Complex.exp ((G.sidePower : ℂ) * Complex.log (lg L sign j u t))‖ ≤ _
    rw [norm_exp_div_cpowK _ _ (Complex.slitPlane_ne_zero slit)]
    have inv : ‖lg L sign j u t‖ ^ (-G.sidePower) ≤ 1 := by
      calc
        _ ≤ ‖lg L sign j u t‖ ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le Lnorm (by linarith [G.sidePower_lower])
        _ = _ := Real.rpow_zero _
    exact mul_le_of_le_one_right (Real.exp_pos _).le inv
  have ratio : ‖((G.sidePower : ℂ) / lg L sign j u t)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [G.sidePower_lower]),
      div_le_iff₀ (lt_of_lt_of_le (by norm_num) normLarge), one_mul]
    exact G.sidePower_upper.trans normLarge
  have factor : ‖(1 : ℂ) - (G.sidePower : ℂ) / lg L sign j u t‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simpa only [norm_one, one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) ratio)
  have marginTerm :
      |(margin L j G.sidePower z * dlg L sign j u t *
        (1 - (G.sidePower : ℂ) / lg L sign j u t)).re| ≤ 2 * X := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul]
    have h := (mul_le_mul_of_nonneg_right marginBound (norm_nonneg _)).trans ownScale
    exact (mul_le_mul h factor (norm_nonneg _) Xnonneg).trans_eq (mul_comm _ _)
  refine ⟨_, barrier_hasDerivAt L sign j G.sideWeight G.sidePower (G.domain_inside sign j inside) slit, ?_⟩
  let p := (margin L j G.sidePower z * dlg L sign j u t *
    (1 - (G.sidePower : ℂ) / lg L sign j u t)).re
  change |realDeriv j - G.sideWeight * (∑ i ∈ later, realDeriv i) - p| ≤ _
  have weighted : |G.sideWeight * ∑ i ∈ later, realDeriv i| ≤ G.sideWeight * (((m : ℝ) * α) * X) := by
    rw [abs_mul, abs_of_pos G.sideWeight_positive]
    exact mul_le_mul_of_nonneg_left sumBound G.sideWeight_positive.le
  calc
    _ ≤ |realDeriv j - G.sideWeight * ∑ i ∈ later, realDeriv i| + |p| := abs_sub _ _
    _ ≤ (|realDeriv j| + |G.sideWeight * ∑ i ∈ later, realDeriv i|) + |p| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (X + G.sideWeight * (((m : ℝ) * α) * X)) + 2 * X :=
      add_le_add (add_le_add (realTerm j ownScale) weighted) marginTerm
    _ = _ := by ring

/-- All terms in the original side barrier have vertical derivatives
bounded on the owning exponential rate scale. Source
`02-flags.tex:352–364,602–630,659–697`. -/
theorem initialOldRoom_barrier_derivative_bound
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u t : ℝ} (inside : atHeight sign u t ∈ (G.room sign j).domain)
    (error : G.error.value u ≤ 1 / 100) (refLarge : 5 ≤ P.referenceLog j u)
    (referenceOrder : ∀ i, j ≤ i → P.referenceLog i u ≤ P.referenceLog j u) :
    ∃ d, HasDerivAt
      (fun s => ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u s)).re) d t ∧
        |d| ≤ (3 + G.sideWeight * (m : ℝ)) *
          (Real.exp (P.referenceLog j u + G.error.value u) *
            ((1 + 2 * G.error.value u) * P.rate j u)) := by
  simpa only [one_mul, mul_one] using
    initialOldRoom_barrier_derivative_bound_of_scale_ratio G inside error refLarge
      (α := 1) zero_le_one (fun i hi => by
        rw [one_mul]
        exact Real.exp_le_exp.mpr (referenceOrder i hi.le))

#print axioms initialOldRoom_barrier_derivative_bound_of_scale_ratio
#print axioms initialOldRoom_barrier_derivative_bound

end Hilbert16.FramePolynomial.ChartRoomAssembly
