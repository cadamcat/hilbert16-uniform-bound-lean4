import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableScalarExistence
/-! # Real stable solutions for the actual bounded holomorphic forcing -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set
open scoped NNReal

theorem norm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

theorem norm_complexify_sub {n : ℕ} (x y : Space n) :
    ‖complexify x - complexify y‖ = ‖x - y‖ := by
  have heq : complexify x - complexify y = complexify (x - y) := by
    ext j
    simp only [complexify, Pi.sub_apply, Complex.ofReal_sub]
  rw [heq, norm_complexify]

def stableSlowArgument {p : ℕ} (η : Space p) (t v : ℝ) : Space (2 + p) := Fin.append ![t, v] η

theorem stableSlowArgument_room (S : StableSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (t v : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hv : |v| < S.stateRadius) :
    complexify (stableSlowArgument η t v) ∈ S.field.domain := by
  have hnorm : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    rwa [norm_complexify_sub]
  have htime : ∃ r ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) - (r : ℂ)‖ < S.timeSlack :=
    ⟨t, ht, by simpa only [sub_self, norm_zero] using S.timeSlack_positive⟩
  have h := S.larger_room (t : ℂ) (v : ℂ) (complexify η) htime
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv) hnorm
  convert h using 1
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> rfl
  · simp [complexify, stableSlowArgument]

def stableForcing (S : StableSpec) (η : Space S.ordinaryDimension) (w : ℝ × ℝ) : ℝ :=
  S.field.realValue (stableSlowArgument η w.1 w.2)

theorem analyticAt_stableSlowArgument {p : ℕ} (η : Space p) (w : ℝ × ℝ) :
    AnalyticAt ℝ (fun x : ℝ × ℝ => stableSlowArgument η x.1 x.2) w := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_snd
  · simp only [stableSlowArgument, Fin.append_right]
    change AnalyticAt ℝ (fun _ : ℝ × ℝ => η i) w
    exact analyticAt_const

theorem analyticAt_stableForcing (S : StableSpec) (η : Space S.ordinaryDimension) (w : ℝ × ℝ)
    (hw : complexify (stableSlowArgument η w.1 w.2) ∈ S.field.domain) :
    AnalyticAt ℝ (stableForcing S η) w := by
  exact AnalyticAt.comp (g := S.field.realValue)
    (f := fun x : ℝ × ℝ => stableSlowArgument η x.1 x.2)
    (bounded_field_real_analytic S.field _ hw) (analyticAt_stableSlowArgument η w)

theorem stableForcing_bound (S : StableSpec) (η : Space S.ordinaryDimension) (w : ℝ × ℝ)
    (hw : complexify (stableSlowArgument η w.1 w.2) ∈ S.field.domain) :
    |stableForcing S η w| ≤ S.field.bound :=
  (Complex.abs_re_le_norm _).trans (S.field.bounded _ hw)

theorem stableForcing_lipschitz (S : StableSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ L, LipschitzOnWith L (stableForcing S η)
      (Icc (0, -(S.stateRadius / 2)) (1, S.stateRadius / 2)) := by
  have hc : ContDiffOn ℝ 1 (stableForcing S η)
      (Icc (0, -(S.stateRadius / 2)) (1, S.stateRadius / 2)) := by
    intro w hw
    have hv : |w.2| < S.stateRadius := by
      have h := abs_le.mpr ⟨hw.1.2, hw.2.2⟩
      linarith only [h, S.stateRadius_positive]
    exact (analyticAt_stableForcing S η w
      (stableSlowArgument_room S η hη w.1 w.2 ⟨hw.1.1, hw.2.1⟩ hv)).contDiffAt.contDiffWithinAt
  have hconvex : Convex ℝ (Icc ((0 : ℝ), -(S.stateRadius / 2)) (1, S.stateRadius / 2)) := by
    rw [← Icc_prod_Icc]
    exact (convex_Icc (0 : ℝ) 1).prod (convex_Icc _ _)
  exact hc.exists_lipschitzOnWith (by norm_num) hconvex isCompact_Icc

def stableThreshold (S : StableSpec) : ℝ := 1 + 4 * S.field.bound / S.stateRadius

theorem stableThreshold_positive (S : StableSpec) : 0 < stableThreshold S := by
  dsimp only [stableThreshold]
  have h := div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) S.field.bound_positive) S.stateRadius_positive
  linarith only [h]

/-- The actual source forcing has one full-interval smaller state bound for
all damping parameters above a fixed threshold and all ordinary parameters
in the displayed larger parameter room. Source: 07-regular.tex:119–129. -/
theorem exists_stable_source_solution (S : StableSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (q v₀ : ℝ)
    (hq : stableThreshold S < q) (hv₀ : |v₀| ≤ S.stateRadius / 4) :
    ∃ v : ℝ → ℝ, v 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-q * v t + stableForcing S η (t, v t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |v t| ≤ S.stateRadius / 4 := by
  have hqpos : 0 < q := (stableThreshold_positive S).trans hq
  have hforce : S.field.bound < q * ((S.stateRadius / 2) / 2) := by
    have hsmall : 4 * S.field.bound / S.stateRadius < q := by
      change 1 + 4 * S.field.bound / S.stateRadius < q at hq
      linarith only [hq]
    have hmul := (div_lt_iff₀ S.stateRadius_positive).mp hsmall
    linarith only [hmul]
  obtain ⟨L, hL⟩ := stableForcing_lipschitz S η hη
  have hbound : ∀ w ∈ Icc (0, -(S.stateRadius / 2)) (1, S.stateRadius / 2),
      |stableForcing S η w| ≤ S.field.bound := by
    intro w hw
    apply stableForcing_bound
    apply stableSlowArgument_room S η hη w.1 w.2 ⟨hw.1.1, hw.2.1⟩
    have h := abs_le.mpr ⟨hw.1.2, hw.2.2⟩
    linarith only [h, S.stateRadius_positive]
  have hfour : (2 : ℝ) * 2 = 4 := by norm_num
  simpa only [div_div, hfour] using exists_stable_scalar_solution (stableForcing S η)
    (S.stateRadius / 2) S.field.bound q (half_pos S.stateRadius_positive) S.field.bound_positive.le
    hqpos.le hforce L hL hbound v₀ (by simpa only [div_div, hfour] using hv₀)

#print axioms stableSlowArgument_room
#print axioms stableForcing_lipschitz
#print axioms exists_stable_source_solution

end Hilbert16.TerminalModels
