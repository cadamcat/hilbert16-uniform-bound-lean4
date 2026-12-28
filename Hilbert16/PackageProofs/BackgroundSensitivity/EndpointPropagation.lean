import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.BackgroundSensitivity.ExponentialDifference
import Hilbert16.PackageProofs.BackgroundSensitivity.LeadingDerivative
/-! # Propagation of endpoint background discrepancies -/

noncomputable section

namespace Hilbert16.PackageProofs.BackgroundSensitivity

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Finite-jet background sensitivity, under bounded real background
derivatives. The constant and threshold depend on the two endpoint
estimates. Source: 02-flags.tex:735–774. -/
theorem background_sensitivity_of_derivative_bound {P : FreePath F} {N : ℕ}
    {width start : ℝ} {D0all D1all : Bool → Fin m → BandDetermination P}
    (E0 : PathEstimates P D0all N width start)
    (E1 : PathEstimates P D1all N width start) (q : ℕ)
    (L : ℝ) (hL : 0 ≤ L)
    (hdifference : ∀ sign j l z, z ∈ angularRange P j width start →
      ‖(D1all sign j).background z l -
        (D0all sign j).background z l‖ ≤ L * |z.im| ^ q)
    (M : ℝ) (hM : ∀ i u, start < u → |deriv (fun v => P.referenceBackground v i) u| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ, ∀ sign j l z, j ≤ l →
      z ∈ angularRange P j width start → U ≤ z.re →
      ‖(D1all sign j).logarithm l z -
        (D0all sign j).logarithm l z‖ ≤
          C * P.rate l z.re * |z.im| ^ q := by
  obtain ⟨Ue0, hUe0⟩ := eventually_atTop.mp
    (E0.error.tends_zero.eventually (ge_mem_nhds one_pos))
  obtain ⟨Ue1, hUe1⟩ := eventually_atTop.mp
    (E1.error.tends_zero.eventually (ge_mem_nhds one_pos))
  let Ue := max Ue0 Ue1
  have hre0 : ∀ sign j l z, j ≤ l →
      z ∈ angularRange P j width start → Ue ≤ z.re →
      ((D0all sign j).logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
    intro sign j l z hjl hz hUz
    have h1 := E0.angular_real sign j l z hjl hz
    have h2 := hUe0 z.re ((le_max_left _ _).trans hUz)
    have := (abs_le.mp h1).2
    linarith
  have hre1 : ∀ sign j l z, j ≤ l →
      z ∈ angularRange P j width start → Ue ≤ z.re →
      ((D1all sign j).logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
    intro sign j l z hjl hz hUz
    have h1 := E1.angular_real sign j l z hjl hz
    have h2 := hUe1 z.re ((le_max_right _ _).trans hUz)
    have := (abs_le.mp h1).2
    linarith
  have key : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ U : ℝ, ∀ i : Fin m, m ≤ i.val + n →
      ∀ sign j z, j ≤ i → z ∈ angularRange P j width start → U ≤ z.re →
      ‖(D1all sign j).logarithm i z - (D0all sign j).logarithm i z‖ ≤
        K * P.rate i z.re * (L * |z.im| ^ q) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, 0, fun i hi => absurd hi (by omega)⟩
    | succ n ih =>
      obtain ⟨K, hK, U, hU⟩ := ih
      by_cases hn : n + 1 ≤ m
      · set i₀ : Fin m := ⟨m - (n + 1), by omega⟩ with hi₀
        have hnode : ∀ i : Fin m, m ≤ i.val + (n + 1) → ¬ m ≤ i.val + n → i = i₀ :=
          fun i h1 h2 => Fin.ext (by simp only [hi₀]; omega)
        by_cases hfree : i₀ ∈ Set.range F.freeNode
        · refine ⟨K, hK, U, fun i hi sign j z hji hz hUz => ?_⟩
          by_cases hin : m ≤ i.val + n
          · exact hU i hin sign j z hji hz hUz
          · obtain rfl := hnode i hi hin
            obtain ⟨l, hl⟩ := hfree
            have hz0 := E0.determination_domain sign j hz
            have hz1 := E1.determination_domain sign j hz
            rw [← hl, (D1all sign j).free_identity z hz1 l,
              (D0all sign j).free_identity z hz0 l, sub_self, norm_zero]
            have := (E0.positive (F.freeNode l) z.re hz.1).2
            positivity
        · obtain ⟨Kd, hKd, hev⟩ := leading_derivative_estimate E0 hM hfree
          obtain ⟨Ud, hUd⟩ := eventually_atTop.mp hev
          refine ⟨K + 2 + Real.exp 1 * K * Kd, by positivity, max (max U Ud) Ue,
            fun i hi sign j z hji hz hUz => ?_⟩
          have hUz1 : U ≤ z.re := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hUz
          have hUz2 : Ud ≤ z.re := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hUz
          have hUz3 : Ue ≤ z.re := (le_max_right _ _).trans hUz
          have hW : 0 ≤ L * |z.im| ^ q := by positivity
          have hΛi := (E0.positive i z.re hz.1).2
          by_cases hin : m ≤ i.val + n
          · calc _ ≤ K * P.rate i z.re * (L * |z.im| ^ q) := hU i hin sign j z hji hz hUz1
              _ ≤ (K + 2 + Real.exp 1 * K * Kd) * P.rate i z.re * (L * |z.im| ^ q) := by
                gcongr
                have : 0 ≤ Real.exp 1 * K * Kd := by positivity
                linarith
          · obtain rfl := hnode i hi hin
            set D1 := D1all sign j
            set D0 := D0all sign j
            have hz0 := E0.determination_domain sign j hz
            have hz1 := E1.determination_domain sign j hz
            set W := L * |z.im| ^ q
            -- each exponential difference
            have hterm : ∀ l, ‖(F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
                  |F.coefficient i₀ l| * (Real.exp 1 * Real.exp (P.referenceLog l z.re)) *
                    (K * P.rate l z.re * W) := by
              intro l
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              by_cases hcl : F.coefficient i₀ l = 0
              · simp [hcl]
              · rw [mul_assoc]
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                have hil : i₀ < l := by
                  by_contra hle
                  exact hcl (F.triangular i₀ l (not_lt.mp hle))
                have hjl : j ≤ l := hji.trans hil.le
                have hl : m ≤ l.val + n := by
                  have : i₀.val < l.val := hil
                  simp only [hi₀] at this
                  omega
                have hih := hU l hl sign j z hjl hz hUz1
                have hR1 := hre1 sign j l z hjl hz hUz3
                have hR0 := hre0 sign j l z hjl hz hUz3
                calc ‖Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z)‖
                    ≤ Real.exp (P.referenceLog l z.re + 1) *
                        ‖D1.logarithm l z - D0.logarithm l z‖ :=
                      norm_exp_sub_exp_le_of_re_le hR1 hR0
                  _ ≤ Real.exp (P.referenceLog l z.re + 1) * (K * P.rate l z.re * W) := by
                      gcongr
                  _ = Real.exp 1 * Real.exp (P.referenceLog l z.re) *
                        (K * P.rate l z.re * W) := by
                      rw [Real.exp_add]; ring
            have hsum : ‖∑ l, (F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
                ∑ l, |F.coefficient i₀ l| * (Real.exp 1 * Real.exp (P.referenceLog l z.re)) *
                  (K * P.rate l z.re * W) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)
            have hsum_eq : ∑ l, |F.coefficient i₀ l| *
                (Real.exp 1 * Real.exp (P.referenceLog l z.re)) * (K * P.rate l z.re * W) =
                  Real.exp 1 * K * W * ∑ l, |F.coefficient i₀ l| *
                    (Real.exp (P.referenceLog l z.re) * P.rate l z.re) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l _
              ring
            have hlead := hUd z.re hUz2
            have hdiff : D1.logarithm i₀ z - D0.logarithm i₀ z =
                (∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                (D1.background z i₀ - D0.background z i₀) := by
              rw [D1.dependency_identity z hz1 i₀ hfree, D0.dependency_identity z hz0 i₀ hfree]
              simp only [mul_sub, Finset.sum_sub_distrib]
              ring
            have hbg := hdifference sign j i₀ z hz
            have hΛhalf : 1 ≤ 2 * P.rate i₀ z.re := by
              have := (E0.first_bounds i₀ z.re hz.1).1
              have := (E0.positive i₀ z.re hz.1).1
              linarith
            rw [hdiff]
            calc ‖(∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                  (D1.background z i₀ - D0.background z i₀)‖
                ≤ ‖∑ l, (F.coefficient i₀ l : ℂ) *
                    (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ +
                  ‖D1.background z i₀ - D0.background z i₀‖ := norm_add_le _ _
              _ ≤ Real.exp 1 * K * W * (Kd * P.rate i₀ z.re) + W := by
                  refine add_le_add (hsum.trans ?_) hbg
                  rw [hsum_eq]
                  have : 0 ≤ Real.exp 1 * K * W := by positivity
                  exact mul_le_mul_of_nonneg_left hlead this
              _ ≤ (K + 2 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by
                  have hKW : 0 ≤ K * P.rate i₀ z.re * W := by positivity
                  nlinarith
      · refine ⟨K, hK, U, fun i hi => hU i (by omega)⟩
  obtain ⟨K, hK, U, hU⟩ := key m
  refine ⟨K * L + 1, by positivity, U, fun sign j l z hjl hz hUz => ?_⟩
  have h := hU l (by omega) sign j z hjl hz hUz
  have hΛ := (E0.positive l z.re hz.1).2
  calc _ ≤ K * P.rate l z.re * (L * |z.im| ^ q) := h
    _ = K * L * P.rate l z.re * |z.im| ^ q := by ring
    _ ≤ (K * L + 1) * P.rate l z.re * |z.im| ^ q := by gcongr; linarith

end Hilbert16.PackageProofs.BackgroundSensitivity
