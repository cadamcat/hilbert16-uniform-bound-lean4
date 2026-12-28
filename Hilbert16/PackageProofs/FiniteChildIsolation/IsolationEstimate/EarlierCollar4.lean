import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar2
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar3
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_log_sensitivity {P1 : FreePath F}
    (G0 : AngularGeometry P) (G1 : AngularGeometry P1)
    (hfreeLog : P.freeLog = P1.freeLog) (hlog : P.referenceLog = P1.referenceLog)
    {L : ℝ} (hL : 0 ≤ L)
    (hdifference : ∀ sign j l z, z ∈ (G0.room sign j).domain → z ∈ (G1.room sign j).domain →
      |z.im| ≤ 1 → ‖(G1.determination sign j).background z l -
        (G0.determination sign j).background z l‖ ≤ L * |z.im| ^ 3)
    {M : ℝ} (hM : ∀ i u, G0.commonStart < u →
      |deriv (fun v => P.referenceBackground v i) u| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ, ∀ sign j l z, j ≤ l →
      z ∈ (G0.room sign j).domain → z ∈ (G1.room sign j).domain → |z.im| ≤ 1 → U ≤ z.re →
      ‖(G1.determination sign j).logarithm l z -
        (G0.determination sign j).logarithm l z‖ ≤
        C * P.rate l z.re * |z.im| ^ 3 := by
  have herr_ev : ∀ᶠ u in atTop, G0.error.value u ≤ 1 ∧ G1.error.value u ≤ 1 := by
    filter_upwards [G0.error.tends_zero.eventually (Iio_mem_nhds one_pos),
      G1.error.tends_zero.eventually (Iio_mem_nhds one_pos)] with u h0 h1
    exact ⟨h0.le, h1.le⟩
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp herr_ev
  have hrate_ev : ∀ᶠ u in atTop, ∀ i, 1 ≤ P.rate i u := by
    rw [eventually_all]
    intro i
    exact (G0.rate_diverges i).eventually_ge_atTop 1
  obtain ⟨Ur, hUr⟩ := eventually_atTop.mp hrate_ev
  have key : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ U : ℝ, ∀ i : Fin m, m ≤ i.val + n →
      ∀ sign j z, j ≤ i → z ∈ (G0.room sign j).domain → z ∈ (G1.room sign j).domain →
        |z.im| ≤ 1 → U ≤ z.re →
        ‖(G1.determination sign j).logarithm i z - (G0.determination sign j).logarithm i z‖ ≤
          K * P.rate i z.re * (L * |z.im| ^ 3) := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, le_rfl, 0, fun i hi _ _ _ _ _ _ _ _ => by
        have := i.isLt
        omega⟩
    | succ n ih =>
      obtain ⟨K, hK, U, hU⟩ := ih
      by_cases hn : n + 1 ≤ m
      · set i₀ : Fin m := ⟨m - (n + 1), by omega⟩
        have hnode : ∀ i : Fin m, m ≤ i.val + (n + 1) → ¬ m ≤ i.val + n → i = i₀ :=
          fun i h1 h2 => Fin.ext (by simp only [i₀]; omega)
        by_cases hfree : i₀ ∈ Set.range F.freeNode
        · refine ⟨K, hK, max U (max Ue Ur), fun i hi sign j z hji hz0 hz1 hv hUz => ?_⟩
          have hUzU : U ≤ z.re := le_trans (le_max_left _ _) hUz
          by_cases hin : m ≤ i.val + n
          · exact hU i hin sign j z hji hz0 hz1 hv hUzU
          · obtain rfl := hnode i hi hin
            obtain ⟨l, hl⟩ := hfree
            have hzD0 := G0.domain_inside sign j hz0
            have hzD1 := G1.domain_inside sign j hz1
            rw [← hl, (G1.determination sign j).free_identity z hzD1 l,
              (G0.determination sign j).free_identity z hzD0 l]
            simp only [hfreeLog, sub_self, norm_zero]
            have hstart : (G0.room sign i₀).start < z.re := by
              have h0 : (G0.room sign j).start < z.re := hz0.1
              rwa [G0.common_start] at h0 ⊢
            have hrate := (G0.rates_positive sign i₀ z.re hstart).le
            rw [← hl] at hrate
            have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
            exact mul_nonneg (mul_nonneg hK hrate) hW
        · obtain ⟨Kd, hKd, hev⟩ := ec_leading_derivative G0 hM hfree
          obtain ⟨Ud, hUd⟩ := eventually_atTop.mp hev
          refine ⟨K + 1 + Real.exp 1 * K * Kd, by positivity, max (max (max U Ud) Ue) Ur,
            fun i hi sign j z hji hz0 hz1 hv hUz => ?_⟩
          have hUzU : U ≤ z.re :=
            le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hUz))
          have hUzD : Ud ≤ z.re :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hUz))
          have hUzE : Ue ≤ z.re :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hUz)
          have hUzR : Ur ≤ z.re := le_trans (le_max_right _ _) hUz
          by_cases hin : m ≤ i.val + n
          · have hprev := hU i hin sign j z hji hz0 hz1 hv hUzU
            have hstart : (G0.room sign i).start < z.re := by
              have h0 : (G0.room sign j).start < z.re := hz0.1
              rwa [G0.common_start] at h0 ⊢
            have hrate := (G0.rates_positive sign i z.re hstart).le
            have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
            calc ‖(G1.determination sign j).logarithm i z -
                  (G0.determination sign j).logarithm i z‖
                ≤ K * P.rate i z.re * (L * |z.im| ^ 3) := hprev
              _ ≤ (K + 1 + Real.exp 1 * K * Kd) * P.rate i z.re * (L * |z.im| ^ 3) := by
                have hgrow : K ≤ K + 1 + Real.exp 1 * K * Kd := by
                  have : (0 : ℝ) ≤ 1 + Real.exp 1 * K * Kd := by positivity
                  linarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hgrow hrate) hW
          · obtain rfl := hnode i hi hin
            set D1 := G1.determination sign j
            set D0 := G0.determination sign j
            have hzD0 := G0.domain_inside sign j hz0
            have hzD1 := G1.domain_inside sign j hz1
            set W := L * |z.im| ^ 3
            have hW : 0 ≤ W := by positivity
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
                  simp only [i₀] at this
                  omega
                have hih := hU l hl sign j z hjl hz0 hz1 hv hUzU
                have hR1 : (D1.logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
                  have hreal := G1.angular_real sign j l z hjl hz1
                  rw [← hlog] at hreal
                  have herr := (hUe z.re hUzE).2
                  have := (abs_le.mp hreal).2
                  linarith
                have hR0 : (D0.logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
                  have hreal := G0.angular_real sign j l z hjl hz0
                  have herr := (hUe z.re hUzE).1
                  have := (abs_le.mp hreal).2
                  linarith
                calc ‖Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z)‖
                    ≤ Real.exp (P.referenceLog l z.re + 1) *
                        ‖D1.logarithm l z - D0.logarithm l z‖ :=
                      ec_norm_exp_sub_exp_le hR1 hR0
                  _ ≤ Real.exp (P.referenceLog l z.re + 1) * (K * P.rate l z.re * W) := by
                      gcongr
                  _ = Real.exp 1 * Real.exp (P.referenceLog l z.re) *
                        (K * P.rate l z.re * W) := by
                      rw [Real.exp_add]
                      ring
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
              refine Finset.sum_congr rfl fun l _ => ?_
              ring
            have hlead := hUd z.re hUzD
            have hdiff : D1.logarithm i₀ z - D0.logarithm i₀ z =
                (∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                (D1.background z i₀ - D0.background z i₀) := by
              rw [D1.dependency_identity z hzD1 i₀ hfree, D0.dependency_identity z hzD0 i₀ hfree]
              simp only [mul_sub, Finset.sum_sub_distrib]
              ring
            have hbg := hdifference sign j i₀ z hz0 hz1 hv
            have hrate1 : 1 ≤ P.rate i₀ z.re := hUr z.re hUzR i₀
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
              _ ≤ (K + 1 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by
                  have h1 : Real.exp 1 * K * W * (Kd * P.rate i₀ z.re) =
                      (Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) := by ring
                  have h2 : W ≤ P.rate i₀ z.re * W := by
                    simpa using mul_le_mul_of_nonneg_right hrate1 hW
                  have h3 : Real.exp 1 * K * W * (Kd * P.rate i₀ z.re) + W ≤
                      (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W) := by
                    rw [h1]
                    calc (Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) + W
                        ≤ (Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) +
                            P.rate i₀ z.re * W := by linarith
                      _ = (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W) := by ring
                  have h4 : (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W) ≤
                      (K + 1 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by
                    have hcoeff : Real.exp 1 * K * Kd + 1 ≤
                        K + 1 + Real.exp 1 * K * Kd := by linarith
                    calc (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W)
                        ≤ (K + 1 + Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) :=
                          mul_le_mul_of_nonneg_right hcoeff
                            (mul_nonneg (zero_le_one.trans hrate1) hW)
                      _ = (K + 1 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by ring
                  exact h3.trans h4
      · refine ⟨K, hK, U, fun i hi => hU i (by omega)⟩
  obtain ⟨K, hK, U, hU⟩ := key m
  refine ⟨K * L + 1, by linarith [mul_nonneg hK hL], U,
    fun sign j l z hjl hz0 hz1 hv hUz => ?_⟩
  have h := hU l (by have := l.isLt; omega) sign j z hjl hz0 hz1 hv hUz
  have hstart : (G0.room sign l).start < z.re := by
    have h0 : (G0.room sign j).start < z.re := hz0.1
    rwa [G0.common_start] at h0 ⊢
  have hrate := (G0.rates_positive sign l z.re hstart).le
  calc ‖(G1.determination sign j).logarithm l z - (G0.determination sign j).logarithm l z‖
      ≤ K * P.rate l z.re * (L * |z.im| ^ 3) := h
    _ = K * L * P.rate l z.re * |z.im| ^ 3 := by ring
    _ ≤ (K * L + 1) * P.rate l z.re * |z.im| ^ 3 := by
        have hnn : 0 ≤ P.rate l z.re * |z.im| ^ 3 := mul_nonneg hrate (by positivity)
        have hcoeff : K * L ≤ K * L + 1 := by linarith
        calc K * L * P.rate l z.re * |z.im| ^ 3
            = (K * L) * (P.rate l z.re * |z.im| ^ 3) := by ring
          _ ≤ (K * L + 1) * (P.rate l z.re * |z.im| ^ 3) :=
              mul_le_mul_of_nonneg_right hcoeff hnn
          _ = (K * L + 1) * P.rate l z.re * |z.im| ^ 3 := by ring

theorem ec_poly_exp_neg_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => t * (1 + Real.log t) ^ N * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 ≤ Real.log t := Real.log_nonneg ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hpos : (0 : ℝ) ≤ 1 + Real.log t := by
      have : 0 ≤ Real.log t := Real.log_nonneg ht
      linarith
    have hle : 1 + Real.log t ≤ t := by linarith
    have hpow : (1 + Real.log t) ^ N ≤ t ^ N := pow_le_pow_left₀ hpos hle N
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc t * (1 + Real.log t) ^ N * Real.exp (-t)
        = t * ((1 + Real.log t) ^ N * Real.exp (-t)) := by ring
      _ ≤ t * (t ^ N * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) (by linarith)
      _ = t ^ (N + 1) * Real.exp (-t) := by rw [← mul_assoc, pow_succ']

theorem ec_log_poly_over_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => (1 + Real.log t) ^ N / t) atTop (𝓝 0) := by
  have haux : Tendsto (fun s : ℝ => (1 + s) ^ N * Real.exp (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℝ => (2 : ℝ) ^ N * (s ^ N * Real.exp (-s))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul ((2 : ℝ) ^ N)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have h1 : 1 + s ≤ 2 * s := by linarith
      have hpow : (1 + s) ^ N ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      calc (1 + s) ^ N * Real.exp (-s)
          ≤ (2 * s) ^ N * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ N * (s ^ N * Real.exp (-s)) := by rw [mul_pow]; ring
  have hcomp := haux.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Function.comp_apply, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
