import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogThresholds
/-!
# Triangular logarithm sensitivity by downward induction

Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

set_option linter.deprecated false in
theorem ulog_induction {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (hfreeLog : ∀ q, (A.test q).path.freeLog = (P1 q).freeLog)
    (hlog : ∀ q, (A.test q).path.referenceLog = (P1 q).referenceLog)
    {L : ℝ} (hL : 0 ≤ L)
    (hdifference : ∀ q sign (j l : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain →
      z ∈ ((G1 q).room sign j).domain → |z.im| ≤ 1 →
      ‖((G1 q).determination sign j).background z l -
        ((A.test q).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 3)
    {M : ℝ} (hM : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
      |deriv (fun v => (A.test q).path.referenceBackground v i) u| ≤ M)
    (q : ℕ) (u : ℝ)
    (herr0 : (A.test q).geometry.error.value u ≤ 1)
    (herr1 : (G1 q).error.value u ≤ 1)
    (hready : (ulog_threshold F M).Ready (A.test q).path u)
    (step : ℕ) (i : Fin m) (hi : m ≤ i.val + step)
    (sign : Bool) (j : Fin m) (z : ℂ) (hji : j ≤ i)
    (hz0 : z ∈ ((A.test q).geometry.room sign j).domain)
    (hz1 : z ∈ ((G1 q).room sign j).domain)
    (hv : |z.im| ≤ 1) (hzu : z.re = u) :
    ‖((G1 q).determination sign j).logarithm i z -
        ((A.test q).geometry.determination sign j).logarithm i z‖ ≤
      ulog_K F step * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := by
  induction step generalizing i sign j z with
  | zero =>
    have := i.isLt
    omega
  | succ step ih =>
    have hus : (A.test q).geometry.commonStart < z.re := by
      have h0 : ((A.test q).geometry.room sign j).start < z.re := hz0.1
      rwa [(A.test q).geometry.common_start] at h0
    have hPs : (A.test q).path.start < z.re := (A.test q).geometry.path_start.trans_lt hus
    have hstart_i : ((A.test q).geometry.room sign i).start < z.re := by
      have : ((A.test q).geometry.room sign i).start = (A.test q).geometry.commonStart :=
        (A.test q).geometry.common_start sign i
      rwa [this]
    have hrate_pos : 0 ≤ (A.test q).path.rate i z.re :=
      ((A.test q).geometry.rates_positive sign i z.re hstart_i).le
    have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
    by_cases hn : step + 1 ≤ m
    · set i₀ : Fin m := ⟨m - (step + 1), by omega⟩
      have hnode : ∀ i' : Fin m, m ≤ i'.val + (step + 1) → ¬ m ≤ i'.val + step → i' = i₀ :=
        fun i' h1 h2 => Fin.ext (by simp only [i₀]; omega)
      by_cases hin : m ≤ i.val + step
      · have hprev := ih i hin sign j z hji hz0 hz1 hv hzu
        have hgrow : ulog_K F step ≤ ulog_K F (step + 1) := ulog_K_mono F step
        calc ‖((G1 q).determination sign j).logarithm i z -
              ((A.test q).geometry.determination sign j).logarithm i z‖
            ≤ ulog_K F step * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := hprev
          _ ≤ ulog_K F (step + 1) * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hgrow hrate_pos) hW
      · have hi_eq : i = i₀ := hnode i hi hin
        rw [hi_eq] at hji ⊢
        by_cases hfree : i₀ ∈ Set.range F.freeNode
        · obtain ⟨free_idx, hl⟩ := hfree
          have hzD0 := (A.test q).geometry.domain_inside sign j hz0
          have hzD1 := (G1 q).domain_inside sign j hz1
          rw [← hl, ((G1 q).determination sign j).free_identity z hzD1 free_idx,
            ((A.test q).geometry.determination sign j).free_identity z hzD0 free_idx]
          simp only [hfreeLog q, sub_self, norm_zero]
          rw [hl]
          have hK := ulog_K_nonneg F (step + 1)
          have hstart_i₀ : ((A.test q).geometry.room sign i₀).start < z.re := by
            have : ((A.test q).geometry.room sign i₀).start = (A.test q).geometry.commonStart :=
              (A.test q).geometry.common_start sign i₀
            rwa [this]
          have hrate_i₀ : 0 ≤ (A.test q).path.rate i₀ z.re :=
            ((A.test q).geometry.rates_positive sign i₀ z.re hstart_i₀).le
          exact mul_nonneg (mul_nonneg hK hrate_i₀) hW
        · set D1 := (G1 q).determination sign j
          set D0 := (A.test q).geometry.determination sign j
          have hzD0 := (A.test q).geometry.domain_inside sign j hz0
          have hzD1 := (G1 q).domain_inside sign j hz1
          set W := L * |z.im| ^ 3
          have hterm : ∀ l, ‖(F.coefficient i₀ l : ℂ) *
              (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
                |F.coefficient i₀ l| * (Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re)) *
                  (ulog_K F step * (A.test q).path.rate l z.re * W) := by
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
              have hl : m ≤ l.val + step := by
                have : i₀.val < l.val := hil
                simp only [i₀] at this
                omega
              have hih := ih l hl sign j z hjl hz0 hz1 hv hzu
              have hR1 : (D1.logarithm l z).re ≤ (A.test q).path.referenceLog l z.re + 1 := by
                have hreal := (G1 q).angular_real sign j l z hjl hz1
                rw [← hlog q] at hreal
                have := (abs_le.mp hreal).2
                have herr1' : (G1 q).error.value z.re ≤ 1 := by rwa [hzu]
                linarith
              have hR0 : (D0.logarithm l z).re ≤ (A.test q).path.referenceLog l z.re + 1 := by
                have hreal := (A.test q).geometry.angular_real sign j l z hjl hz0
                have := (abs_le.mp hreal).2
                have herr0' : (A.test q).geometry.error.value z.re ≤ 1 := by rwa [hzu]
                linarith
              calc ‖Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z)‖
                  ≤ Real.exp ((A.test q).path.referenceLog l z.re + 1) *
                      ‖D1.logarithm l z - D0.logarithm l z‖ :=
                    ulog_norm_exp_sub_exp_le hR1 hR0
                _ ≤ Real.exp ((A.test q).path.referenceLog l z.re + 1) * (ulog_K F step * (A.test q).path.rate l z.re * W) := by
                    gcongr
                _ = Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re) *
                      (ulog_K F step * (A.test q).path.rate l z.re * W) := by
                    rw [Real.exp_add]
                    ring
          have hsum : ‖∑ l, (F.coefficient i₀ l : ℂ) *
              (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
              ∑ l, |F.coefficient i₀ l| * (Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re)) *
                (ulog_K F step * (A.test q).path.rate l z.re * W) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)
          have hsum_eq : ∑ l, |F.coefficient i₀ l| *
              (Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re)) * (ulog_K F step * (A.test q).path.rate l z.re * W) =
                Real.exp 1 * ulog_K F step * W * ∑ l, |F.coefficient i₀ l| *
                  (Real.exp ((A.test q).path.referenceLog l z.re) * (A.test q).path.rate l z.re) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
          have hus_u : (A.test q).geometry.commonStart < u := by rwa [hzu] at hus
          have hPs_u : (A.test q).path.start < u := by rwa [hzu] at hPs
          have hready_speed := ulog_ready_lead_speed hready hfree
          have hready_gap := ulog_ready_gap hready hfree
          have hlead_u := ulog_leading_derivative (A.test q).geometry (hM q) hfree hus_u hPs_u hready_speed hready_gap
          have hlead : ∑ l, |F.coefficient i₀ l| * (Real.exp ((A.test q).path.referenceLog l z.re) * (A.test q).path.rate l z.re) ≤
              ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re := by
            rw [hzu]
            have hKd_eq : ulog_Kd F i₀ = 4 * (∑ l, |F.coefficient i₀ l|) / (F.coefficient i₀ (Classical.choose (F.leading i₀ hfree))) := by
              unfold ulog_Kd
              rw [dif_neg hfree]
            rwa [hKd_eq]
          have hdiff : D1.logarithm i₀ z - D0.logarithm i₀ z =
              (∑ l, (F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
              (D1.background z i₀ - D0.background z i₀) := by
            rw [D1.dependency_identity z hzD1 i₀ hfree, D0.dependency_identity z hzD0 i₀ hfree]
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
          have hbg := hdifference q sign j i₀ z hz0 hz1 hv
          have hrate1 : 1 ≤ (A.test q).path.rate i₀ z.re := by
            have := ulog_ready_rate hready i₀
            rwa [hzu]
          rw [hdiff]
          have hK_step : ulog_K F (step + 1) = ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀ := by
            change (if hn : step + 1 ≤ m then
                if ⟨m - (step + 1), by omega⟩ ∈ Set.range F.freeNode then
                  ulog_K F step
                else
                  ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F ⟨m - (step + 1), by omega⟩
              else
                ulog_K F step) = _
            rw [dif_pos hn, if_neg hfree]
          rw [hK_step]
          calc ‖(∑ l, (F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                (D1.background z i₀ - D0.background z i₀)‖
              ≤ ‖∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ +
                ‖D1.background z i₀ - D0.background z i₀‖ := norm_add_le _ _
            _ ≤ Real.exp 1 * ulog_K F step * W * (ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re) + W := by
                refine add_le_add (hsum.trans ?_) hbg
                rw [hsum_eq]
                have : 0 ≤ Real.exp 1 * ulog_K F step * W := by
                  have := ulog_K_nonneg F step
                  positivity
                exact mul_le_mul_of_nonneg_left hlead this
            _ ≤ (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * (A.test q).path.rate i₀ z.re * W := by
                have h1 : Real.exp 1 * ulog_K F step * W * (ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re) =
                    (Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) := by ring
                have h2 : W ≤ (A.test q).path.rate i₀ z.re * W := by
                  simpa using mul_le_mul_of_nonneg_right hrate1 hW
                have h3 : Real.exp 1 * ulog_K F step * W * (ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re) + W ≤
                    (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W) := by
                  rw [h1]
                  calc (Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) + W
                      ≤ (Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) +
                          (A.test q).path.rate i₀ z.re * W := by linarith
                    _ = (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W) := by ring
                have h4 : (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W) ≤
                    (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * (A.test q).path.rate i₀ z.re * W := by
                  have hcoeff : Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1 ≤
                      ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀ := by
                    have := ulog_K_nonneg F step
                    linarith
                  calc (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W)
                      ≤ (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) :=
                        mul_le_mul_of_nonneg_right hcoeff
                          (mul_nonneg (zero_le_one.trans hrate1) hW)
                    _ = (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * (A.test q).path.rate i₀ z.re * W := by ring
                exact h3.trans h4
    · have hin : m ≤ i.val + step := by omega
      have hprev := ih i hin sign j z hji hz0 hz1 hv hzu
      have hgrow : ulog_K F step ≤ ulog_K F (step + 1) := ulog_K_mono F step
      calc ‖((G1 q).determination sign j).logarithm i z -
            ((A.test q).geometry.determination sign j).logarithm i z‖
          ≤ ulog_K F step * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := hprev
        _ ≤ ulog_K F (step + 1) * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hgrow hrate_pos) hW

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
