import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallExtract
import Hilbert16.AdditiveA.Pending.PrefixBallInfiniteInner
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Prefix values of a primary inner clock before its leading node on small balls
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Holomorphy on small balls and a bound by `M exp (c s)` on them, in the shape of the conclusion
of `additivePrefix_ball_infinite`, for a function `f` and balls centred at points of `Dom`. -/
def PrefixBallGood (G : PrimitiveFlagMap model D) (ρ : ℝ) (j : ℕ)
    (Dom : Set (ComplexSpace (n + k))) (f : ComplexSpace (n + k) → ℂ) : Prop :=
  ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
    ∀ x₀ ∈ Dom, complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) ρ →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
      (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
      AnalyticOnNhd ℂ f (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖f x‖ ≤ M * Real.exp (c * s)

/-- A smaller constant and a larger radius give a smaller ball radius. -/
private theorem prefixRadius_le {C C' ε ε' c c' W s : ℝ} (hC' : 0 < C') (hCC : C' ≤ C)
    (hW : 0 < W) (hs : 0 ≤ s) (hε : 0 < ε) (hεε : ε ≤ ε') (hcc : c' ≤ c) :
    ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1) ≤
      ε' * Real.exp (-(c' * s)) / (C' * W) ^ (m + 1) := by
  have hε' : 0 ≤ ε' := hε.le.trans hεε
  have hcs : c' * s ≤ c * s := mul_le_mul_of_nonneg_right hcc hs
  have hexp : Real.exp (-(c * s)) ≤ Real.exp (-(c' * s)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hnum : ε * Real.exp (-(c * s)) ≤ ε' * Real.exp (-(c' * s)) :=
    mul_le_mul hεε hexp (Real.exp_pos _).le hε'
  have hden : (C' * W) ^ (m + 1) ≤ (C * W) ^ (m + 1) :=
    pow_le_pow_left₀ (mul_pos hC' hW).le (mul_le_mul_of_nonneg_right hCC hW.le) _
  have hpos : 0 < (C' * W) ^ (m + 1) := pow_pos (mul_pos hC' hW) _
  have hnn : 0 ≤ ε' * Real.exp (-(c' * s)) := mul_nonneg hε' (Real.exp_pos _).le
  calc ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1)
      ≤ ε' * Real.exp (-(c' * s)) / (C * W) ^ (m + 1) :=
        div_le_div_of_nonneg_right hnum (pow_nonneg (mul_nonneg (hC'.le.trans hCC) hW.le) _)
    _ ≤ ε' * Real.exp (-(c' * s)) / (C' * W) ^ (m + 1) :=
        div_le_div_of_nonneg_left hnn hpos hden

private theorem prefixBallGood_add {G : PrimitiveFlagMap model D} {ρ : ℝ} {j : ℕ}
    {Dom : Set (ComplexSpace (n + k))} {f g : ComplexSpace (n + k) → ℂ}
    (hf : PrefixBallGood G ρ j Dom f) (hg : PrefixBallGood G ρ j Dom g) :
    PrefixBallGood G ρ j Dom (fun x => f x + g x) := by
  obtain ⟨C₁, ε₁, M₁, c₁, hC₁, hε₁, hM₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, ε₂, M₂, c₂, hC₂, hε₂, hM₂, hc₂, h₂⟩ := hg
  refine ⟨max C₁ C₂, min ε₁ ε₂, M₁ + M₂, max c₁ c₂, le_max_of_le_left hC₁,
    lt_min hε₁ hε₂, add_nonneg hM₁ hM₂, le_max_of_le_left hc₁, ?_⟩
  intro W s hW hs x₀ hx₀ hball hWs hss
  obtain ⟨hA₁, hB₁⟩ := h₁ W s hW hs x₀ hx₀ hball hWs hss
  obtain ⟨hA₂, hB₂⟩ := h₂ W s hW hs x₀ hx₀ hball hWs hss
  have hWpos : 0 < W := by linarith
  have hsub₁ : Metric.ball x₀ (min ε₁ ε₂ * Real.exp (-(max c₁ c₂ * s)) / (max C₁ C₂ * W) ^ (m + 1))
      ⊆ Metric.ball x₀ (ε₁ * Real.exp (-(c₁ * s)) / (C₁ * W) ^ (m + 1)) :=
    Metric.ball_subset_ball (prefixRadius_le (by linarith) (le_max_left _ _) hWpos hs
      (lt_min hε₁ hε₂) (min_le_left _ _) (le_max_left _ _))
  have hsub₂ : Metric.ball x₀ (min ε₁ ε₂ * Real.exp (-(max c₁ c₂ * s)) / (max C₁ C₂ * W) ^ (m + 1))
      ⊆ Metric.ball x₀ (ε₂ * Real.exp (-(c₂ * s)) / (C₂ * W) ^ (m + 1)) :=
    Metric.ball_subset_ball (prefixRadius_le (by linarith) (le_max_right _ _) hWpos hs
      (lt_min hε₁ hε₂) (min_le_right _ _) (le_max_right _ _))
  refine ⟨(hA₁.mono hsub₁).add (hA₂.mono hsub₂), fun x hx => ?_⟩
  have hx₁ := hB₁ x (hsub₁ hx)
  have hx₂ := hB₂ x (hsub₂ hx)
  have e₁ : M₁ * Real.exp (c₁ * s) ≤ M₁ * Real.exp (max c₁ c₂ * s) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) hM₁
  have e₂ : M₂ * Real.exp (c₂ * s) ≤ M₂ * Real.exp (max c₁ c₂ * s) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)) hM₂
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ M₁ * Real.exp (c₁ * s) + M₂ * Real.exp (c₂ * s) := add_le_add hx₁ hx₂
    _ ≤ M₁ * Real.exp (max c₁ c₂ * s) + M₂ * Real.exp (max c₁ c₂ * s) := add_le_add e₁ e₂
    _ = (M₁ + M₂) * Real.exp (max c₁ c₂ * s) := by ring

private theorem prefixBallGood_mul {G : PrimitiveFlagMap model D} {ρ : ℝ} {j : ℕ}
    {Dom : Set (ComplexSpace (n + k))} {f g : ComplexSpace (n + k) → ℂ}
    (hf : PrefixBallGood G ρ j Dom f) (hg : PrefixBallGood G ρ j Dom g) :
    PrefixBallGood G ρ j Dom (fun x => f x * g x) := by
  obtain ⟨C₁, ε₁, M₁, c₁, hC₁, hε₁, hM₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, ε₂, M₂, c₂, hC₂, hε₂, hM₂, hc₂, h₂⟩ := hg
  refine ⟨max C₁ C₂, min ε₁ ε₂, M₁ * M₂, c₁ + c₂, le_max_of_le_left hC₁,
    lt_min hε₁ hε₂, mul_nonneg hM₁ hM₂, add_nonneg hc₁ hc₂, ?_⟩
  intro W s hW hs x₀ hx₀ hball hWs hss
  obtain ⟨hA₁, hB₁⟩ := h₁ W s hW hs x₀ hx₀ hball hWs hss
  obtain ⟨hA₂, hB₂⟩ := h₂ W s hW hs x₀ hx₀ hball hWs hss
  have hWpos : 0 < W := by linarith
  have hsub₁ : Metric.ball x₀ (min ε₁ ε₂ * Real.exp (-((c₁ + c₂) * s)) / (max C₁ C₂ * W) ^ (m + 1))
      ⊆ Metric.ball x₀ (ε₁ * Real.exp (-(c₁ * s)) / (C₁ * W) ^ (m + 1)) :=
    Metric.ball_subset_ball (prefixRadius_le (by linarith) (le_max_left _ _) hWpos hs
      (lt_min hε₁ hε₂) (min_le_left _ _) (by linarith))
  have hsub₂ : Metric.ball x₀ (min ε₁ ε₂ * Real.exp (-((c₁ + c₂) * s)) / (max C₁ C₂ * W) ^ (m + 1))
      ⊆ Metric.ball x₀ (ε₂ * Real.exp (-(c₂ * s)) / (C₂ * W) ^ (m + 1)) :=
    Metric.ball_subset_ball (prefixRadius_le (by linarith) (le_max_right _ _) hWpos hs
      (lt_min hε₁ hε₂) (min_le_right _ _) (by linarith))
  refine ⟨(hA₁.mono hsub₁).mul (hA₂.mono hsub₂), fun x hx => ?_⟩
  have hx₁ := hB₁ x (hsub₁ hx)
  have hx₂ := hB₂ x (hsub₂ hx)
  have hexp : Real.exp ((c₁ + c₂) * s) = Real.exp (c₁ * s) * Real.exp (c₂ * s) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ (M₁ * Real.exp (c₁ * s)) * (M₂ * Real.exp (c₂ * s)) :=
        mul_le_mul hx₁ hx₂ (norm_nonneg _) (mul_nonneg hM₁ (Real.exp_pos _).le)
    _ = M₁ * M₂ * Real.exp ((c₁ + c₂) * s) := by rw [hexp]; ring

private theorem prefixBallGood_zero (G : PrimitiveFlagMap model D) (ρ : ℝ) (j : ℕ)
    (Dom : Set (ComplexSpace (n + k))) : PrefixBallGood G ρ j Dom (fun _ => 0) :=
  ⟨1, 1, 0, 0, le_rfl, one_pos, le_rfl, le_rfl, fun _ _ _ _ _ _ _ _ _ =>
    ⟨analyticOnNhd_const, fun x _ => by simp⟩⟩

private theorem prefixBallGood_sum {ι : Type*} (G : PrimitiveFlagMap model D) (ρ : ℝ) (j : ℕ)
    (Dom : Set (ComplexSpace (n + k))) (S : Finset ι) (fam : ι → ComplexSpace (n + k) → ℂ) :
    (∀ i ∈ S, PrefixBallGood G ρ j Dom (fam i)) →
      PrefixBallGood G ρ j Dom (fun x => ∑ i ∈ S, fam i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using prefixBallGood_zero G ρ j Dom
  | @insert i S hi ih =>
    intro h
    have h1 := h i (Finset.mem_insert_self i S)
    have h2 := ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi')
    have e : (fun x => ∑ i' ∈ insert i S, fam i' x) = fun x => fam i x + ∑ i' ∈ S, fam i' x := by
      funext x
      rw [Finset.sum_insert hi]
    rw [e]
    exact prefixBallGood_add h1 h2

/-- The shift factor `exp (-∑ ν_l Z_l)` of the nodes from `j` on is bounded by
`exp (∑ |ν_l| (s + 1))` when the real parts of the scales from `j` on are bounded by `s` at one
point and move by at most one. -/
private theorem norm_flagShiftFrom_le (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    (x₀ x : ComplexSpace (n + k)) {s : ℝ} (hs : 0 ≤ s)
    (hre : ∀ l : Fin m, j ≤ l.val → |(flagScales E x₀ l).re| ≤ s)
    (hmot : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ 1) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp (∑ l : Fin m, |ν l| * (s + 1)) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : j ≤ l.val
  · have hZ : |(flagScales E x l).re| ≤ s + 1 := by
      have h1 := hre l hl
      have e : (flagScales E x l).re =
          (flagScales E x₀ l).re + (flagScales E x l - flagScales E x₀ l).re := by
        rw [Complex.sub_re]; ring
      have h2 : |(flagScales E x l).re| ≤
          |(flagScales E x₀ l).re| + |(flagScales E x l - flagScales E x₀ l).re| := by
        rw [e]; exact abs_add_le _ _
      have h3 : |(flagScales E x l - flagScales E x₀ l).re| ≤
          ‖flagScales E x l - flagScales E x₀ l‖ := Complex.abs_re_le_norm _
      linarith [hmot l hl]
    rw [if_pos hl, Complex.re_ofReal_mul]
    calc -(ν l * (flagScales E x l).re) ≤ |ν l * (flagScales E x l).re| := neg_le_abs _
      _ = |ν l| * |(flagScales E x l).re| := abs_mul _ _
      _ ≤ |ν l| * (s + 1) := mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
  · rw [if_neg hl, Complex.zero_re, neg_zero]
    exact mul_nonneg (abs_nonneg _) (by linarith)

/-- The germ of the prefix value in the ordinary part is holomorphic on the ordinary domain. -/
private theorem analyticOn_largePrefactorOrd (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) :
    AnalyticOnNhd ℂ (largePrefactorOrd hmodel X G r0 n' π γ δ) (additiveGeomOrdDomain X G) := by
  intro w hw
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have hbg (u : Fin m) : AnalyticAt ℂ (fun z => E.background z u) w :=
    E.background_analytic u _ hE
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) * (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          E.background z (primaryLead (G.primary r0))))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have h3 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.2.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have hchoice (uLead : Fin m) (o : Option (Fin m)) :
      AnalyticAt ℂ (fun z => logChoiceOrd E uLead z o) w := by
    cases o with
    | none => exact analyticAt_const
    | some v =>
        by_cases hv : F.coefficient uLead v ≠ 0
        · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
              fun z : ComplexSpace n => (F.coefficient uLead v : ℂ) * Complex.exp (E.background z v) := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_left hv
          rw [heq]
          exact analyticAt_const.mul ((hbg v).cexp)
        · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
              fun _ : ComplexSpace n => 0 := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_right hv
          rw [heq]
          exact analyticAt_const
  have hp1 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.1, logChoiceOrd E (primaryLead (G.primary r0)) z (γ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (γ t)
  have hp2 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.2, logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (δ t)
  exact (((h1.mul h2).mul h3).mul hp1).mul hp2

/-- The infinite-anchor inner function of a primary inner clock is holomorphic on the wide room
with inner clock in the inner room of the charge data. -/
private theorem analyticOn_additiveInfiniteInner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    AnalyticOnNhd ℂ (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
        y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign} := by
  intro y hy
  unfold additiveInfiniteInner
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1.1
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy.1.1
      (lt_trans hy.1.2.1 (by norm_num)) (lt_trans hy.1.2.2.1 (by norm_num)))
  have htail : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2))) y := by
    apply analyticAt_pi_iff.mpr
    intro idx
    fin_cases idx
    · exact (analyticAt_pi_iff.mp hargs) 2
    · exact (analyticAt_pi_iff.mp hargs) 3
    · exact (analyticAt_pi_iff.mp hargs) 4
  have htail_ball :
      chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) ∈ Metric.ball 0 X.radius := by
    have hb5 := hy.1.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hb5 ⊢
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_ |>.trans_lt hb5
    intro idx
    fin_cases idx
    · exact norm_le_pi_norm _ 2
    · exact norm_le_pi_norm _ 3
    · exact norm_le_pi_norm _ 4
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hq_snd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
    analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy.1).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ =>
      Finset.analyticAt_fun_sum _ fun κ0 _ =>
        Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hinf := X.infinite_analytic word sign n' π jQ ![κ0, κ1]
    (y.2.1, chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)),
      chartBoundedOrd G y.2.2) ⟨hy.2, htail_ball, hroom_y⟩
  exact ((((analyticAt_comp_of (hq_snd.prod (htail.prod hbnd)) hinf).mul
    (((analyticAt_pi_iff.mp hargs) 0).pow κ0)).mul
    (((analyticAt_pi_iff.mp hargs) 1).pow κ1)).mul
    ((analyticAt_invClockQ hmodel X G hy.1).pow jQ))

/-- The inner room of threshold `t + 1/2` and angle `3/4 a` lies in the inner room of threshold `t`
and angle `a`. -/
private theorem additiveInnerRoom_three_quarters_subset (X : AdditiveChargeData K model)
    (sign : Bool) :
    additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign ⊆
      additiveInnerRoom X.threshold X.angle sign := by
  rintro q ⟨h1, h2⟩
  have ha := X.angle_positive
  have hre : 0 < q.re := by linarith [X.threshold_large]
  refine ⟨by linarith, ?_⟩
  split_ifs at h2 ⊢
  · nlinarith
  · nlinarith

/-- A disc of radius `1/2` about a point of the margin inner room lies in the inner room of
threshold `t + 1/2` and angle `3/4 a`. -/
private theorem ball_half_subset_threeQuarter (X : AdditiveChargeData K model) (sign : Bool)
    {q₀ : ℂ} (hq₀ : q₀ ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign) :
    Metric.ball q₀ (1 / 2) ⊆ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign := by
  intro q hq
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have hre_n : |(q - q₀).re| ≤ ‖q - q₀‖ := Complex.abs_re_le_norm _
  have him_n : |(q - q₀).im| ≤ ‖q - q₀‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_re] at hre_n
  rw [Complex.sub_im] at him_n
  have hre : |q.re - q₀.re| < 1 / 2 := lt_of_le_of_lt hre_n hq
  have him : |q.im - q₀.im| < 1 / 2 := lt_of_le_of_lt him_n hq
  obtain ⟨hr1, _⟩ := abs_lt.mp hre
  obtain ⟨hi1, hi2⟩ := abs_lt.mp him
  have ha := X.angle_positive
  have hM1 : X.threshold + 1 ≤ additiveInnerMargin X := le_max_left _ _
  have hM2 : 4 / X.angle + 2 ≤ additiveInnerMargin X := le_max_right _ _
  obtain ⟨hq₀re, hq₀im⟩ := hq₀
  have hq₀re' : 4 / X.angle + 2 < q₀.re := lt_of_le_of_lt hM2 hq₀re
  have h4 : X.angle * (4 / X.angle) = 4 := by field_simp
  have hre₀ : 4 + 2 * X.angle ≤ X.angle * q₀.re := by
    nlinarith [mul_le_mul_of_nonneg_left hq₀re'.le ha.le]
  have ht : X.threshold + 1 / 2 < q.re := by linarith
  refine ⟨ht, ?_⟩
  have k1 : X.angle * (-(1 / 2)) < X.angle * (q.re - q₀.re) :=
    mul_lt_mul_of_pos_left hr1 ha
  split_ifs at hq₀im ⊢ with hs
  · nlinarith
  · nlinarith

/-- The coefficients of a primary combination vanish below its leading index. -/
private theorem coeff_eq_zero_of_lt_primaryLead {P : PrimaryCombination D} (u : Fin m)
    (hu : u < primaryLead P) : P.coefficient u = 0 :=
  (Classical.choose_spec P.positive_leading).2 u hu

/-- The real and imaginary parts of the chart clock of a primary inner clock move by a bounded
multiple of the ordinary and free motions from node `j` on. -/
private theorem exists_chartClock0Val_motion (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (j : ℕ)
    (hjl : j ≤ (primaryLead (G.primary r0)).val) :
    ∃ Lg : ℝ, 0 ≤ Lg ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖chartClock0Val G x - chartClock0Val G x₀‖ ≤
        Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
          else 0) := by
  have hρ := additiveOrdRadius_pos X G
  have hana : AnalyticOnNhd ℂ (chartClock0Ord G)
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) := fun w hw =>
    analyticAt_chartClock0Ord G (ball_four_additiveOrdRadius_subset X G hw).1.1.1.1.2
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_on_double_ball_local hρ hana
  set S : ℝ := ∑ u : Fin m, |(G.primary r0).coefficient u| with hS_def
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => abs_nonneg _
  refine ⟨S + L, add_nonneg hS0 hL0, fun x₀ x hx₀ hx => ?_⟩
  have hx₀' : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx₀
  have hx' : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx
  have hsplit : chartClock0Val G x - chartClock0Val G x₀ =
      ∑ u : Fin m, ((G.primary r0).coefficient u : ℂ) *
        (flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u) +
      (chartClock0Ord G (complexOrdinaryPart x) - chartClock0Ord G (complexOrdinaryPart x₀)) := by
    rw [chartClock0Val_eq_sum G x, chartClock0Val_eq_sum G x₀, hc]
    simp only [clockCoefficients_local, mul_sub, Finset.sum_sub_distrib]
    ring
  have hterm : ∀ u : Fin m,
      ‖((G.primary r0).coefficient u : ℂ) *
        (flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u)‖ ≤
        S * (if j ≤ u.val then
          ‖flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u‖
        else 0) := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu : (G.primary r0).coefficient u = 0
    · rw [hu, abs_zero, zero_mul]
      apply mul_nonneg hS0
      split_ifs <;> positivity
    · have hle : (primaryLead (G.primary r0)).val ≤ u.val := by
        by_contra hlt
        apply hu
        apply coeff_eq_zero_of_lt_primaryLead
        exact Fin.lt_def.mpr (not_le.mp hlt)
      rw [if_pos (le_trans hjl hle)]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun v : Fin m => |(G.primary r0).coefficient v|)
          (fun v _ => abs_nonneg _) (Finset.mem_univ u)) (norm_nonneg _)
  have hSum : ‖∑ u : Fin m, ((G.primary r0).coefficient u : ℂ) *
      (flagScales (additiveChartExtension G) x u - flagScales (additiveChartExtension G) x₀ u)‖ ≤
      S * ∑ l : Fin m, (if j ≤ l.val then
        ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
      else 0) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hterm u
  have hC : ‖chartClock0Ord G (complexOrdinaryPart x) - chartClock0Ord G (complexOrdinaryPart x₀)‖ ≤
      L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hL _ _ hx₀' hx'
  have hSigNN : 0 ≤ ∑ l : Fin m, (if j ≤ l.val then
      ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
    else 0) :=
    Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
  have hΔ : 0 ≤ ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := norm_nonneg _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hmain := add_le_add hSum hC
  nlinarith [mul_nonneg hS0 hΔ, mul_nonneg hL0 hSigNN, mul_nonneg hS0 hSigNN, mul_nonneg hL0 hΔ]

/-- Holomorphy of the parameter extraction on the balls of the prefix domain, from the extraction
bound. -/
private theorem prefixBallGood_param (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (Dom : Set (ComplexSpace (n + k)))
    (f : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ) (Qan Qbd : Set ℂ) (hQ : Qbd ⊆ Qan)
    (hf_an : AnalyticOnNhd ℂ f
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ Qan})
    (hf_bd : ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G → y.2.1 ∈ Qbd →
        ‖f y‖ ≤ M * (1 + ‖y.1‖) ^ c)
    (hg_an : ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ additiveGeomOrdDomain X G →
      AnalyticAt ℂ (chartClock0Val G) x)
    (hg_mot : ∃ Lg : ℝ, 0 ≤ Lg ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖chartClock0Val G x - chartClock0Val G x₀‖ ≤ Lg * (‖complexOrdinaryPart x -
        complexOrdinaryPart x₀‖ + ∑ l : Fin m, if j ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
        else 0))
    (hDom : ∀ x₀ ∈ Dom, x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j ∧
      Metric.ball (chartClock0Val G x₀) (1 / 2) ⊆ Qbd) :
    PrefixBallGood G (additiveOrdRadius X G) j Dom
      (fun x => paramExtract (additiveGeomPresentation hmodel X G) f (chartClock0Val G) j hj α x) := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hmain⟩ :=
    additiveParamExtract_ball hmodel X G j hj α f (chartClock0Val G) Qan Qbd hQ hf_an hf_bd
      hg_an hg_mot
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, fun W s hW hs x₀ hx₀ hball hWs hss => ?_⟩
  obtain ⟨hx₀P, hx₀B⟩ := hDom x₀ hx₀
  exact hmain W s hW hs x₀ hx₀P hball hWs hss hx₀B

/-- The product of the shift factor and the germ, as a function of the point, on small balls. -/
private theorem prefixBallGood_shift (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ)
    (Dom : Set (ComplexSpace (n + k))) (ν : Space m) (germ : ComplexSpace n → ℂ)
    (hgerm : AnalyticOnNhd ℂ germ (additiveGeomOrdDomain X G)) :
    PrefixBallGood G (additiveOrdRadius X G) j Dom
      (fun x => flagShiftFrom (additiveChartExtension G) j ν x * germ (complexOrdinaryPart x)) := by
  have hρ := additiveOrdRadius_pos X G
  obtain ⟨Cpm, hCpm, hpm⟩ := additiveGeom_point_motion hmodel X G
  have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    have h := Metric.mem_closedBall.mp hw
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball]
    linarith
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn
    (hgerm.continuousOn.mono hsub)
  set A : ℝ := ∑ l : Fin m, |ν l| with hA_def
  have hA : 0 ≤ A := Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨Cpm, 1, Real.exp A * max Mg 0, A, hCpm, one_pos,
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _), hA, ?_⟩
  intro W s hW hs x₀ hx₀ hball hWs hss
  have hWpos : 0 < W := by linarith
  have hCWpos : 0 < Cpm * W := mul_pos (by linarith) hWpos
  have hexp1 : Real.exp (-(A * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA hs))
  have hR : 1 * Real.exp (-(A * s)) / (Cpm * W) ^ (m + 1) ≤ 1 / (Cpm * W) ^ (m + 1) := by
    rw [one_mul]
    exact div_le_div_of_nonneg_right hexp1 (pow_nonneg hCWpos.le _)
  have hmotion : ∀ x ∈ Metric.ball x₀ (1 * Real.exp (-(A * s)) / (Cpm * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
        ∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ ≤ 1 := by
    intro x hx
    have hxd : ‖x - x₀‖ < 1 / (Cpm * W) ^ (m + 1) := by
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      exact lt_of_lt_of_le this hR
    obtain ⟨h1, _, h3, _⟩ := hpm j W 1 hW one_pos le_rfl x₀ x hball hWs hxd
    exact ⟨h1, h3⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hord, _⟩ := hmotion x hx
    have hmemO : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G := hsub
      (Metric.ball_subset_closedBall hord)
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hmemO).1.1.1.1.1
    have hsh := analyticAt_flagShiftFrom_local (additiveChartExtension G) j ν hE
    have hg := analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x) (hgerm _ hmemO)
    exact hsh.mul hg
  · intro x hx
    obtain ⟨hord, hmot⟩ := hmotion x hx
    have hshift := norm_flagShiftFrom_le (additiveChartExtension G) j ν x₀ x hs hss hmot
    have hgerm_bd : ‖germ (complexOrdinaryPart x)‖ ≤ Mg :=
      hMg _ (Metric.ball_subset_closedBall hord)
    have hsum : ∑ l : Fin m, |ν l| * (s + 1) = A + A * s := by
      rw [← Finset.sum_mul, ← hA_def]
      ring
    have hexp : Real.exp (∑ l : Fin m, |ν l| * (s + 1)) = Real.exp A * Real.exp (A * s) := by
      rw [hsum, Real.exp_add]
    calc ‖flagShiftFrom (additiveChartExtension G) j ν x * germ (complexOrdinaryPart x)‖
        = ‖flagShiftFrom (additiveChartExtension G) j ν x‖ * ‖germ (complexOrdinaryPart x)‖ :=
          norm_mul _ _
      _ ≤ (Real.exp A * Real.exp (A * s)) * max Mg 0 :=
          mul_le_mul (hshift.trans_eq hexp) (hgerm_bd.trans (le_max_left _ _)) (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp A * max Mg 0 * Real.exp (A * s) := by ring

/-- One summand of the infinite-anchor branch on small balls. -/
private theorem prefixBallGood_summand (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    (j : ℕ) (hj : j ≤ m) (ν : Space m) (α' : Space j) (uExp vExp B : ℕ)
    (Dom : Set (ComplexSpace (n + k)))
    (hdom : ∀ x₀ ∈ Dom, x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j ∧
      Metric.ball (chartClock0Val G x₀) (1 / 2) ⊆
        additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign)
    (hg_an : ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ additiveGeomOrdDomain X G →
      AnalyticAt ℂ (chartClock0Val G) x)
    (hg_mot : ∃ Lg : ℝ, 0 ≤ Lg ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖chartClock0Val G x - chartClock0Val G x₀‖ ≤ Lg * (‖complexOrdinaryPart x -
        complexOrdinaryPart x₀‖ + ∑ l : Fin m, if j ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
        else 0)) :
    PrefixBallGood G (additiveOrdRadius X G) j Dom (fun x =>
      flagShiftFrom (additiveChartExtension G) j ν x *
          largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
        paramExtract (additiveGeomPresentation hmodel X G)
          (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B)
          (chartClock0Val G) j hj α' x) :=
  prefixBallGood_mul
    (prefixBallGood_shift hmodel X G j Dom ν (largePrefactorOrd hmodel X G r0 n' π γ δ)
      (analyticOn_largePrefactorOrd hmodel X G r0 n' π γ δ))
    (prefixBallGood_param hmodel X G j hj α' Dom _ _ _ (additiveInnerRoom_three_quarters_subset X sign)
      (analyticOn_additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B)
      (exists_additiveInfiniteInner_bound hmodel X G r0 word sign n' π uExp vExp B)
      hg_an hg_mot hdom)

/- Proof sketch. As `additivePrefix_ball_ordinary` (`Pending/PrefixBallOrdinary.lean`). With `hc`,
`hjmin`, `hjl` the definition (`additivePrefixValue`) takes the `j ≤ l` branch: the finite sum over
`π, γ, δ` of `flagShiftFrom E j νp x * largePrefactorOrd … (ord x) * paramExtract P
(additiveInfiniteInner hmodel X G r0 word sign n' π (logChoiceUnitCount γ) (logChoiceUnitCount δ) B)
(chartClock0Val G) j hj α' x`; the domain is `P.extractDomain j` intersected with
`chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign` and
`chartClock0Val G x ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign`. Apply
`additiveParamExtract_ball` with `g := chartClock0Val G`,
`Qan := additiveInnerRoom X.threshold X.angle sign`,
`Qbd := additiveInnerRoom (X.threshold + 1/2) (3/4 * X.angle) sign` (`hQ`: real part above
`X.threshold + 1/2 > X.threshold`, and `-(X.angle re q) < -(3/4 X.angle re q)` as `re q > 0`);
`hf_an` the `hV_an` step of the `j ≤ l` primary case of the proof of
`analyticOnNhd_additivePrefixValue_of_not_weighted` (`Pending/PrefixValueHolo.lean`); `hf_bd` from
`exists_additiveInfiniteInner_bound`; `hg_an` from `analyticAt_chartClock0Val` and
`additiveGeomOrdDomain_subset_target`; `hg_mot`: `chartClock0Val_eq_sum` with `hc` writes
`g x = ∑ u, P0.coefficient u * Z_u x + chartClock0Ord G (ord x)` (`P0 := G.primary r0`), the
coefficients vanish below `l` (`P0.positive_leading`, `Classical.choose_spec`) and `j ≤ l`, and
`chartClock0Ord G` is Lipschitz on `ball (complexify b) (3/2 additiveOrdRadius X G)`
(`exists_lipschitz_on_double_ball_local` on the target ball); `Lg := ∑ u, |P0.coefficient u| + L`.
Margin: for `q₀ ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign` and `‖q - q₀‖ < 1/2`,
`re q > X.threshold + 1/2` and, as `re q₀ ≥ 4 / X.angle + 2`,
`±im q > -(X.angle / 2) re q₀ - 1/2 ≥ -(3/4 X.angle) re q`; so `ball q₀ (1/2) ⊆ Qbd`. Shift factor
and germ as in the ordinary case (`largePrefactorOrd`, as the private
`analyticOnNhd_largePrefactorOrd_shift` of `Pending/PrefixValueHolo.lean`).
Source: `06-additive.tex:1279–1312,1370–1384`; `07-regular.tex:528–557`. -/
/-- Before the inner leading node and after `min (l, r)`, the prefix value of a primary inner
clock is holomorphic and bounded by `M exp (c s)` on complex balls of radius
`ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about points of the prefix domain with ordinary part in the
ordinary ball. Source: `06-additive.tex:1279–1312,1370–1384`; `07-regular.tex:528–557`. -/
theorem additivePrefix_ball_infinite (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjmin : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (hjl : j ≤ (primaryLead (G.primary r0)).val) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖additivePrefixValue hmodel X G word sign j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  have hdom : ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
      x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j ∧
        Metric.ball (chartClock0Val G x₀) (1 / 2) ⊆
          additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign := by
    intro x₀ hx₀
    unfold additivePrefixDomain at hx₀
    rw [hc] at hx₀
    dsimp only at hx₀
    rw [if_neg hjmin, if_pos hjl] at hx₀
    exact ⟨hx₀.1, ball_half_subset_threeQuarter X sign hx₀.2.2⟩
  have hg_an : ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ additiveGeomOrdDomain X G →
      AnalyticAt ℂ (chartClock0Val G) x := fun x hx =>
    analyticAt_chartClock0Val G (additiveGeomOrdDomain_subset_target X G hx).1.1
  have hgmot := exists_chartClock0Val_motion X G r0 hc j hjl
  have hnot2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => absurd h.1 (not_lt.mpr hjl)
  have hval : additivePrefixValue hmodel X G word sign j hj α = fun x =>
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              (complexOrdinaryPart x) *
          paramExtract (additiveGeomPresentation hmodel X G)
            (additiveInfiniteInner hmodel X G r0 word sign (additiveCharge hmodel G α) π
              (logChoiceUnitCount γ) (logChoiceUnitCount δ)
              (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1))
            (chartClock0Val G) j hj
            (α - restrictSpacePrefix j hj
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
    unfold additivePrefixValue
    dsimp only
    rw [hc]
    dsimp only
    rw [if_neg hjmin, if_neg hnot2, if_pos hjl]
    rfl
  have hPBG : PrefixBallGood G (additiveOrdRadius X G) j (additivePrefixDomain hmodel X G sign j)
      (additivePrefixValue hmodel X G word sign j hj α) := by
    rw [hval]
    refine prefixBallGood_sum _ _ _ _ _ _ (fun π _ =>
      prefixBallGood_sum _ _ _ _ _ _ (fun γ _ =>
        prefixBallGood_sum _ _ _ _ _ _ (fun δ _ => ?_)))
    exact prefixBallGood_summand hmodel X G r0 word sign _ π γ δ j hj _ _ _ _ _
      (additivePrefixDomain hmodel X G sign j) hdom hg_an hgmot
  exact hPBG

end Hilbert16.AdditiveA
