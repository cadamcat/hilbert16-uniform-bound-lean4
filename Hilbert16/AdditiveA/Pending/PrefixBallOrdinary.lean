import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallBoundedInner
import Hilbert16.AdditiveA.Pending.PrefixBallExtract
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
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
# Prefix values of an ordinary inner clock after the outer first index on small balls
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A holomorphic function with an exponential bound, on the balls of the stated radius about the
admissible centres of the prefix ball estimate. -/
private def ballBoundProp (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (j : ℕ) (f : ComplexSpace (n + k) → ℂ) (C ε M c : ℝ) : Prop :=
  ∀ W s : ℝ, 1 ≤ W → 0 ≤ s → ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
    complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
    (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
    (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
    AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1))) ∧
      ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1)),
        ‖f x‖ ≤ M * Real.exp (c * s)

/-- Shrinking the radius and enlarging the exponent of a ball keeps the radius bound. -/
private theorem radius_anti {C C' ε ε' c c' W s : ℝ} (hC : 1 ≤ C) (hCC : C ≤ C')
    (hε' : 0 < ε') (hεε : ε' ≤ ε) (hc : c ≤ c') (hW : 1 ≤ W) (hs : 0 ≤ s) :
    ε' * Real.exp (-(c' * s)) / (C' * W) ^ (m + 1) ≤
      ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1) := by
  have hCW : 0 < C * W := by nlinarith
  have hCW' : C * W ≤ C' * W := mul_le_mul_of_nonneg_right hCC (by linarith)
  have hnum : ε' * Real.exp (-(c' * s)) ≤ ε * Real.exp (-(c * s)) := by
    apply mul_le_mul hεε _ (Real.exp_pos _).le (by linarith)
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hc hs
    linarith
  have hden : (C * W) ^ (m + 1) ≤ (C' * W) ^ (m + 1) := pow_le_pow_left₀ hCW.le hCW' _
  exact div_le_div₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) hnum (pow_pos hCW _) hden

private theorem ballBoundProp_mono {hmodel : IsAdditiveModel model} {X : AdditiveChargeData K model}
    {G : PrimitiveFlagMap model D} {j : ℕ} {f : ComplexSpace (n + k) → ℂ}
    {C ε M c C' ε' M' c' : ℝ}
    (h : ballBoundProp hmodel X G j f C ε M c) (hC : 1 ≤ C) (hCC : C ≤ C') (hε' : 0 < ε')
    (hεε : ε' ≤ ε) (hM : 0 ≤ M) (hMM : M ≤ M') (hc : c ≤ c') :
    ballBoundProp hmodel X G j f C' ε' M' c' := by
  intro W s hW hs x₀ hx₀ hord hsc hre
  obtain ⟨han, hbd⟩ := h W s hW hs x₀ hx₀ hord hsc hre
  have hr := radius_anti (m := m) hC hCC hε' hεε hc hW hs
  refine ⟨han.mono (Metric.ball_subset_ball hr), fun x hx => ?_⟩
  have hexp : Real.exp (c * s) ≤ Real.exp (c' * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hs)
  calc ‖f x‖ ≤ M * Real.exp (c * s) := hbd x (Metric.ball_subset_ball hr hx)
    _ ≤ M' * Real.exp (c' * s) := mul_le_mul hMM hexp (Real.exp_pos _).le (le_trans hM hMM)

private theorem ballBoundProp_add {hmodel : IsAdditiveModel model} {X : AdditiveChargeData K model}
    {G : PrimitiveFlagMap model D} {j : ℕ} {f g : ComplexSpace (n + k) → ℂ}
    {C₁ ε₁ M₁ c₁ C₂ ε₂ M₂ c₂ : ℝ}
    (hf : ballBoundProp hmodel X G j f C₁ ε₁ M₁ c₁) (hg : ballBoundProp hmodel X G j g C₂ ε₂ M₂ c₂)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ballBoundProp hmodel X G j (fun x => f x + g x) (max C₁ C₂) (min ε₁ ε₂) (M₁ + M₂)
      (max c₁ c₂) := by
  have hf' := ballBoundProp_mono hf hC₁ (le_max_left C₁ C₂) (lt_min hε₁ hε₂)
    (min_le_left ε₁ ε₂) hM₁ le_rfl (le_max_left c₁ c₂)
  have hg' := ballBoundProp_mono hg hC₂ (le_max_right C₁ C₂) (lt_min hε₁ hε₂)
    (min_le_right ε₁ ε₂) hM₂ le_rfl (le_max_right c₁ c₂)
  intro W s hW hs x₀ hx₀ hord hsc hre
  obtain ⟨hfa, hfb⟩ := hf' W s hW hs x₀ hx₀ hord hsc hre
  obtain ⟨hga, hgb⟩ := hg' W s hW hs x₀ hx₀ hord hsc hre
  refine ⟨hfa.add hga, fun x hx => ?_⟩
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ M₁ * Real.exp (max c₁ c₂ * s) + M₂ * Real.exp (max c₁ c₂ * s) :=
        add_le_add (hfb x hx) (hgb x hx)
    _ = (M₁ + M₂) * Real.exp (max c₁ c₂ * s) := by ring

private theorem ballBoundProp_mul {hmodel : IsAdditiveModel model} {X : AdditiveChargeData K model}
    {G : PrimitiveFlagMap model D} {j : ℕ} {f g : ComplexSpace (n + k) → ℂ}
    {C₁ ε₁ M₁ c₁ C₂ ε₂ M₂ c₂ : ℝ}
    (hf : ballBoundProp hmodel X G j f C₁ ε₁ M₁ c₁) (hg : ballBoundProp hmodel X G j g C₂ ε₂ M₂ c₂)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hM₁ : 0 ≤ M₁)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ballBoundProp hmodel X G j (fun x => f x * g x) (max C₁ C₂) (min ε₁ ε₂) (M₁ * M₂)
      (c₁ + c₂) := by
  intro W s hW hs x₀ hx₀ hord hsc hre
  have hr₁ := radius_anti (m := m) hC₁ (le_max_left C₁ C₂) (lt_min hε₁ hε₂)
    (min_le_left ε₁ ε₂) (by linarith : c₁ ≤ c₁ + c₂) hW hs
  have hr₂ := radius_anti (m := m) hC₂ (le_max_right C₁ C₂) (lt_min hε₁ hε₂)
    (min_le_right ε₁ ε₂) (by linarith : c₂ ≤ c₁ + c₂) hW hs
  obtain ⟨hfa, hfb⟩ := hf W s hW hs x₀ hx₀ hord hsc hre
  obtain ⟨hga, hgb⟩ := hg W s hW hs x₀ hx₀ hord hsc hre
  refine ⟨(hfa.mono (Metric.ball_subset_ball hr₁)).mul (hga.mono (Metric.ball_subset_ball hr₂)),
    fun x hx => ?_⟩
  have hx1 := hfb x (Metric.ball_subset_ball hr₁ hx)
  have hx2 := hgb x (Metric.ball_subset_ball hr₂ hx)
  show ‖f x * g x‖ ≤ M₁ * M₂ * Real.exp ((c₁ + c₂) * s)
  rw [norm_mul]
  calc ‖f x‖ * ‖g x‖ ≤ (M₁ * Real.exp (c₁ * s)) * (M₂ * Real.exp (c₂ * s)) :=
        mul_le_mul hx1 hx2 (norm_nonneg _) (mul_nonneg hM₁ (Real.exp_pos _).le)
    _ = M₁ * M₂ * Real.exp ((c₁ + c₂) * s) := by rw [add_mul, Real.exp_add]; ring

private theorem ballBoundProp_zero {hmodel : IsAdditiveModel model} {X : AdditiveChargeData K model}
    {G : PrimitiveFlagMap model D} {j : ℕ} :
    ballBoundProp hmodel X G j (fun _ => (0 : ℂ)) 1 1 0 0 := by
  intro W s hW hs x₀ hx₀ hord hsc hre
  exact ⟨analyticOnNhd_const, fun x _ => by simp⟩

private theorem ballBoundProp_finset_sum {ι : Type*} [DecidableEq ι]
    {hmodel : IsAdditiveModel model} {X : AdditiveChargeData K model}
    {G : PrimitiveFlagMap model D} {j : ℕ} (T : Finset ι) (F : ι → ComplexSpace (n + k) → ℂ)
    (h : ∀ i ∈ T, ∃ C ε M c : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ballBoundProp hmodel X G j (F i) C ε M c) :
    ∃ C ε M c : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ballBoundProp hmodel X G j (fun x => ∑ i ∈ T, F i x) C ε M c := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, 0, 0, le_rfl, one_pos, le_rfl, le_rfl, ?_⟩
    simpa using (ballBoundProp_zero (hmodel := hmodel) (X := X) (G := G) (j := j))
  | insert a T ha ih =>
    obtain ⟨C₁, ε₁, M₁, c₁, hC₁, hε₁, hM₁, hc₁, hf₁⟩ :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨C₂, ε₂, M₂, c₂, hC₂, hε₂, hM₂, hc₂, hf₂⟩ := h a (Finset.mem_insert_self a T)
    refine ⟨max C₂ C₁, min ε₂ ε₁, M₂ + M₁, max c₂ c₁, le_max_of_le_left hC₂,
      lt_min hε₂ hε₁, add_nonneg hM₂ hM₁, le_max_of_le_left hc₂, ?_⟩
    have := ballBoundProp_add hf₂ hf₁ hC₂ hC₁ hε₂ hε₁ hM₂ hM₁
    simpa only [Finset.sum_insert ha] using this

/-- The norm of the complex shift monomial of the nodes from `j` on, when the real parts of the
scales from `j` on are bounded by `t`. -/
private theorem norm_flagShiftFrom_le {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (j : ℕ) (ν : Space m) (x : ComplexSpace (n + k)) {t : ℝ} (ht : 0 ≤ t)
    (hre : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ t) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp ((∑ l : Fin m, |ν l|) * t) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hterm : ∀ l : Fin m,
      -(if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0).re ≤ |ν l| * t := by
    intro l
    split_ifs with hl
    · rw [Complex.re_ofReal_mul]
      have h1 := hre l hl
      calc -(ν l * (flagScales E x l).re) ≤ |ν l * (flagScales E x l).re| := neg_le_abs _
        _ = |ν l| * |(flagScales E x l).re| := abs_mul _ _
        _ ≤ |ν l| * t := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · simp only [Complex.zero_re, neg_zero]
      exact mul_nonneg (abs_nonneg _) ht
  rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => hterm l

/- The germ `boundedPrefactorOrd` is holomorphic on the ordinary domain (the germ part of the
ordinary case of `analyticOnNhd_additivePrefixValue_of_not_weighted`). -/
private theorem analyticOnNhd_boundedPrefactorOrd_germ (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (n' : ℕ) (bpow : ℤ)
    {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) :
    AnalyticOnNhd ℂ (boundedPrefactorOrd hmodel X G n' bpow δ) (additiveGeomOrdDomain X G) := by
  intro w hw
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have hbg (u : Fin m) : AnalyticAt ℂ (fun z => E.background z u) w :=
    E.background_analytic u w hE
  have h1 : AnalyticAt ℂ (fun z => Complex.exp (-(n' : ℂ) *
      (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ (fun z => Complex.exp (((bpow : ℂ) / (X.denominator : ℂ)) *
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have hchoice (o : Option (Fin m)) :
      AnalyticAt ℂ (fun z => logChoiceOrd E (additiveOuterLeadNode hmodel G) z o) w := by
    cases o with
    | none => exact analyticAt_const
    | some v =>
        by_cases hv : F.coefficient (additiveOuterLeadNode hmodel G) v ≠ 0
        · have heq :
              (fun z : ComplexSpace n => logChoiceOrd E
                (additiveOuterLeadNode hmodel G) z (some v)) =
              fun z : ComplexSpace n =>
                (F.coefficient (additiveOuterLeadNode hmodel G) v : ℂ) *
                  Complex.exp (E.background z v) := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_left hv
          rw [heq]
          exact analyticAt_const.mul ((hbg v).cexp)
        · have heq :
              (fun z : ComplexSpace n => logChoiceOrd E
                (additiveOuterLeadNode hmodel G) z (some v)) =
              fun _ : ComplexSpace n => 0 := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_right hv
          rw [heq]
          exact analyticAt_const
  have hp : AnalyticAt ℂ (fun z => ∏ t : Fin fpow,
      logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice (δ t)
  exact (h1.mul h2).mul hp

/- The product of the shift monomial and the germ is holomorphic on any set whose ordinary parts
lie in the ordinary domain. -/
private theorem analyticOnNhd_ordinaryShiftGerm (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) (ν : Space m)
    (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m))
    {Ω : Set (ComplexSpace (n + k))}
    (hΩ : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G}) :
    AnalyticOnNhd ℂ (fun x => flagShiftFrom (additiveChartExtension G) j ν x *
      boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x)) Ω := by
  intro x hx
  have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
    (additiveGeomOrdDomain_subset_target X G (hΩ hx)).1.1.1.1.1
  exact (analyticAt_flagShiftFrom_local (additiveChartExtension G) j ν hE).mul
    (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
      (analyticOnNhd_boundedPrefactorOrd_germ hmodel X G n' bpow δ _ (hΩ hx)))

/-- The germ is bounded on the closed ball of the ordinary variables, by compactness. -/
private theorem exists_bound_boundedPrefactorOrd (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (n' : ℕ) (bpow : ℤ)
    {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) :
    ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
      ‖boundedPrefactorOrd hmodel X G n' bpow δ w‖ ≤ Mg := by
  have hρ := additiveOrdRadius_pos X G
  have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    unfold additiveGeomOrdDomain
    exact Metric.closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (boundedPrefactorOrd hmodel X G n' bpow δ)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :=
    ((analyticOnNhd_boundedPrefactorOrd_germ hmodel X G n' bpow δ).continuousOn).mono hsub
  obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn hcont
  exact ⟨|C|, abs_nonneg _, fun w hw => (hC w hw).trans (le_abs_self C)⟩

/-- The shift monomial times the germ is holomorphic and exponentially bounded on the small
balls, with constants from the point motion lemma and the compactness bound of the germ. -/
private theorem ballBoundProp_shiftGerm (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) (ν : Space m)
    (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) :
    ∃ C ε M c : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ballBoundProp hmodel X G j (fun x => flagShiftFrom (additiveChartExtension G) j ν x *
        boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x)) C ε M c := by
  obtain ⟨C₀, hC₀, hmot⟩ := additiveGeom_point_motion hmodel X G
  obtain ⟨Mg, hMg, hgerm⟩ := exists_bound_boundedPrefactorOrd hmodel X G n' bpow δ
  have hcsh : 0 ≤ ∑ l : Fin m, |ν l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨C₀, 1, Real.exp (∑ l : Fin m, |ν l|) * Mg, ∑ l : Fin m, |ν l|, hC₀, one_pos,
    mul_nonneg (Real.exp_pos _).le hMg, hcsh, ?_⟩
  intro W s hW hs x₀ hx₀ hord hsc hre
  have hexp1 : Real.exp (-((∑ l : Fin m, |ν l|) * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg hcsh hs; linarith)
  have hC₀W : 0 < C₀ * W := by nlinarith
  have hr_le : 1 * Real.exp (-((∑ l : Fin m, |ν l|) * s)) / (C₀ * W) ^ (m + 1) ≤
      1 / (C₀ * W) ^ (m + 1) := by
    rw [one_mul]
    exact div_le_div_of_nonneg_right hexp1 (pow_nonneg hC₀W.le _)
  have hmot' : ∀ x ∈ Metric.ball x₀
      (1 * Real.exp (-((∑ l : Fin m, |ν l|) * s)) / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
      ∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x l -
        flagScales (additiveChartExtension G) x₀ l‖ ≤ 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hlt : ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) := lt_of_lt_of_le hx hr_le
    obtain ⟨h1, -, h3, -⟩ := hmot j W 1 hW one_pos le_rfl x₀ x hord hsc hlt
    exact ⟨h1, h3⟩
  have hΩ : Metric.ball x₀ (1 * Real.exp (-((∑ l : Fin m, |ν l|) * s)) / (C₀ * W) ^ (m + 1)) ⊆
      {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} := by
    intro x hx
    show complexOrdinaryPart x ∈ additiveGeomOrdDomain X G
    unfold additiveGeomOrdDomain
    exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hmot' x hx).1
  refine ⟨analyticOnNhd_ordinaryShiftGerm hmodel X G j ν n' bpow δ hΩ, ?_⟩
  intro x hx
  obtain ⟨hx1, hx2⟩ := hmot' x hx
  have hre' : ∀ l : Fin m, j ≤ l.val →
      |(flagScales (additiveChartExtension G) x l).re| ≤ s + 1 := by
    intro l hl
    have h1 := hre l hl
    have h3 : (flagScales (additiveChartExtension G) x l).re =
        (flagScales (additiveChartExtension G) x₀ l).re +
          (flagScales (additiveChartExtension G) x l -
            flagScales (additiveChartExtension G) x₀ l).re := by
      rw [Complex.sub_re]
      ring
    have h4 : |(flagScales (additiveChartExtension G) x l -
        flagScales (additiveChartExtension G) x₀ l).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (hx2 l hl)
    have h5 : |(flagScales (additiveChartExtension G) x l).re| ≤
        |(flagScales (additiveChartExtension G) x₀ l).re| +
          |(flagScales (additiveChartExtension G) x l -
            flagScales (additiveChartExtension G) x₀ l).re| := by
      rw [h3]
      exact abs_add_le _ _
    linarith
  have hshift := norm_flagShiftFrom_le (additiveChartExtension G) j ν x
    (by linarith : (0 : ℝ) ≤ s + 1) hre'
  have hgx := hgerm (complexOrdinaryPart x) (Metric.ball_subset_closedBall hx1)
  show ‖flagShiftFrom (additiveChartExtension G) j ν x *
      boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x)‖ ≤
    Real.exp (∑ l : Fin m, |ν l|) * Mg * Real.exp ((∑ l : Fin m, |ν l|) * s)
  rw [norm_mul]
  calc ‖flagShiftFrom (additiveChartExtension G) j ν x‖ *
        ‖boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x)‖ ≤
      Real.exp ((∑ l : Fin m, |ν l|) * (s + 1)) * Mg :=
        mul_le_mul hshift hgx (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (∑ l : Fin m, |ν l|) * Mg * Real.exp ((∑ l : Fin m, |ν l|) * s) := by
        rw [show (∑ l : Fin m, |ν l|) * (s + 1) = (∑ l : Fin m, |ν l|) * s +
          ∑ l : Fin m, |ν l| by ring, Real.exp_add]
        ring

/-- The bounded-formal inner function is holomorphic on the wide room (the analytic step of the
ordinary case of `analyticOnNhd_additivePrefixValue_of_not_weighted`). -/
private theorem analyticOnNhd_additiveBoundedInner_wide (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp B : ℕ) :
    AnalyticOnNhd ℂ (additiveBoundedInner hmodel X G word sign n' π vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  unfold additiveBoundedInner
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1
  have hE_y : y.2.2 ∈ (additiveChartExtension G).domain := htarget.1.1.1.1.1
  have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  obtain ⟨hq_in, _⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1
  have hqv : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartClock0Ord G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have hlogQ : AnalyticAt ℂ
      (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
    (analyticAt_const.add haθQ).clog
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  have hbg_i : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        (additiveChartExtension G).background z.2.2 (additiveOuterLeadNode hmodel G)) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      ((additiveChartExtension G).background_analytic _ _ hE_y)
  have hpref : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        boundedPrefactorUnit hmodel X G π.1 vExp (z.1, z.2.2)) y := by
    exact ((analyticAt_const.mul hlogQ).cexp).mul
      (((analyticAt_const.add hbg_i).add hlogQ).pow _)
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy.1
      (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hslot0 : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHQ m)) y :=
    analyticAt_comp_of (analyticAt_fst (p := y))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
        (slotHQ m)).analyticAt y.1)
  refine hpref.mul (Finset.analyticAt_fun_sum _ fun κ0 _ =>
    Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hbf := X.boundedFormal_analytic word sign n' π ![κ0, κ1]
    (chartClock0Ord G y.2.2, chartBoundedOrd G y.2.2) ⟨hq_in, hroom_y⟩
  exact (((analyticAt_comp_of (hqv.prod hbnd) hbf).mul
    ((hslot0.mul ((analyticAt_const.mul hlogQ).cexp)).pow κ0)).mul
    (((analyticAt_pi_iff.mp hargs) 2).pow κ1))

/-- The parameterized extraction of the bounded-formal inner function is holomorphic and
exponentially bounded on the small balls. -/
private theorem ballBoundProp_paramExtract (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (j : ℕ) (hj : j ≤ m) (π : ℤ × ℕ)
    (vExp B : ℕ) (α' : Space j) :
    ∃ C ε M c : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ballBoundProp hmodel X G j (fun x => paramExtract (additiveGeomPresentation hmodel X G)
        (additiveBoundedInner hmodel X G word sign n' π vExp B) (fun _ => 0) j hj α' x) C ε M c := by
  obtain ⟨Mb, cb, hMb, hcb, hbd⟩ :=
    exists_additiveBoundedInner_bound hmodel X G hv word sign n' π vExp B
  have hf_an : AnalyticOnNhd ℂ (additiveBoundedInner hmodel X G word sign n' π vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ (Set.univ : Set ℂ)} :=
    (analyticOnNhd_additiveBoundedInner_wide hmodel X G hv word sign n' π vExp B).mono
      (fun y hy => hy.1)
  obtain ⟨C, ε, M, c, hC, hε, hM, hc, hpe⟩ :=
    additiveParamExtract_ball hmodel X G j hj α' (additiveBoundedInner hmodel X G word sign n' π vExp B)
      (fun _ => 0) Set.univ Set.univ (Set.Subset.refl _) hf_an
      ⟨Mb, cb, hMb, hcb, fun y hy _ => hbd y hy⟩
      (fun _ _ => analyticAt_const) ⟨0, le_rfl, fun _ _ _ _ => by simp⟩
  exact ⟨C, ε, M, c, hC, hε, hM, hc, fun W s hW hs x₀ hx hord hsc hre =>
    hpe W s hW hs x₀ hx hord hsc hre (Set.subset_univ _)⟩

/-- The summand of the `s < j` branch of the prefix value at a prefactor `π` and a sign pattern `δ`. -/
private def prefixSummand (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ) (j : ℕ)
    (hj : j ≤ m) (α : Space j) (π : ℤ × ℕ) (δ : Fin π.2 → Option (Fin m)) :
    ComplexSpace (n + k) → ℂ :=
  fun x =>
    flagShiftFrom (additiveChartExtension G) j (boundedPrefactorShift hmodel X G n' π.1 δ) x *
      boundedPrefactorOrd hmodel X G n' π.1 δ (complexOrdinaryPart x) *
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveBoundedInner hmodel X G word sign n' π (logChoiceUnitCount δ)
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
            (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.1 δ)) j + 1))
        (fun _ => 0) j hj (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.1 δ))
        x

private theorem ballBoundProp_prefixSummand (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (π : ℤ × ℕ) (δ : Fin π.2 → Option (Fin m)) :
    ∃ C ε M c : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ballBoundProp hmodel X G j (prefixSummand hmodel X G word sign n' j hj α π δ) C ε M c := by
  obtain ⟨C₁, ε₁, M₁, c₁, hC₁, hε₁, hM₁, hc₁, h₁⟩ :=
    ballBoundProp_shiftGerm hmodel X G j (boundedPrefactorShift hmodel X G n' π.1 δ) n' π.1 δ
  obtain ⟨C₂, ε₂, M₂, c₂, hC₂, hε₂, hM₂, hc₂, h₂⟩ :=
    ballBoundProp_paramExtract hmodel X G hv word sign n' j hj π (logChoiceUnitCount δ)
      (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.1 δ)) j + 1)
      (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.1 δ))
  exact ⟨max C₁ C₂, min ε₁ ε₂, M₁ * M₂, c₁ + c₂, le_max_of_le_left hC₁, lt_min hε₁ hε₂,
    mul_nonneg hM₁ hM₂, add_nonneg hc₁ hc₂,
    ballBoundProp_mul h₁ h₂ hC₁ hC₂ hε₁ hε₂ hM₁ hc₁ hc₂⟩

/-- After the outer first index, the prefix value of an ordinary inner clock is holomorphic and
bounded by `M exp (c s)` on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about points of
the prefix domain with ordinary part in the ordinary ball, scales from node `j` on bounded by `W`
and real parts by `s`. Source: `06-additive.tex:1385–1434`; `07-regular.tex:528–557`. -/
theorem additivePrefix_ball_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j) :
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
  have hnot : ¬ j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) :=
    not_le.mpr hjs
  have hval : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ π ∈ X.boundedPrefactors word sign (additiveCharge hmodel G α),
        ∑ δ : Fin π.2 → Option (Fin m),
          prefixSummand hmodel X G word sign (additiveCharge hmodel G α) j hj α π δ x := by
    unfold additivePrefixValue
    dsimp only
    rw [hv]
    dsimp only
    rw [if_neg hnot]
    rfl
  obtain ⟨C, ε, M, c, hC, hε, hM, hc, hprop⟩ :
      ∃ C ε M c : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ M ∧ 0 ≤ c ∧
        ballBoundProp hmodel X G j (additivePrefixValue hmodel X G word sign j hj α) C ε M c := by
    rw [hval]
    exact ballBoundProp_finset_sum _ _ fun π _ =>
      ballBoundProp_finset_sum _ _ fun δ _ =>
        ballBoundProp_prefixSummand hmodel X G hv word sign (additiveCharge hmodel G α) j hj α π δ
  exact ⟨C, ε, M, c, hC, hε, hM, hc, fun W s hW hs x₀ hx₀ hord hsc hre =>
    hprop W s hW hs x₀ (additivePrefixDomain_subset_extractDomain hmodel X G sign j hx₀) hord hsc
      hre⟩

end Hilbert16.AdditiveA
