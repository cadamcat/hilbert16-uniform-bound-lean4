import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastFlagEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The flag evaluation of a fast slot term
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Auxiliary lemmas -/

section SlotTermAux

variable {N : ℕ}

/-- A coordinate of the small arguments is analytic. -/
private theorem st_coord (i : Fin N) (z : (Fin N → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => y.1 i) z :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin N → ℂ) (ComplexSpace n))).analyticAt z

private theorem st_comp_snd {φ : ComplexSpace n → ℂ} {z : (Fin N → ℂ) × ComplexSpace n}
    (hφ : AnalyticAt ℂ φ z.2) :
    AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => φ y.2) z :=
  hφ.comp analyticAt_snd

/-- A constant plus a linear combination of the small arguments with holomorphic coefficients of the
ordinary point is analytic. -/
private theorem st_sum (c : Fin N → ComplexSpace n → ℂ) (hc : ∀ t w, AnalyticAt ℂ (c t) w)
    (z : (Fin N → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => 1 + ∑ t, c t y.2 * y.1 t) z := by
  have h : ∀ t ∈ (Finset.univ : Finset (Fin N)),
      AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => c t y.2 * y.1 t) z :=
    fun t _ => (st_comp_snd (hc t z.2)).mul (st_coord t z)
  exact analyticAt_const.add (Finset.analyticAt_fun_sum _ h)

private theorem st_ev_all {f : (Fin N → ℂ) × ComplexSpace n → ℂ} {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (h : ∀ z, AnalyticAt ℂ f z) : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z :=
  Filter.Eventually.of_forall h

private theorem st_ev_mul {f g : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (hg : ∀ᶠ z in nhds z₀, AnalyticAt ℂ g z) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => f y * g y) z :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

private theorem st_ev_pow {f : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (k : ℕ) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => f y ^ k) z :=
  hf.mono fun _ h => h.pow k

private theorem st_ev_div {f g : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (hg : ∀ᶠ z in nhds z₀, AnalyticAt ℂ g z)
    (hne : ∀ᶠ z in nhds z₀, g z ≠ 0) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => f y / g y) z :=
  (hf.and (hg.and hne)).mono fun _ h => h.1.div h.2.1 h.2.2

private theorem st_ev_ne {g : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hg : ∀ᶠ z in nhds z₀, AnalyticAt ℂ g z) (h0 : g z₀ ≠ 0) :
    ∀ᶠ z in nhds z₀, g z ≠ 0 :=
  (Filter.Eventually.self_of_nhds hg).continuousAt.eventually_ne h0

/-- A function of the ordinary point analytic near the base point gives the eventual analyticity of its
composition with the ordinary coordinate of the small-argument pairs. -/
private theorem st_ev_snd {φ : ComplexSpace n → ℂ}
    (h : ∀ᶠ w in nhds (complexify b), AnalyticAt ℂ φ w) :
    ∀ᶠ z in nhds ((0 : Fin N → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => φ y.2) z :=
  ((continuous_snd.tendsto _).eventually h).mono fun _ hz => st_comp_snd hz

/-- A function analytic on a neighbourhood of `(0, complexify b)` is small-analytic. -/
private theorem st_sa {E : FlagChartExtension D} (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z) :
    P.SmallAnalytic f := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨ε, Metric.ball (complexify b) ε, hε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  intro z hz
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hz.1) (Metric.mem_ball.mp hz.2)

private theorem st_germ_one : ordinaryGermAt b (fun _ : Space n => (1 : ℂ)) = 1 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

private theorem st_flagConstant_one : flagConstant (b := b) m (fun _ : Space n => (1 : ℂ)) = 1 := by
  unfold flagConstant
  rw [st_germ_one, map_one]

private theorem st_flag_one {E : FlagChartExtension D} (P : FlagPresentation E) :
    P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (1 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  simpa [st_flagConstant_one] using h

private theorem st_mul_step {E : FlagChartExtension D} (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z)
    (hg : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g z) :
    P.flagEvaluation (fun y => f y * g y) = P.flagEvaluation f * P.flagEvaluation g :=
  P.flagEvaluation_mul (st_sa P hf) (st_sa P hg)

private theorem st_pow {E : FlagChartExtension D} (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z) (k : ℕ) :
    P.flagEvaluation (fun y => f y ^ k) = P.flagEvaluation f ^ k := by
  induction k with
  | zero => simpa using st_flag_one P
  | succ k ih =>
    have hk := st_ev_pow hf k
    have e : (fun y => f y ^ (k + 1)) = fun y => f y ^ k * f y := by
      funext y
      ring
    rw [e, st_mul_step P hk hf, ih, pow_succ]

private theorem st_prod7 {E : FlagChartExtension D} (P : FlagPresentation E)
    {g₁ g₂ g₃ g₄ g₅ g₆ g₇ : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (h₁ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₁ z)
    (h₂ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₂ z)
    (h₃ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₃ z)
    (h₄ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₄ z)
    (h₅ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₅ z)
    (h₆ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₆ z)
    (h₇ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₇ z) :
    P.flagEvaluation (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y * g₆ y * g₇ y) =
      P.flagEvaluation g₁ * P.flagEvaluation g₂ * P.flagEvaluation g₃ * P.flagEvaluation g₄ *
        P.flagEvaluation g₅ * P.flagEvaluation g₆ * P.flagEvaluation g₇ := by
  have e2 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y) z := st_ev_mul h₁ h₂
  have e3 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y) z := st_ev_mul e2 h₃
  have e4 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y) z := st_ev_mul e3 h₄
  have e5 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y) z := st_ev_mul e4 h₅
  have e6 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y * g₆ y) z := st_ev_mul e5 h₆
  rw [st_mul_step P e6 h₇, st_mul_step P e5 h₆, st_mul_step P e4 h₅, st_mul_step P e3 h₄,
    st_mul_step P e2 h₃, st_mul_step P h₁ h₂]

private theorem st_exp_add {p : ℕ} (v w : Space p) :
    exponentOfCoordinates p (v + w) = exponentOfCoordinates p v + exponentOfCoordinates p w := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change toLex ((v + w) 0, exponentOfCoordinates p (Fin.tail (v + w))) =
      toLex (v 0, exponentOfCoordinates p (Fin.tail v)) +
        toLex (w 0, exponentOfCoordinates p (Fin.tail w))
    rw [show Fin.tail (v + w) = Fin.tail v + Fin.tail w by rfl, ih]
    simp only [Pi.add_apply]
    rfl

private theorem st_flagMonomial_mul (v w : Space m) :
    (flagMonomial m v : FlagArray m n b) * flagMonomial m w = flagMonomial m (v + w) := by
  unfold flagMonomial
  rw [st_exp_add, Hilbert16.Retest.CoefficientArray.monomial_mul]

private theorem st_germ_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem st_flagConstant_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    (flagConstant m g₁ : FlagArray m n b) * flagConstant m g₂ =
      flagConstant m (fun t => g₁ t * g₂ t) := by
  unfold flagConstant
  rw [← map_mul, st_germ_mul h₁ h₂]

private theorem st_clockOrdinary_analytic {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : AnalyticAt ℝ (clockOrdinaryPart q) b := by
  cases q with
  | primary i => exact (primary i).ordinary.analytic b D.ordinary_contains
  | ordinary v => exact v.analytic b D.ordinary_contains

private theorem st_expClock_analytic {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) :
    AnalyticAt ℝ (fun t => ((Real.exp (-(ρ * clockOrdinaryPart q t)) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp
    ((analyticAt_const.mul (st_clockOrdinary_analytic q)).neg.rexp)

private theorem st_fdr_eq {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) :
    (formalDecayRate D q ρ : FlagArray m n b) =
      flagMonomial m (ρ • clockCoefficients q) *
        flagConstant m (fun t => (Real.exp (-(ρ * clockOrdinaryPart q t)) : ℂ)) := by
  cases q with
  | primary i => simp only [formalDecayRate, clockCoefficients, clockOrdinaryPart]
  | ordinary v =>
    have h0 : (flagMonomial m (0 : Space m) : FlagArray m n b) = 1 := by
      unfold flagMonomial
      rw [exponentOfCoordinates_zero]
      rfl
    simp only [formalDecayRate, clockCoefficients, clockOrdinaryPart, smul_zero, h0, one_mul]

private theorem st_fdr_mul {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ ρ' : ℝ) :
    (formalDecayRate D q ρ : FlagArray m n b) * formalDecayRate D q ρ' =
      formalDecayRate D q (ρ + ρ') := by
  rw [st_fdr_eq, st_fdr_eq, st_fdr_eq]
  have hc : (flagConstant m (fun t => ((Real.exp (-(ρ * clockOrdinaryPart q t)) : ℝ) : ℂ)) :
      FlagArray m n b) * flagConstant m (fun t => ((Real.exp (-(ρ' * clockOrdinaryPart q t)) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (-((ρ + ρ') * clockOrdinaryPart q t)) : ℝ) : ℂ)) := by
    rw [st_flagConstant_mul (st_expClock_analytic q ρ) (st_expClock_analytic q ρ')]
    congr 1
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hm : (flagMonomial m (ρ • clockCoefficients q) : FlagArray m n b) *
      flagMonomial m (ρ' • clockCoefficients q) = flagMonomial m ((ρ + ρ') • clockCoefficients q) := by
    rw [st_flagMonomial_mul, add_smul]
  rw [mul_mul_mul_comm, hm, hc]

private theorem st_fdr_zero {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : formalDecayRate D q 0 = (1 : FlagArray m n b) := by
  rw [st_fdr_eq]
  have h0 : (flagMonomial m ((0 : ℝ) • clockCoefficients q) : FlagArray m n b) = 1 := by
    rw [zero_smul]
    unfold flagMonomial
    rw [exponentOfCoordinates_zero]
    rfl
  have h1 : (fun t => ((Real.exp (-((0 : ℝ) * clockOrdinaryPart q t)) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    simp
  rw [h0, one_mul, h1, st_flagConstant_one]

private theorem st_fdr_pow {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) (j : ℕ) :
    (formalDecayRate D q ρ : FlagArray m n b) ^ j = formalDecayRate D q (ρ * j) := by
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero]
    exact (st_fdr_zero q).symm
  | succ j ih =>
    rw [pow_succ, ih, st_fdr_mul]
    congr 1
    push_cast
    ring

/-- The integer power of a unit clock at a difference of natural exponents. -/
private theorem st_zpow_sub {x : FlagArray m n b} (hx : IsUnit x) (a c : ℕ) :
    formalClockZPow x ((a : ℤ) - (c : ℤ)) = x ^ a * Ring.inverse x ^ c := by
  have hxi : x * Ring.inverse x = 1 := Ring.mul_inverse_cancel x hx
  unfold formalClockZPow
  rcases le_total c a with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, a = c + d := ⟨a - c, by omega⟩
    have hk : ((c + d : ℕ) : ℤ) - (c : ℤ) = (d : ℤ) := by push_cast; ring
    have e1 : (((c + d : ℕ) : ℤ) - (c : ℤ)).toNat = d := by
      rw [hk]
      exact Int.toNat_natCast d
    have e2 : (-(((c + d : ℕ) : ℤ) - (c : ℤ))).toNat = 0 := by
      rw [hk]
      omega
    rw [e1, e2, pow_zero, mul_one]
    calc x ^ d = x ^ d * (x * Ring.inverse x) ^ c := by rw [hxi, one_pow, mul_one]
      _ = x ^ (c + d) * Ring.inverse x ^ c := by ring
  · obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
    have hk : ((a : ℤ) - ((a + d : ℕ) : ℤ)) = -(d : ℤ) := by push_cast; ring
    have e1 : ((a : ℤ) - ((a + d : ℕ) : ℤ)).toNat = 0 := by
      rw [hk]
      omega
    have e2 : (-((a : ℤ) - ((a + d : ℕ) : ℤ))).toNat = d := by
      rw [hk]
      omega
    rw [e1, e2, pow_zero, one_mul]
    calc Ring.inverse x ^ d = (x * Ring.inverse x) ^ a * Ring.inverse x ^ d := by
          rw [hxi, one_pow, one_mul]
      _ = x ^ a * Ring.inverse x ^ (a + d) := by ring

private theorem st_zpow_neg (x : FlagArray m n b) (c : ℕ) :
    formalClockZPow x (-(c : ℤ)) = Ring.inverse x ^ c := by
  unfold formalClockZPow
  have e1 : (-(c : ℤ)).toNat = 0 := by omega
  have e2 : (-(-(c : ℤ))).toNat = c := by omega
  rw [e1, e2, pow_zero, one_mul]

end SlotTermAux

/-- The mixed complex layout is analytic. -/
private theorem st_layout_analytic (C : MixedCertificate K S) (y : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

/-- The coefficient point of the ordinary point is analytic near the base point. -/
private theorem st_cp_eventually (A : PrimitiveFlagMap (.mixed S C) D) :
    ∀ᶠ w in nhds (complexify b), AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) w := by
  have hdom : ∀ j : Fin a, complexify b ∈ ((fastChartData A).bounded j).domain := fun j =>
    ((fastChartData A).bounded j).ball_domain b (Metric.mem_ball_self (fastExtension D).radius_positive)
  have hvals : AnalyticAt ℂ
      (fun w : ComplexSpace n => fun j : Fin a => ((fastChartData A).bounded j).value w) (complexify b) :=
    analyticAt_pi_iff.mpr fun j => ((fastChartData A).bounded j).analytic _ (hdom j)
  have hF : AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) (complexify b) :=
    analyticAt_snd.comp ((st_layout_analytic C _).comp hvals)
  exact hF.eventually_analyticAt

/-- The flag evaluation of a fast slot term at the coefficient point of the ordinary point is the constant array of its
coefficient along the bounded arguments times the formal monomial of its clock class, at the rates
`(ω (shift + ld), r)` (`r` only with the charge argument). Source: `08-mixed.tex:105–127,1009–1022,1166–1175`;
`07-regular.tex:478–509`. -/
theorem fastSlotTerm_flagEvaluation (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (r : ℕ) (charge : Bool) (hcharge : charge = true → r ≠ 0)
    (hW : (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
      (fastInvWSlot g (fastExtension D)) = Ring.inverse (formalClock D (A.clockExpression 1)))
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (hbO : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) ∈ O)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (hc : AnalyticOnNhd ℂ s.1 O) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
        (fun y => fastSlotTerm g (fastExtension D) charge s (y, fastCoefficientPoint (fastChartData A) y.2)) =
      flagConstant m (fun t => s.1 (mixedBoundedPoint A t)) *
        clockClassArray A ((fastOmega S : ℝ) * ((s.2.shift + s.2.ld : ℕ) : ℝ), if charge then (r : ℝ) else 0)
          (fastSlotPowersClass s.2) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := fast_flagEvaluation h g (r : ℝ) (Nat.cast_nonneg r)
  set P := fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r) with hP
  have hlc : ∀ j, g.leadingCoeff j ≠ 0 := fun j => (g.leading_pos j).ne'
  have hcbdom : complexify b ∈ (fastExtension D).domain :=
    (fastExtension D).ball_domain b (Metric.mem_ball_self (fastExtension D).radius_positive)
  have hcpEv : ∀ᶠ w in nhds (complexify b), AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) w :=
    st_cp_eventually A
  have hcpO : ∀ᶠ w in nhds (complexify b), fastCoefficientPoint (fastChartData A) w ∈ O :=
    hcpEv.self_of_nhds.continuousAt.eventually_mem (hO.mem_nhds hbO)
  -- factor 1: the coefficient function
  have ev1 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        s.1 (fastCoefficientPoint (fastChartData A) y.2)) z :=
    st_ev_snd (N := P.count) (φ := fun w => s.1 (fastCoefficientPoint (fastChartData A) w))
      ((hcpEv.and hcpO).mono fun w hw => (hc _ hw.2).comp hw.1)
  -- factor 2: the charge slot
  have ev2 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        if charge then fastSlotAt g y.1 .charge trivial else 1) z :=
    st_ev_all fun z => by
      cases charge
      · exact analyticAt_const
      · exact st_coord _ z
  -- factor 3: the shift slot, with its power
  have ev3 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 .shift trivial) z :=
    st_ev_all fun z => st_coord _ z
  have pv3 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastSlotAt g y.1 .shift trivial ^ s.2.shift) z :=
    st_ev_pow ev3 s.2.shift
  -- factor 4: the argument `L·D`, with its power
  have ev4 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastLDValue g y.1) z :=
    st_ev_all fun z => by
      unfold fastLDValue
      exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (st_coord _ z)
  have pv4 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastLDValue g y.1 ^ s.2.ld) z :=
    st_ev_pow ev4 s.2.ld
  -- the ordinary unit and the pole ratio
  have hunitAn : ∀ w ∈ (fastExtension D).domain,
      AnalyticAt ℂ (fun w => g.ratioUnit (fastExtension D) w) w := by
    intro w hw
    unfold MixedUnbalancedGeometry.ratioUnit
    exact analyticAt_const.mul
      ((((fastExtension D).background_analytic (g.leadingNode 1) w hw).sub
        ((fastExtension D).background_analytic (g.leadingNode (otherMixedClock 1)) w hw)).sub
        ((fastExtension D).background_analytic g.ratioNode w hw)).cexp
  have hunitEv : ∀ᶠ w in nhds (complexify b),
      AnalyticAt ℂ (fun w => g.ratioUnit (fastExtension D) w) w :=
    Filter.eventually_of_mem ((fastExtension D).domain_open.mem_nhds hcbdom) fun w hw => hunitAn w hw
  have evU : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => g.ratioUnit (fastExtension D) y.2) z :=
    st_ev_snd (N := P.count) (φ := fun w => g.ratioUnit (fastExtension D) w) hunitEv
  have hunit_ne : g.ratioUnit (fastExtension D) (complexify b) ≠ 0 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (hlc 1) (hlc (otherMixedClock 1))))
      (Complex.exp_ne_zero _)
  have hnumAn : ∀ (t : Fin (Fintype.card (FastSlotIndex g))) (w : ComplexSpace n),
      AnalyticAt ℂ ((fastPoleRatio g (fastExtension D)).numerator t) w :=
    fun t w => analyticAt_const
  have hdenAn : ∀ (t : Fin (Fintype.card (FastSlotIndex g))) (w : ComplexSpace n),
      AnalyticAt ℂ ((fastPoleRatio g (fastExtension D)).denominator t) w :=
    fun t w => analyticAt_const
  have evNum : ∀ z : (Fin P.count → ℂ) × ComplexSpace n,
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) z :=
    fun z => st_sum _ hnumAn z
  have evDen : ∀ z : (Fin P.count → ℂ) × ComplexSpace n,
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t)) z :=
    fun z => (st_coord _ z).mul (st_sum _ hdenAn z)
  have hfun5 : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      ((fastPoleRatio g (fastExtension D)).value y)⁻¹) =
      fun y => (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t)) /
        (g.ratioUnit (fastExtension D) y.2 *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t)) := by
    funext y
    unfold RationalPoleRatio.value
    rw [inv_div]
    rfl
  have hne5 : g.ratioUnit (fastExtension D) (complexify b) *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexify b) *
        (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) t) ≠ 0 := by
    simp [hunit_ne]
  have ev5 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        ((fastPoleRatio g (fastExtension D)).value y)⁻¹) z := by
    rw [hfun5]
    exact st_ev_div (st_ev_all evDen) (st_ev_mul evU (st_ev_all evNum))
      (st_ev_ne (st_ev_mul evU (st_ev_all evNum)) hne5)
  have pv5 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        ((fastPoleRatio g (fastExtension D)).value y)⁻¹ ^ s.2.ratio) z :=
    st_ev_pow ev5 s.2.ratio
  -- the inverse slots `1/L` and `1/W`
  have ev6 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastInvLSlot g (fastExtension D) y) z := by
    have hden : ∀ z : (Fin P.count → ℂ) × ComplexSpace n,
        AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
          (g.leadingCoeff 0 : ℂ) *
            (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t)) z :=
      fun z => analyticAt_const.mul (st_sum _ hdenAn z)
    have hne : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        (g.leadingCoeff 0 : ℂ) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t))
        ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), complexify b) ≠ 0 := by
      simp [hlc 0]
    exact st_ev_div
      (st_ev_all (f := fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastSlotAt g y.1 (.leadInverse 0) trivial) fun z => st_coord _ z)
      (st_ev_all hden) (st_ev_ne (st_ev_all hden) hne)
  have pv6 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastInvLSlot g (fastExtension D) y ^ s.2.invL) z :=
    st_ev_pow ev6 s.2.invL
  have ev7 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastInvWSlot g (fastExtension D) y) z := by
    have hden : ∀ z : (Fin P.count → ℂ) × ComplexSpace n,
        AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
          (g.leadingCoeff 1 : ℂ) *
            (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t)) z :=
      fun z => analyticAt_const.mul (st_sum _ hnumAn z)
    have hne : (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        (g.leadingCoeff 1 : ℂ) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t))
        ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), complexify b) ≠ 0 := by
      simp [hlc 1]
    exact st_ev_div
      (st_ev_all (f := fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastSlotAt g y.1 (.leadInverse 1) trivial) fun z => st_coord _ z)
      (st_ev_all hden) (st_ev_ne (st_ev_all hden) hne)
  have pv7 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastInvWSlot g (fastExtension D) y ^ s.2.invW) z :=
    st_ev_pow ev7 s.2.invW
  -- values of the seven factors
  have v1 : P.flagEvaluation (fun y => s.1 (fastCoefficientPoint (fastChartData A) y.2)) =
      flagConstant m (fun t => s.1 (mixedBoundedPoint A t)) :=
    c6 s.1 (hc _ hbO)
  have v2 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      if charge then fastSlotAt g y.1 .charge trivial else 1) =
      formalDecayRate D (A.clockExpression 1) (if charge then (r : ℝ) else 0) := by
    cases charge
    · show P.flagEvaluation (fun _ => (1 : ℂ)) = formalDecayRate D (A.clockExpression 1) 0
      rw [st_flag_one P, st_fdr_zero]
    · exact c3 (Nat.cast_ne_zero.mpr (hcharge rfl))
  have v6 : P.flagEvaluation (fun y => fastInvLSlot g (fastExtension D) y) =
      Ring.inverse (formalClock D (A.clockExpression 0)) := c4
  have v7 : P.flagEvaluation (fun y => fastInvWSlot g (fastExtension D) y) =
      Ring.inverse (formalClock D (A.clockExpression 1)) := hW
  have hL : IsUnit (formalClock D (A.clockExpression 0)) :=
    (primary_formalClock_unit A 0 (g.primary_eq 0)).1
  simp only [fastSlotTerm]
  rw [st_prod7 P ev1 ev2 pv3 pv4 pv5 pv6 pv7, st_pow P ev3 s.2.shift, st_pow P ev4 s.2.ld,
    st_pow P ev5 s.2.ratio, st_pow P ev6 s.2.invL, st_pow P ev7 s.2.invW, v1, v2, c1, c2, c5, v6, v7]
  unfold clockClassArray fastSlotPowersClass
  dsimp only
  rw [← st_fdr_pow]
  have k1 : (s.2.ld : ℤ) + (s.2.ratio : ℤ) - (s.2.invL : ℤ) =
      ((s.2.ld + s.2.ratio : ℕ) : ℤ) - ((s.2.invL : ℕ) : ℤ) := by
    push_cast
    ring
  have k2 : -((s.2.ratio : ℤ) + (s.2.invW : ℤ)) = -((s.2.ratio + s.2.invW : ℕ) : ℤ) := by
    push_cast
    ring
  rw [k1, k2, st_zpow_sub hL, st_zpow_neg]
  ring

end Hilbert16.MixedLayers
