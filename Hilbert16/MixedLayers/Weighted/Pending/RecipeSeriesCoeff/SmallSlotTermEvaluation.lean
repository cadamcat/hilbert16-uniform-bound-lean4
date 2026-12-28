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
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.Pending.SmallFlagEvaluation
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The flag evaluation of a small slot term
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Auxiliary lemmas -/

section SmallTermAux

variable {N : ℕ}

/-- A coordinate of the small arguments is analytic. -/
private theorem sm_coord (i : Fin N) (z : (Fin N → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => y.1 i) z :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin N → ℂ) (ComplexSpace n))).analyticAt z

private theorem sm_comp_snd {φ : ComplexSpace n → ℂ} {z : (Fin N → ℂ) × ComplexSpace n}
    (hφ : AnalyticAt ℂ φ z.2) :
    AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => φ y.2) z :=
  hφ.comp analyticAt_snd

/-- A constant plus a linear combination of the small arguments with holomorphic coefficients of the
ordinary point is analytic. -/
private theorem sm_sum (c : Fin N → ComplexSpace n → ℂ) (hc : ∀ t w, AnalyticAt ℂ (c t) w)
    (z : (Fin N → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => 1 + ∑ t, c t y.2 * y.1 t) z := by
  have h : ∀ t ∈ (Finset.univ : Finset (Fin N)),
      AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => c t y.2 * y.1 t) z :=
    fun t _ => (sm_comp_snd (hc t z.2)).mul (sm_coord t z)
  exact analyticAt_const.add (Finset.analyticAt_fun_sum _ h)

private theorem sm_ev_all {f : (Fin N → ℂ) × ComplexSpace n → ℂ} {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (h : ∀ z, AnalyticAt ℂ f z) : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z :=
  Filter.Eventually.of_forall h

private theorem sm_ev_mul {f g : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (hg : ∀ᶠ z in nhds z₀, AnalyticAt ℂ g z) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => f y * g y) z :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

private theorem sm_ev_pow {f : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (k : ℕ) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => f y ^ k) z :=
  hf.mono fun _ h => h.pow k

private theorem sm_ev_div {f g : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (hg : ∀ᶠ z in nhds z₀, AnalyticAt ℂ g z)
    (hne : ∀ᶠ z in nhds z₀, g z ≠ 0) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => f y / g y) z :=
  (hf.and (hg.and hne)).mono fun _ h => h.1.div h.2.1 h.2.2

private theorem sm_ev_ne {g : (Fin N → ℂ) × ComplexSpace n → ℂ}
    {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hg : ∀ᶠ z in nhds z₀, AnalyticAt ℂ g z) (h0 : g z₀ ≠ 0) :
    ∀ᶠ z in nhds z₀, g z ≠ 0 :=
  (Filter.Eventually.self_of_nhds hg).continuousAt.eventually_ne h0

/-- A function of the ordinary point analytic near the base point gives the eventual analyticity of its
composition with the ordinary coordinate of the small-argument pairs. -/
private theorem sm_ev_snd {φ : ComplexSpace n → ℂ}
    (h : ∀ᶠ w in nhds (complexify b), AnalyticAt ℂ φ w) :
    ∀ᶠ z in nhds ((0 : Fin N → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin N → ℂ) × ComplexSpace n => φ y.2) z :=
  ((continuous_snd.tendsto _).eventually h).mono fun _ hz => sm_comp_snd hz

/-- A function analytic on a neighbourhood of `(0, complexify b)` is small-analytic. -/
private theorem sm_sa {E : FlagChartExtension D} (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z) :
    P.SmallAnalytic f := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨ε, Metric.ball (complexify b) ε, hε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  intro z hz
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hz.1) (Metric.mem_ball.mp hz.2)

private theorem sm_germ_one : ordinaryGermAt b (fun _ : Space n => (1 : ℂ)) = 1 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

private theorem sm_flagConstant_one : flagConstant (b := b) m (fun _ : Space n => (1 : ℂ)) = 1 := by
  unfold flagConstant
  rw [sm_germ_one, map_one]

private theorem sm_flag_one {E : FlagChartExtension D} (P : FlagPresentation E) :
    P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (1 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  simpa [sm_flagConstant_one] using h

private theorem sm_mul_step {E : FlagChartExtension D} (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z)
    (hg : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g z) :
    P.flagEvaluation (fun y => f y * g y) = P.flagEvaluation f * P.flagEvaluation g :=
  P.flagEvaluation_mul (sm_sa P hf) (sm_sa P hg)

private theorem sm_pow {E : FlagChartExtension D} (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z) (k : ℕ) :
    P.flagEvaluation (fun y => f y ^ k) = P.flagEvaluation f ^ k := by
  induction k with
  | zero => simpa using sm_flag_one P
  | succ k ih =>
    have hk := sm_ev_pow hf k
    have e : (fun y => f y ^ (k + 1)) = fun y => f y ^ k * f y := by
      funext y
      ring
    rw [e, sm_mul_step P hk hf, ih, pow_succ]

private theorem sm_exp_add {p : ℕ} (v w : Space p) :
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

private theorem sm_flagMonomial_mul (v w : Space m) :
    (flagMonomial m v : FlagArray m n b) * flagMonomial m w = flagMonomial m (v + w) := by
  unfold flagMonomial
  rw [sm_exp_add, Hilbert16.Retest.CoefficientArray.monomial_mul]

private theorem sm_germ_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem sm_flagConstant_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    (flagConstant m g₁ : FlagArray m n b) * flagConstant m g₂ =
      flagConstant m (fun t => g₁ t * g₂ t) := by
  unfold flagConstant
  rw [← map_mul, sm_germ_mul h₁ h₂]

private theorem sm_clockOrdinary_analytic {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : AnalyticAt ℝ (clockOrdinaryPart q) b := by
  cases q with
  | primary i => exact (primary i).ordinary.analytic b D.ordinary_contains
  | ordinary v => exact v.analytic b D.ordinary_contains

private theorem sm_expClock_analytic {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) :
    AnalyticAt ℝ (fun t => ((Real.exp (-(ρ * clockOrdinaryPart q t)) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp
    ((analyticAt_const.mul (sm_clockOrdinary_analytic q)).neg.rexp)

private theorem sm_fdr_eq {r : ℕ} {primary : Fin r → PrimaryCombination D}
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

private theorem sm_fdr_mul {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ ρ' : ℝ) :
    (formalDecayRate D q ρ : FlagArray m n b) * formalDecayRate D q ρ' =
      formalDecayRate D q (ρ + ρ') := by
  rw [sm_fdr_eq, sm_fdr_eq, sm_fdr_eq]
  have hc : (flagConstant m (fun t => ((Real.exp (-(ρ * clockOrdinaryPart q t)) : ℝ) : ℂ)) :
      FlagArray m n b) * flagConstant m (fun t => ((Real.exp (-(ρ' * clockOrdinaryPart q t)) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (-((ρ + ρ') * clockOrdinaryPart q t)) : ℝ) : ℂ)) := by
    rw [sm_flagConstant_mul (sm_expClock_analytic q ρ) (sm_expClock_analytic q ρ')]
    congr 1
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hm : (flagMonomial m (ρ • clockCoefficients q) : FlagArray m n b) *
      flagMonomial m (ρ' • clockCoefficients q) = flagMonomial m ((ρ + ρ') • clockCoefficients q) := by
    rw [sm_flagMonomial_mul, add_smul]
  rw [mul_mul_mul_comm, hm, hc]

private theorem sm_fdr_zero {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : formalDecayRate D q 0 = (1 : FlagArray m n b) := by
  rw [sm_fdr_eq]
  have h0 : (flagMonomial m ((0 : ℝ) • clockCoefficients q) : FlagArray m n b) = 1 := by
    rw [zero_smul]
    unfold flagMonomial
    rw [exponentOfCoordinates_zero]
    rfl
  have h1 : (fun t => ((Real.exp (-((0 : ℝ) * clockOrdinaryPart q t)) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    simp
  rw [h0, one_mul, h1, sm_flagConstant_one]

private theorem sm_fdr_pow {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) (j : ℕ) :
    (formalDecayRate D q ρ : FlagArray m n b) ^ j = formalDecayRate D q (ρ * j) := by
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero]
    exact (sm_fdr_zero q).symm
  | succ j ih =>
    rw [pow_succ, ih, sm_fdr_mul]
    congr 1
    push_cast
    ring

/-- The integer power of a unit clock at a difference of natural exponents. -/
private theorem sm_zpow_sub {x : FlagArray m n b} (hx : IsUnit x) (a c : ℕ) :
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

private theorem sm_zpow_neg (x : FlagArray m n b) (c : ℕ) :
    formalClockZPow x (-(c : ℤ)) = Ring.inverse x ^ c := by
  unfold formalClockZPow
  have e1 : (-(c : ℤ)).toNat = 0 := by omega
  have e2 : (-(-(c : ℤ))).toNat = c := by omega
  rw [e1, e2, pow_zero, one_mul]

/-- A function eventually analytic at a point where it does not vanish has eventually analytic inverse. -/
private theorem sm_ev_inv {f : (Fin N → ℂ) × ComplexSpace n → ℂ} {z₀ : (Fin N → ℂ) × ComplexSpace n}
    (hf : ∀ᶠ z in nhds z₀, AnalyticAt ℂ f z) (h0 : f z₀ ≠ 0) :
    ∀ᶠ z in nhds z₀, AnalyticAt ℂ (fun y => (f y)⁻¹) z :=
  (hf.and (sm_ev_ne hf h0)).mono fun _ h => h.1.inv h.2

/-- A property holding eventually at the zero slice over the base point holds on a product of a small ball of
small arguments with an open neighbourhood of the complexified base point. -/
private theorem sm_box {Q : (Fin N → ℂ) × ComplexSpace n → Prop}
    (hQ : ∀ᶠ z in nhds ((0 : Fin N → ℂ), complexify b), Q z) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) ρ ×ˢ V, Q y := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hQ
  refine ⟨ε, Metric.ball (complexify b) ε, hε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  intro z hz
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hz.1) (Metric.mem_ball.mp hz.2)

end SmallTermAux

/-- The mixed complex layout is analytic. -/
private theorem sm_layout_analytic (C : MixedCertificate K S) (y : ComplexSpace a) :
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
private theorem sm_cp_eventually (A : PrimitiveFlagMap (.mixed S C) D) :
    ∀ᶠ w in nhds (complexify b), AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) w := by
  have hdom : ∀ j : Fin a, complexify b ∈ ((fastChartData A).bounded j).domain := fun j =>
    ((fastChartData A).bounded j).ball_domain b (Metric.mem_ball_self (fastExtension D).radius_positive)
  have hvals : AnalyticAt ℂ
      (fun w : ComplexSpace n => fun j : Fin a => ((fastChartData A).bounded j).value w) (complexify b) :=
    analyticAt_pi_iff.mpr fun j => ((fastChartData A).bounded j).analytic _ (hdom j)
  have hF : AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) (complexify b) :=
    analyticAt_snd.comp ((sm_layout_analytic C _).comp hvals)
  exact hF.eventually_analyticAt

/-- The exponential of a real analytic germ, as a complex germ. -/
private theorem sm_exp_analytic {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.rexp

/-- The ring inverse of `y` is `x` when `x * y = 1`. -/
private theorem sm_inv_of_mul (x y : FlagArray m n b) (h : x * y = 1) : Ring.inverse y = x := by
  have hu : IsUnit y := isUnit_iff_exists.2 ⟨x, by rw [mul_comm]; exact h, h⟩
  calc Ring.inverse y = Ring.inverse y * (x * y) := by rw [h, mul_one]
    _ = (Ring.inverse y * y) * x := by ring
    _ = x := by rw [Ring.inverse_mul_cancel y hu, one_mul]

/-- The retained clock slot `a_c (1 + θ_c)` is analytic in the small arguments. -/
private theorem sm_clock_analytic {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (c : Fin 2) (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      smallClockSlot g c y.1) z := by
  have h := sm_sum (N := Fintype.card (FastSlotIndex g))
    (fun t (_ : ComplexSpace n) => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1)
    (fun t _ => analyticAt_const) z
  unfold smallClockSlot smallTheta
  exact analyticAt_const.mul h

/-- The formal flag scale `Z_i` is a unit: it is a shift monomial times a nonvanishing background factor. -/
private theorem sm_scale_unit (i : Fin m) : IsUnit (formalScale D i) := by
  have hbg : AnalyticAt ℝ (fun t : Space n => D.background t i) b :=
    analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) i
  have hpos : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t i) : ℝ) : ℂ)) b :=
    sm_exp_analytic hbg
  have hneg : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ)) b :=
    sm_exp_analytic hbg.neg
  have hconst : flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) = 1 := by
    rw [sm_flagConstant_mul hpos hneg]
    have heq : (fun t : Space n => ((Real.exp (D.background t i) : ℝ) : ℂ) *
        ((Real.exp (-D.background t i) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      funext t
      exact_mod_cast (show Real.exp (D.background t i) * Real.exp (-D.background t i) = 1 by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [heq, sm_flagConstant_one]
  have hmon : flagMonomial (b := b) m (-(F.coefficient i)) *
      flagMonomial (b := b) m (F.coefficient i) = 1 := by
    rw [sm_flagMonomial_mul, neg_add_cancel]
    unfold flagMonomial
    rw [exponentOfCoordinates_zero]
    rfl
  have hmul : formalScale D i * (flagMonomial (b := b) m (F.coefficient i) *
      flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) = 1 := by
    unfold formalScale
    calc (flagMonomial (b := b) m (-(F.coefficient i)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ))) *
          (flagMonomial (b := b) m (F.coefficient i) *
            flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)))
        = (flagMonomial (b := b) m (-(F.coefficient i)) * flagMonomial (b := b) m (F.coefficient i)) *
          (flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)) *
            flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ))) := by ring
      _ = 1 := by rw [hmon, hconst, one_mul]
  exact IsUnit.of_mul_eq_one _ hmul

/-- The flag evaluation of a product of eight small-analytic factors is the product of the evaluations. -/
private theorem sm_prod8 {E : FlagChartExtension D} (P : FlagPresentation E)
    {g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (h₁ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₁ z)
    (h₂ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₂ z)
    (h₃ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₃ z)
    (h₄ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₄ z)
    (h₅ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₅ z)
    (h₆ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₆ z)
    (h₇ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₇ z)
    (h₈ : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ g₈ z) :
    P.flagEvaluation (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y * g₆ y * g₇ y * g₈ y) =
      P.flagEvaluation g₁ * P.flagEvaluation g₂ * P.flagEvaluation g₃ * P.flagEvaluation g₄ *
        P.flagEvaluation g₅ * P.flagEvaluation g₆ * P.flagEvaluation g₇ * P.flagEvaluation g₈ := by
  have e2 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y) z := sm_ev_mul h₁ h₂
  have e3 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y) z := sm_ev_mul e2 h₃
  have e4 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y) z := sm_ev_mul e3 h₄
  have e5 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y) z := sm_ev_mul e4 h₅
  have e6 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y * g₆ y) z := sm_ev_mul e5 h₆
  have e7 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y => g₁ y * g₂ y * g₃ y * g₄ y * g₅ y * g₆ y * g₇ y) z := sm_ev_mul e6 h₇
  rw [sm_mul_step P e7 h₈, sm_mul_step P e6 h₇, sm_mul_step P e5 h₆, sm_mul_step P e4 h₅,
    sm_mul_step P e3 h₄, sm_mul_step P e2 h₃, sm_mul_step P h₁ h₂]

/-- The flag evaluation of a small slot term at the coefficient point of the ordinary point is the constant array of its
coefficient along the bounded arguments times the formal monomial of its clock class, at the rates
`(ν, ω · shift - σω)` (`ν` and `σω` only with the charge argument), when the powers of `X` and `λ` add up to the lead
power of the charge argument. Source: `08-mixed.tex:105–127,525–553,691–705`; `07-regular.tex:478–509`. -/
theorem smallSlotTerm_flagEvaluation {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (charge : Bool) (hcharge : charge = true → ν ≠ 0)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (hbO : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) ∈ O)
    (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers) (hc : AnalyticOnNhd ℂ s.1 O)
    (hP : s.2.clock + s.2.lead = if charge then smallLeadPower S ν else 0) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => smallSlotTerm g (fastExtension D) charge s (y, fastCoefficientPoint (fastChartData A) y.2)) =
      flagConstant m (fun t => s.1 (mixedBoundedPoint A t)) *
        clockClassArray A (if charge then ν else 0,
          (smallOmega S : ℝ) * (s.2.shift : ℝ) -
            (if charge then (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) else 0))
          (smallSlotPowersClass s.2) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := small_flagEvaluation g ν hν
  set P := smallBasePres g (fastChartData A) ν hν with hPdef
  have hL : IsUnit (formalClock D (A.clockExpression 0)) :=
    (primary_formalClock_unit A 0 (g.primary_eq 0)).1
  have hW : IsUnit (formalClock D (A.clockExpression 1)) :=
    (primary_formalClock_unit A 1 (g.primary_eq 1)).1
  have hZ0 : IsUnit (formalScale D (g.leadingNode 0)) := sm_scale_unit _
  have hZ1 : IsUnit (formalScale D (g.leadingNode 1)) := sm_scale_unit _
  have hlc : ∀ j, g.leadingCoeff j ≠ 0 := fun j => (g.leading_pos j).ne'
  have hcbdom : complexify b ∈ (fastExtension D).domain :=
    (fastExtension D).ball_domain b (Metric.mem_ball_self (fastExtension D).radius_positive)
  have hcpEv : ∀ᶠ w in nhds (complexify b), AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) w :=
    sm_cp_eventually A
  have hcpO : ∀ᶠ w in nhds (complexify b), fastCoefficientPoint (fastChartData A) w ∈ O :=
    hcpEv.self_of_nhds.continuousAt.eventually_mem (hO.mem_nhds hbO)
  -- factor 1: the coefficient function
  have ev1 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        s.1 (fastCoefficientPoint (fastChartData A) y.2)) z :=
    sm_ev_snd (N := P.count) (φ := fun w => s.1 (fastCoefficientPoint (fastChartData A) w))
      ((hcpEv.and hcpO).mono fun w hw => (hc _ hw.2).comp hw.1)
  -- factor 2: the charge slot
  have ev2 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        if charge then fastSlotAt g y.1 .charge trivial else 1) z :=
    sm_ev_all fun z => by
      cases charge
      · exact analyticAt_const
      · exact sm_coord _ z
  -- factor 3: the shift slot
  have ev3 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 .shift trivial) z :=
    sm_ev_all fun z => sm_coord _ z
  -- factor 4: the clock slot `a_L (1 + θ_L)`
  have ev4 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallClockSlot g 0 y.1) z :=
    sm_ev_all fun z => sm_clock_analytic g 0 z
  -- factor 5: the inverse leading slot of `L`
  have ev5 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 (.leadInverse 0) trivial) z :=
    sm_ev_all fun z => sm_coord _ z
  have hclk : ∀ c : Fin 2, smallClockSlot g c (0 : Fin P.count → ℂ) ≠ 0 := by
    intro c
    have hθ : smallTheta g c (0 : Fin P.count → ℂ) = 0 :=
      Finset.sum_eq_zero fun t _ => mul_zero _
    unfold smallClockSlot
    rw [hθ, add_zero, mul_one]
    exact_mod_cast hlc c
  have hclk0 : smallClockSlot g 0 (0 : Fin P.count → ℂ) ≠ 0 := hclk 0
  have hclk1 : smallClockSlot g 1 (0 : Fin P.count → ℂ) ≠ 0 := hclk 1
  -- factor 6: the slot `1/W`
  have ev6c : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallClockSlot g 1 y.1) z :=
    sm_ev_all fun z => sm_clock_analytic g 1 z
  have ev6 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInvWSlot g y.1) z :=
    sm_ev_mul (sm_ev_inv ev6c hclk1)
      (sm_ev_all (f := fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 (.leadInverse 1) trivial)
        fun z => sm_coord _ z)
  -- factor 7: the inverse ratio
  have hunitAn : ∀ w ∈ (fastExtension D).domain,
      AnalyticAt ℂ (fun w => g.ratioUnit (fastExtension D) w) w := by
    intro w hw
    unfold MixedUnbalancedGeometry.ratioUnit
    exact analyticAt_const.mul
      ((((fastExtension D).background_analytic (g.leadingNode 0) w hw).sub
        ((fastExtension D).background_analytic (g.leadingNode (otherMixedClock 0)) w hw)).sub
        ((fastExtension D).background_analytic g.ratioNode w hw)).cexp
  have hunitEv : ∀ᶠ w in nhds (complexify b),
      AnalyticAt ℂ (fun w => g.ratioUnit (fastExtension D) w) w :=
    Filter.eventually_of_mem ((fastExtension D).domain_open.mem_nhds hcbdom) fun w hw => hunitAn w hw
  have evU : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => g.ratioUnit (fastExtension D) y.2) z :=
    sm_ev_snd (N := P.count) (φ := fun w => g.ratioUnit (fastExtension D) w) hunitEv
  have hunit_ne : g.ratioUnit (fastExtension D) (complexify b) ≠ 0 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (hlc 0) (hlc (otherMixedClock 0))))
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
    fun z => sm_sum _ hnumAn z
  have evDen : ∀ z : (Fin P.count → ℂ) × ComplexSpace n,
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t)) z :=
    fun z => (sm_coord _ z).mul (sm_sum _ hdenAn z)
  have hne5 : g.ratioUnit (fastExtension D) (complexify b) *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexify b) *
        (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) t) ≠ 0 := by
    simp [hunit_ne]
  have ev7 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInverseRatio g (fastExtension D) y) z := by
    unfold smallInverseRatio
    exact sm_ev_div (sm_ev_all evDen) (sm_ev_mul evU (sm_ev_all evNum))
      (sm_ev_ne (sm_ev_mul evU (sm_ev_all evNum)) hne5)
  -- factor 8: the inverse slot `1/L`
  have ev8 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
      AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInvLSlot g y.1) z :=
    sm_ev_mul (sm_ev_all (f := fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 (.leadInverse 0) trivial)
      fun z => sm_coord _ z) (sm_ev_inv ev4 hclk0)
  have pv3 := sm_ev_pow ev3 s.2.shift
  have pv4 := sm_ev_pow ev4 s.2.clock
  have pv5 := sm_ev_pow ev5 s.2.lead
  have pv6 := sm_ev_pow ev6 s.2.invW
  have pv7 := sm_ev_pow ev7 s.2.ratio
  have pv8 := sm_ev_pow ev8 s.2.invL
  have hstep := sm_prod8 P ev1 ev2 pv3 pv4 pv5 pv6 pv7 pv8
  -- values of the eight factors
  have v1 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      s.1 (fastCoefficientPoint (fastChartData A) y.2)) =
      flagConstant m (fun t => s.1 (mixedBoundedPoint A t)) :=
    c7 s.1 (hc _ hbO)
  have v2 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      if charge then fastSlotAt g y.1 .charge trivial else 1) =
      if charge then formalDecayRate D (A.clockExpression 0) ν *
          formalScale D (g.leadingNode 0) ^ smallLeadPower S ν *
          formalDecayRate D (A.clockExpression 1) (-((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)))
        else 1 := by
    cases charge
    · exact sm_flag_one P
    · exact c2 (hcharge rfl)
  have v3 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 .shift trivial) =
      formalDecayRate D (A.clockExpression 1) (smallOmega S : ℝ) := c1
  have v4 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallClockSlot g 0 y.1) =
      formalClock D (A.clockExpression 0) * Ring.inverse (formalScale D (g.leadingNode 0)) := c3
  have v5 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 (.leadInverse 0) trivial) = Ring.inverse (formalScale D (g.leadingNode 0)) := c4 0
  have v6 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInvWSlot g y.1) =
      Ring.inverse (formalClock D (A.clockExpression 1)) := by
    have hfa : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
        AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => (smallClockSlot g 1 y.1)⁻¹) z :=
      sm_ev_inv ev6c hclk1
    have hga : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
        AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 (.leadInverse 1) trivial) z :=
      sm_ev_all (f := fun y : (Fin P.count → ℂ) × ComplexSpace n => fastSlotAt g y.1 (.leadInverse 1) trivial)
        fun z => sm_coord _ z
    have e : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInvWSlot g y.1) =
        P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => (smallClockSlot g 1 y.1)⁻¹) *
          P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
            fastSlotAt g y.1 (.leadInverse 1) trivial) :=
      P.flagEvaluation_mul (sm_sa P hfa) (sm_sa P hga)
    have c5' : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => (smallClockSlot g 1 y.1)⁻¹) =
        formalScale D (g.leadingNode 1) * Ring.inverse (formalClock D (A.clockExpression 1)) := c5
    rw [e, c5', c4 1]
    linear_combination Ring.inverse (formalClock D (A.clockExpression 1)) * Ring.mul_inverse_cancel _ hZ1
  have v7 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
      smallInverseRatio g (fastExtension D) y) =
      formalClock D (A.clockExpression 1) * Ring.inverse (formalClock D (A.clockExpression 0)) := c6
  have v8 : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInvLSlot g y.1) =
      Ring.inverse (formalClock D (A.clockExpression 0)) := by
    have hne0 : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b),
        (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallClockSlot g 0 y.1) z ≠ 0 :=
      sm_ev_ne ev4 hclk0
    obtain ⟨ρ, V, hρ, hV, hb, hall⟩ := sm_box (N := P.count)
      (Q := fun y : (Fin P.count → ℂ) × ComplexSpace n => smallClockSlot g 0 y.1 * (smallClockSlot g 0 y.1)⁻¹ = 1)
      (hne0.mono fun z hz => mul_inv_cancel₀ hz)
    have hinv : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => (smallClockSlot g 0 y.1)⁻¹) =
        Ring.inverse (P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallClockSlot g 0 y.1)) :=
      P.flagEvaluation_inverse (sm_sa P ev4) (sm_sa P (sm_ev_inv ev4 hclk0)) ⟨ρ, V, hρ, hV, hb, hall⟩
    have e : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => smallInvLSlot g y.1) =
        P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
            fastSlotAt g y.1 (.leadInverse 0) trivial) *
          P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => (smallClockSlot g 0 y.1)⁻¹) :=
      P.flagEvaluation_mul (sm_sa P (sm_ev_all (f := fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        fastSlotAt g y.1 (.leadInverse 0) trivial) fun z => sm_coord _ z)) (sm_sa P (sm_ev_inv ev4 hclk0))
    have hmul : (Ring.inverse (formalClock D (A.clockExpression 0)) * formalScale D (g.leadingNode 0)) *
        (formalClock D (A.clockExpression 0) * Ring.inverse (formalScale D (g.leadingNode 0))) = 1 := by
      linear_combination (formalScale D (g.leadingNode 0) * Ring.inverse (formalScale D (g.leadingNode 0))) *
        Ring.mul_inverse_cancel _ hL + Ring.mul_inverse_cancel _ hZ0
    rw [e, hinv, v4, c4 0, sm_inv_of_mul _ _ hmul]
    linear_combination Ring.inverse (formalClock D (A.clockExpression 0)) * Ring.mul_inverse_cancel _ hZ0
  -- assemble the product
  simp only [smallSlotTerm]
  rw [hstep, sm_pow P ev3 s.2.shift, sm_pow P ev4 s.2.clock, sm_pow P ev5 s.2.lead,
    sm_pow P ev6 s.2.invW, sm_pow P ev7 s.2.ratio, sm_pow P ev8 s.2.invL, v1, v2, v3, v4, c4 0, v6, v7, v8]
  unfold clockClassArray smallSlotPowersClass
  dsimp only
  have zL : formalClockZPow (formalClock D (A.clockExpression 0))
      ((s.2.clock : ℤ) - (s.2.ratio : ℤ) - (s.2.invL : ℤ)) =
      formalClock D (A.clockExpression 0) ^ s.2.clock *
        Ring.inverse (formalClock D (A.clockExpression 0)) ^ s.2.ratio *
        Ring.inverse (formalClock D (A.clockExpression 0)) ^ s.2.invL := by
    have e : (s.2.clock : ℤ) - (s.2.ratio : ℤ) - (s.2.invL : ℤ) =
        (s.2.clock : ℤ) - ((s.2.ratio + s.2.invL : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, sm_zpow_sub hL, pow_add]
    ring
  have zW : formalClockZPow (formalClock D (A.clockExpression 1)) ((s.2.ratio : ℤ) - (s.2.invW : ℤ)) =
      formalClock D (A.clockExpression 1) ^ s.2.ratio *
        Ring.inverse (formalClock D (A.clockExpression 1)) ^ s.2.invW :=
    sm_zpow_sub hW _ _
  have hWrate : formalDecayRate D (A.clockExpression 1) ((smallOmega S : ℝ) * (s.2.shift : ℝ)) *
      formalDecayRate D (A.clockExpression 1) (-((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ))) =
      formalDecayRate D (A.clockExpression 1) ((smallOmega S : ℝ) * (s.2.shift : ℝ) -
        (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) := by
    rw [sm_fdr_mul, sub_eq_add_neg]
  rw [sm_fdr_pow, zL, zW]
  cases charge
  · have hP0 : s.2.clock + s.2.lead = 0 := hP.trans (by simp)
    have h0c : s.2.clock = 0 := by omega
    have h0l : s.2.lead = 0 := by omega
    simp only [Bool.false_eq_true, if_false, sub_zero, sm_fdr_zero, h0c, h0l, pow_zero, mul_pow]
    ring
  · rw [if_pos rfl] at hP
    simp only [eq_self_iff_true, if_true]
    rw [← hWrate]
    have hZZ : formalScale D (g.leadingNode 0) * Ring.inverse (formalScale D (g.leadingNode 0)) = 1 :=
      Ring.mul_inverse_cancel _ hZ0
    have e : Ring.inverse (formalScale D (g.leadingNode 0)) ^ s.2.clock *
        Ring.inverse (formalScale D (g.leadingNode 0)) ^ s.2.lead =
        Ring.inverse (formalScale D (g.leadingNode 0)) ^ smallLeadPower S ν := by
      rw [← pow_add, hP]
    have hZP : formalScale D (g.leadingNode 0) ^ smallLeadPower S ν *
        Ring.inverse (formalScale D (g.leadingNode 0)) ^ s.2.clock *
        Ring.inverse (formalScale D (g.leadingNode 0)) ^ s.2.lead = 1 := by
      calc _ = formalScale D (g.leadingNode 0) ^ smallLeadPower S ν *
            (Ring.inverse (formalScale D (g.leadingNode 0)) ^ s.2.clock *
              Ring.inverse (formalScale D (g.leadingNode 0)) ^ s.2.lead) := by ring
        _ = formalScale D (g.leadingNode 0) ^ smallLeadPower S ν *
            Ring.inverse (formalScale D (g.leadingNode 0)) ^ smallLeadPower S ν := by rw [e]
        _ = (formalScale D (g.leadingNode 0) * Ring.inverse (formalScale D (g.leadingNode 0))) ^
            smallLeadPower S ν := by rw [mul_pow]
        _ = 1 := by rw [hZZ, one_pow]
    simp only [mul_pow]
    linear_combination (flagConstant m (fun t => s.1 (mixedBoundedPoint A t)) *
        formalDecayRate D (A.clockExpression 0) ν *
        formalDecayRate D (A.clockExpression 1) ((smallOmega S : ℝ) * (s.2.shift : ℝ)) *
        formalDecayRate D (A.clockExpression 1) (-((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ))) *
        formalClock D (A.clockExpression 0) ^ s.2.clock *
        Ring.inverse (formalClock D (A.clockExpression 1)) ^ s.2.invW *
        formalClock D (A.clockExpression 1) ^ s.2.ratio *
        Ring.inverse (formalClock D (A.clockExpression 0)) ^ s.2.ratio *
        Ring.inverse (formalClock D (A.clockExpression 0)) ^ s.2.invL) * hZP

end Hilbert16.MixedLayers
