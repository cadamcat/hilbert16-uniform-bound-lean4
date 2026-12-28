import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ChargeSeriesTaylor
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Coefficients of flag evaluations of convergent series in small functions

The coefficient at an exponent of the flag evaluation of `h · ∑_κ c_κ ζ^κ`, for small functions `ζ`
vanishing at zero small arguments, is the finite sum of the germs of `c_κ` times the coefficients of
the flag evaluations of `h ζ^κ`; the terms of total degree above the degrees of the exponent fibre
vanish.
Source: `06-additive.tex:1211–1252`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

theorem teCoeff_sum {ι : Type*} (s : Finset ι) (A : ι → FlagArray m n b) (μ : FlagExponent m) :
    (∑ i ∈ s, A i).coeff μ = ∑ i ∈ s, (A i).coeff μ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CoefficientArray.coeff_add, Pi.add_apply, ih]

theorem teCoeff_const_mul (c : Space n → ℂ) (A : FlagArray m n b) (μ : FlagExponent m) :
    (flagConstant m c * A).coeff μ = ordinaryGermAt b c * A.coeff μ := by
  unfold flagConstant
  rw [← CoefficientArray.single_zero_exponent, CoefficientArray.coeff_single_mul, sub_zero]

theorem exists_ball_prod_subset {p : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)} (hU : IsOpen U)
    (h0 : ((0 : Fin p → ℂ), complexify b) ∈ U) :
    ∃ r > 0, Metric.ball (0 : Fin p → ℂ) r ×ˢ Metric.ball (complexify b) r ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ h0
  refine ⟨r, hr, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (by simpa using hy.1) hy.2

/-- The flag evaluation depends only on the function on an open set containing the zero small
arguments over the complexified base point. -/
theorem teEval_congr_open (P : FlagPresentation E) {U : Set ((Fin P.count → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ U)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (h : ∀ y ∈ U, f y = g y) :
    P.flagEvaluation f = P.flagEvaluation g := by
  obtain ⟨r, hr, hsub⟩ := exists_ball_prod_subset hU h0
  exact teEval_congr P hr Metric.isOpen_ball (Metric.mem_ball_self hr) fun y hy => h y (hsub hy)

/-- A function analytic near the zero small arguments and vanishing there has order one in all
small arguments. -/
theorem slotOrder_one_of_zero {p : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf : f (0, w) = 0) : SlotOrder Finset.univ 1 f w := by
  intro γ hγ
  have hγ0 : γ = 0 := by
    funext t
    have h0 : ∑ s, γ s = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h0) t (Finset.mem_univ t)
  rw [hγ0, teTaylor_order_zero]
  exact hf

/-- A product `h ∏ ζ_i^{κ_i}` of analytic functions with `ζ_i` vanishing at zero small arguments has
total order at least `∑ κ_i`. -/
theorem slotOrder_mul_prod_pow {p r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) {ζ : Fin r → (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hζ : ∀ i, AnalyticOnNhd ℂ (ζ i) (Metric.ball 0 ρ ×ˢ V))
    {h : (Fin p → ℂ) × ComplexSpace n → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) (hζ0 : ∀ i, ζ i (0, w) = 0) (κ : Fin r → ℕ) :
    SlotOrder Finset.univ (∑ i, κ i) (fun y => h y * ∏ i, ζ i y ^ κ i) w := by
  have hpow : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      SlotOrder Finset.univ (κ i) (fun y => ζ i y ^ κ i) w := by
    intro i _
    have := SlotOrder.pow hρ hV (hζ i) hw (slotOrder_one_of_zero (hζ0 i)) (κ i)
    simpa using this
  have hprod := slotOrder_prod hρ hV Finset.univ (f := fun i y => ζ i y ^ κ i) (N := κ)
    (fun i _ y hy => (hζ i y hy).pow (κ i)) hw hpow
  have hm := SlotOrder.mul hρ hV hh
    (fun y hy => Finset.analyticAt_fun_prod _ fun i _ => (hζ i y hy).pow (κ i)) hw
    (slotOrder_zero Finset.univ h w) hprod
  simpa using hm

/-- Below the total degrees of the fibre of an exponent, the coefficient of the flag evaluation of
`h ∏ ζ_i^{κ_i}` vanishes. -/
theorem flagEvaluation_coeff_mul_prod_pow_eq_zero (P : FlagPresentation E) {r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) {V : Set (ComplexSpace n)} (hV : IsOpen V) (hbV : complexify b ∈ V)
    {ζ : Fin r → (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hζ : ∀ i, AnalyticOnNhd ℂ (ζ i) (Metric.ball 0 ρ ×ˢ V)) (hζ0 : ∀ i w, ζ i (0, w) = 0)
    {h : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 ρ ×ˢ V))
    {μ : FlagExponent m} (κ : Fin r → ℕ)
    (hκ : ∀ β, P.productExponent β = μ → ∑ t, β t < ∑ i, κ i) :
    (P.flagEvaluation (fun y => h y * ∏ i, ζ i y ^ κ i)).coeff μ = 0 := by
  apply teEval_coeff_eq_zero_of_slotOrder P (T := Finset.univ) (N := ∑ i, κ i)
  · filter_upwards [teComplexify_eventually hV hbV] with t ht
    exact slotOrder_mul_prod_pow hρ hV hζ hh ht (fun i => hζ0 i _) κ
  · exact hκ

/-- The coefficient at an exponent of the flag evaluation of `h · ∑_κ c_κ ζ^κ` is the finite sum over
`κ` with every `κ_i < N` of the germs of `c_κ` times the coefficients of the flag evaluations of
`h ζ^κ`, for any `N` above the total degrees of the fibre of the exponent. -/
theorem flagEvaluation_coeff_mul_chargeSeries (P : FlagPresentation E) {r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) {V : Set (ComplexSpace n)} (hV : IsOpen V) (hbV : complexify b ∈ V)
    {ζ : Fin r → (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hζ : ∀ i, AnalyticOnNhd ℂ (ζ i) (Metric.ball 0 ρ ×ˢ V)) (hζ0 : ∀ i w, ζ i (0, w) = 0)
    {h : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 ρ ×ˢ V))
    {c : (Fin r → ℕ) → ComplexSpace n → ℂ} (hca : ∀ κ, AnalyticOnNhd ℂ (c κ) V) {M R : ℝ}
    (hR : 0 < R) (hc : ∀ κ, ∀ w ∈ V, ‖c κ w‖ ≤ M / R ^ (∑ i, κ i))
    (hsmall : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, ∀ i, ‖ζ i y‖ < R / 2)
    (hfa : AnalyticOnNhd ℂ (fun y => h y * chargeSeries (fun κ => c κ y.2) (fun i => ζ i y))
      (Metric.ball 0 ρ ×ˢ V))
    {μ : FlagExponent m} {N : ℕ} (hN : ∀ β, P.productExponent β = μ → ∑ t, β t < N) :
    (P.flagEvaluation (fun y => h y * chargeSeries (fun κ => c κ y.2) (fun i => ζ i y))).coeff μ =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin r => Finset.range N),
        ordinaryGermAt b (fun t => c κ (complexify t)) *
          (P.flagEvaluation (fun y => h y * ∏ i, ζ i y ^ κ i)).coeff μ := by
  classical
  set S := Fintype.piFinset (fun _ : Fin r => Finset.range N)
  have hU : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hterm : ∀ κ, AnalyticOnNhd ℂ (fun y => c κ y.2 * (h y * ∏ i, ζ i y ^ κ i))
      (Metric.ball 0 ρ ×ˢ V) := fun κ y hy =>
    ((hca κ y.2 hy.2).comp analyticAt_snd).mul
      ((hh y hy).mul (Finset.analyticAt_fun_prod _ fun i _ => (hζ i y hy).pow (κ i)))
  have sa : ∀ {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ},
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V) → P.SmallAnalytic f :=
    fun hf => ⟨ρ, V, hρ, hV, hbV, hf⟩
  have hcongr : (P.flagEvaluation (fun y => h y * chargeSeries (fun κ => c κ y.2)
        (fun i => ζ i y))).coeff μ =
      (P.flagEvaluation (fun y => ∑ κ ∈ S, c κ y.2 * (h y * ∏ i, ζ i y ^ κ i))).coeff μ := by
    apply teEval_coeff_congr
    intro β hβ
    unfold FlagPresentation.smallCoeffGerm
    apply teGerm_congr
    filter_upwards [teComplexify_eventually hV hbV] with t ht
    have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V :=
      ⟨Metric.mem_ball_self hρ, ht⟩
    rw [smallTaylorCoeff_mul_chargeSeries hρ hV hζ hζ0 hh hca hR hc hsmall hfa ht N (hN β hβ),
      teTaylor_sum S (fun κ y => c κ y.2 * (h y * ∏ i, ζ i y ^ κ i)) _ β
        (fun κ _ => hterm κ _ hmem)]
  rw [hcongr, teEval_sum P S (fun κ _ => sa (hterm κ)), teCoeff_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hord : P.SmallAnalytic (fun y => c κ y.2) :=
    teSA_ordinary P (c κ) hV hbV (hca κ)
  rw [P.flagEvaluation_mul (f := fun y => c κ y.2) (g := fun y => h y * ∏ i, ζ i y ^ κ i) hord
      (sa fun y hy => (hh y hy).mul
      (Finset.analyticAt_fun_prod _ fun i _ => (hζ i y hy).pow (κ i))),
    teEval_ordinary, teCoeff_const_mul]

end Hilbert16.AdditiveA
