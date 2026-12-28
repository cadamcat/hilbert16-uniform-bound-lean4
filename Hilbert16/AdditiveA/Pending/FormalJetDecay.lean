import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Decay of differences of admissible formal truncations -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A}

private theorem logWeight_pow_div_tendsto_zero {q : ℝ} (hq : 1 < q) (n : ℕ) :
    Tendsto (fun t : ℝ => logWeight q t ^ n / t) atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ => Real.log t ^ n / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖logWeight q t ^ n / t‖ ≤ 2 ^ n * (Real.log t ^ n / t) := by
    filter_upwards [eventually_ge_atTop q,
      (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with t ht hlt
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht
    have hq0 : 0 < q := by linarith
    have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    have hlogdiv : Real.log (t / q) = Real.log t - Real.log q :=
      Real.log_div ht0.ne' hq0.ne'
    have hweight_nonneg : 0 ≤ logWeight q t :=
      zero_le_one.trans (one_le_logWeight hq0 ht)
    have hweight_le : logWeight q t ≤ 2 * Real.log t := by
      unfold logWeight
      rw [hlogdiv]
      linarith
    have hp := pow_le_pow_left₀ hweight_nonneg hweight_le n
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hweight_nonneg _) ht0.le)]
    calc logWeight q t ^ n / t ≤ (2 * Real.log t) ^ n / t :=
            div_le_div_of_nonneg_right hp ht0.le
      _ = 2 ^ n * (Real.log t ^ n / t) := by rw [mul_pow]; ring
  have hcmp : Tendsto (fun t : ℝ => 2 ^ n * (Real.log t ^ n / t)) atTop (𝓝 0) :=
    by simpa using hlog.const_mul (2 ^ n)
  exact squeeze_zero_norm' hbound hcmp

private theorem tendsto_rpow_mul_logWeight_pow {q a : ℝ} (hq : 1 < q) (ha : a < -1)
    (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ a * logWeight q t ^ n) atTop (𝓝 0) := by
  have ha' : a + 1 < 0 := by linarith
  have hpow : Tendsto (fun t : ℝ => t ^ (a + 1)) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (y := -(a + 1)) (by linarith)
  have hlog := logWeight_pow_div_tendsto_zero hq n
  have hmul : Tendsto (fun t : ℝ => t ^ (a + 1) * (logWeight q t ^ n / t)) atTop (𝓝 0) :=
    by simpa using hpow.mul hlog
  refine (tendsto_congr' ?_).2 hmul
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht0 := ne_of_gt ht
  field_simp [ht0]
  calc
    t ^ a * logWeight q t ^ n * t = (t ^ a * t) * logWeight q t ^ n := by ring
    _ = t ^ (a + 1) * logWeight q t ^ n := by
      rw [show t ^ a * t = t ^ a * t ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [Real.rpow_add ht]
    _ = logWeight q t ^ n * t ^ (a + 1) := by ring

private theorem formalRadialWordJet_eq_formalWordJet
    {i k J : ℕ} {q w : ℝ} {word : List (Fin (S.count + 1 + p))}
    {z : ComplexSpace (S.count + 1 + p)} (C : RadialSlowCoefficients A B D)
    (hik : i ≤ k) (hk : k ≤ length) (hq : 0 < q) (hqw : q ≤ w)
    (hz : z ∈ C.zeroProfileBox) :
    formalRadialWordJet B i k J word q w z =
      complexProfileJet word (formalWord B i k J q w) (zeroPositiveArguments S z) := by
  unfold formalRadialWordJet
  exact complexProfileJet_congr (isOpen_coefBox C w)
    (fun y hy => radialWordPartial_eq C hik hk J hq hqw le_rfl hy) word _
    (zeroPos_mem_box C hz w)

private theorem formalWordJet_eq_sum
    {i k J : ℕ} {q w : ℝ} {word : List (Fin (S.count + 1 + p))}
    {z : ComplexSpace (S.count + 1 + p)} (C : RadialSlowCoefficients A B D)
    (hik : i ≤ k) (hk : k ≤ length) (hq : 0 < q) (hqw : q ≤ w)
    (hz : z ∈ C.box w) :
    complexProfileJet word (formalWord B i k J q w) z =
      ∑ j ∈ Finset.range J,
        radialPower (slowWordDegree A.degree i k - j) w *
          complexProfileJet word (formalTerm B i k j q w) z := by
  have hU := isOpen_coefBox C w
  have hT : ∀ j, AnalyticOnNhd ℂ (formalTerm B i k j q w) (C.box w) :=
    fun j => analyticOnNhd_formalTerm C hik hk j hq hqw le_rfl
  unfold formalWord
  rw [complexProfileJet_sum hU _
    (fun j _ => analyticOnNhd_const.mul (hT j)) word hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact complexProfileJet_const_mul hU (hT j) _ word z hz

private theorem norm_formalWordJetTerm_le
    {i k j : ℕ} {q w : ℝ} {word : List (Fin (S.count + 1 + p))}
    {z : ComplexSpace (S.count + 1 + p)} (C : RadialSlowCoefficients A B D)
    (hik : i ≤ k) (hk : k ≤ length) (hq : 0 < q) (hqw : q ≤ w)
    (hword : word.length ≤ D) (hz : z ∈ C.box w) :
    ‖radialPower (slowWordDegree A.degree i k - j) w *
        complexProfileJet word (formalTerm B i k j q w) z‖ ≤
      formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
        (w ^ ((slowWordDegree A.degree i k : ℝ) +
          (radialJetWeight S word : ℝ) - j) * logWeight q w ^ length) := by
  have hq0 : 0 < q := by linarith [C.threshold_large, hq]
  have hw : 0 < w := hq0.trans_le hqw
  rw [norm_mul, norm_radialPower _ hw]
  have hbound := norm_jet_formalTerm_le C hik hk j hq hqw le_rfl hword hz
  have hpow : w ^ (((slowWordDegree A.degree i k - j : ℚ) : ℝ)) *
      w ^ (radialJetWeight S word : ℝ) =
        w ^ ((slowWordDegree A.degree i k : ℝ) +
          (radialJetWeight S word : ℝ) - j) := by
    rw [← Real.rpow_add hw]
    congr 1
    push_cast
    ring
  calc w ^ (((slowWordDegree A.degree i k - j : ℚ) : ℝ)) *
        ‖complexProfileJet word (formalTerm B i k j q w) z‖ ≤
      w ^ (((slowWordDegree A.degree i k - j : ℚ) : ℝ)) *
        (formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
          (w ^ (radialJetWeight S word : ℝ) * logWeight q w ^ length)) := by
            gcongr
    _ = formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
        ((w ^ (((slowWordDegree A.degree i k - j : ℚ) : ℝ)) *
          w ^ (radialJetWeight S word : ℝ)) * logWeight q w ^ length) := by ring
    _ = formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
        (w ^ ((slowWordDegree A.degree i k : ℝ) +
          (radialJetWeight S word : ℝ) - j) * logWeight q w ^ length) := by rw [hpow]

private theorem formalJetDifference_tendsto_of_le
    (C : RadialSlowCoefficients A B D) {i k J₁ J₂ : ℕ}
    (hik : i ≤ k) (hk : k ≤ length)
    (h₁ : InfiniteResidualOrder A D J₁) (h₁₂ : J₁ ≤ J₂)
    {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {q : ℝ} (hq : C.threshold < q)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) :
    Tendsto (fun w => formalRadialWordJet B i k J₁ word q w z -
      formalRadialWordJet B i k J₂ word q w z) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith [C.threshold_large, hq]
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  let T : ℕ → ℝ → ℂ := fun j t =>
    radialPower (slowWordDegree A.degree i k - j) t *
      complexProfileJet word (formalTerm B i k j q t) (zeroPositiveArguments S z)
  have hformula : ∀ t, q ≤ t →
      formalRadialWordJet B i k J₁ word q t z -
          formalRadialWordJet B i k J₂ word q t z =
        -∑ j ∈ Finset.Ico J₁ J₂, T j t := by
    intro t ht
    have hbox : zeroPositiveArguments S z ∈ C.box t := zeroPos_mem_box C hz t
    calc
      formalRadialWordJet B i k J₁ word q t z -
          formalRadialWordJet B i k J₂ word q t z =
        complexProfileJet word (formalWord B i k J₁ q t) (zeroPositiveArguments S z) -
          complexProfileJet word (formalWord B i k J₂ q t) (zeroPositiveArguments S z) := by
            rw [formalRadialWordJet_eq_formalWordJet C hik hk hq0 ht hz,
              formalRadialWordJet_eq_formalWordJet C hik hk hq0 ht hz]
      _ = (∑ j ∈ Finset.range J₁, T j t) -
          (∑ j ∈ Finset.range J₂, T j t) := by
            rw [formalWordJet_eq_sum C hik hk hq0 ht hbox,
              formalWordJet_eq_sum C hik hk hq0 ht hbox]
      _ = -∑ j ∈ Finset.Ico J₁ J₂, T j t := by
            have hs := Finset.sum_Ico_eq_sub (fun j => T j t) h₁₂
            calc
              _ = -(∑ j ∈ Finset.range J₂, T j t -
                    ∑ j ∈ Finset.range J₁, T j t) := by ring
              _ = _ := by rw [← hs]
  have hterm : ∀ j ∈ Finset.Ico J₁ J₂,
      Tendsto (fun t : ℝ => T j t) atTop (𝓝 (0 : ℂ)) := by
    intro j hj
    have horder :
        1 + (slowWordDegree A.degree i k : ℝ) +
          (radialJetWeight S word : ℝ) < (J₁ : ℝ) :=
      h₁ i k (by omega) hk word hword
    have hjlower : (J₁ : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hexp : (slowWordDegree A.degree i k : ℝ) +
        (radialJetWeight S word : ℝ) - (j : ℝ) < -1 := by
      have := lt_of_lt_of_le horder hjlower
      linarith
    have hdecay := tendsto_rpow_mul_logWeight_pow (q := q)
      (a := (slowWordDegree A.degree i k : ℝ) +
        (radialJetWeight S word : ℝ) - (j : ℝ)) hq1 hexp length
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖T j t‖ ≤ formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
          (t ^ ((slowWordDegree A.degree i k : ℝ) +
            (radialJetWeight S word : ℝ) - (j : ℝ)) * logWeight q t ^ length) := by
      filter_upwards [eventually_ge_atTop q] with t ht
      simpa [T] using norm_formalWordJetTerm_le C hik hk hq0 ht hword
        (zeroPos_mem_box C hz t)
    have hboundLim : Tendsto (fun t : ℝ =>
        formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
          (t ^ ((slowWordDegree A.degree i k : ℝ) +
            (radialJetWeight S word : ℝ) - (j : ℝ)) * logWeight q t ^ length))
        atTop (𝓝 0) := by
      simpa using hdecay.const_mul (formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)))
    exact squeeze_zero_norm' hbound hboundLim
  have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.Ico J₁ J₂, T j t)
      atTop (𝓝 (0 : ℂ)) := by
    simpa using tendsto_finsetSum (Finset.Ico J₁ J₂) hterm
  have heq : (fun t : ℝ => formalRadialWordJet B i k J₁ word q t z -
      formalRadialWordJet B i k J₂ word q t z) =ᶠ[atTop]
      (fun t => -∑ j ∈ Finset.Ico J₁ J₂, T j t) := by
    filter_upwards [eventually_ge_atTop q] with t ht
    exact hformula t ht
  simpa using (tendsto_congr' heq).2 hsum.neg

private theorem formalJetDifference_tendsto
    (C : RadialSlowCoefficients A B D) {i k J₁ J₂ : ℕ}
    (hik : i ≤ k) (hk : k ≤ length)
    (h₁ : InfiniteResidualOrder A D J₁) (h₂ : InfiniteResidualOrder A D J₂)
    {word : List (Fin (S.count + 1 + p))} (hword : word.length ≤ D)
    {q : ℝ} (hq : C.threshold < q)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) :
    Tendsto (fun w => formalRadialWordJet B i k J₁ word q w z -
      formalRadialWordJet B i k J₂ word q w z) atTop (𝓝 0) := by
  by_cases h : J₁ ≤ J₂
  · exact formalJetDifference_tendsto_of_le C hik hk h₁ h hword hq hz
  · have h' : J₂ ≤ J₁ := by omega
    have hs := formalJetDifference_tendsto_of_le C (i := i) (k := k)
      (J₁ := J₂) (J₂ := J₁) hik hk h₂ h' hword hq hz
    simpa only [neg_sub, neg_zero] using hs.neg

private theorem norm_formalWordJetDifference_le
    (C : RadialSlowCoefficients A B D) {i k J₁ J₂ : ℕ}
    (hik : i ≤ k) (hk : k ≤ length) {q t : ℝ} (hq : 1 < q) (hqt : q ≤ t)
    (h₁₂ : J₁ ≤ J₂) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box t) :
    ‖complexProfileJet word (fun x => formalWord B i k J₁ q t x -
        formalWord B i k J₂ q t x) z‖ ≤
      (∑ j ∈ Finset.Ico J₁ J₂,
        formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ))) *
        (t ^ ((slowWordDegree A.degree i k : ℝ) +
          (radialJetWeight S word : ℝ) - J₁) * logWeight q t ^ length) := by
  have hq0 : 0 < q := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hU := isOpen_coefBox C t
  have hF₁ := analyticOnNhd_formalWord C hik hk J₁ hq0 hqt le_rfl
  have hF₂ := analyticOnNhd_formalWord C hik hk J₂ hq0 hqt le_rfl
  have htail : complexProfileJet word
      (fun x => formalWord B i k J₁ q t x - formalWord B i k J₂ q t x) z =
      -∑ j ∈ Finset.Ico J₁ J₂,
        radialPower (slowWordDegree A.degree i k - j) t *
          complexProfileJet word (formalTerm B i k j q t) z := by
    rw [complexProfileJet_sub hU hF₁ hF₂ word hz,
      formalWordJet_eq_sum C hik hk hq0 hqt hz,
      formalWordJet_eq_sum C hik hk hq0 hqt hz]
    have hs := Finset.sum_Ico_eq_sub (fun j =>
      radialPower (slowWordDegree A.degree i k - j) t *
        complexProfileJet word (formalTerm B i k j q t) z) h₁₂
    calc
      _ = -(∑ j ∈ Finset.range J₂,
            radialPower (slowWordDegree A.degree i k - j) t *
              complexProfileJet word (formalTerm B i k j q t) z -
            ∑ j ∈ Finset.range J₁,
            radialPower (slowWordDegree A.degree i k - j) t *
              complexProfileJet word (formalTerm B i k j q t) z) := by ring
      _ = _ := by rw [← hs]
  have hterm : ∀ j ∈ Finset.Ico J₁ J₂,
      ‖radialPower (slowWordDegree A.degree i k - j) t *
        complexProfileJet word (formalTerm B i k j q t) z‖ ≤
        (formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ))) *
          (t ^ ((slowWordDegree A.degree i k : ℝ) +
            (radialJetWeight S word : ℝ) - J₁) * logWeight q t ^ length) := by
    intro j hj
    have hbase := norm_formalWordJetTerm_le C (i := i) (k := k) (j := j)
      hik hk hq0 hqt hword hz
    have hjlower : J₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hexp : (slowWordDegree A.degree i k : ℝ) +
        (radialJetWeight S word : ℝ) - (j : ℝ) ≤
        (slowWordDegree A.degree i k : ℝ) +
          (radialJetWeight S word : ℝ) - (J₁ : ℝ) := by
      have hjreal : (J₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjlower
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le ht1 hexp
    have hlog : 0 ≤ logWeight q t ^ length :=
      pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hqt)) _
    have hK : 0 ≤ formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) := by
      have hFC := formalConst_nonneg C
      have hB := B.constant_positive
      positivity
    calc _ ≤ (formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ))) *
          (t ^ ((slowWordDegree A.degree i k : ℝ) +
            (radialJetWeight S word : ℝ) - (j : ℝ)) * logWeight q t ^ length) := hbase
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow hlog) hK
  rw [htail, norm_neg]
  calc ‖∑ j ∈ Finset.Ico J₁ J₂,
        radialPower (slowWordDegree A.degree i k - j) t *
          complexProfileJet word (formalTerm B i k j q t) z‖ ≤
        ∑ j ∈ Finset.Ico J₁ J₂,
          (formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ))) *
            (t ^ ((slowWordDegree A.degree i k : ℝ) +
              (radialJetWeight S word : ℝ) - J₁) * logWeight q t ^ length) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = _ := by rw [Finset.sum_mul]

private theorem paramAnalytic_formalWordDeriv
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ) {q R : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) :
    ParamAnalytic (C.box R) (fun s z => formalWordDeriv B e k J q s z) q R := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hF := paramAnalytic_formalWord C (i := e.val + 1) (k := k) (by omega) hk J hq0
    (R := R)
  have h1 := paramAnalytic_radialIntegrand C hq hR e hF
  have h2 := paramAnalytic_formalResidual C e hek hk J hq hR
  have heq : ∀ s z, formalWordDeriv B e k J q s z =
      radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) s z -
        formalResidual C e k J q R s z := by
    intro s z
    rw [← formalResidual_eq C e hek J q R s z]
    ring
  refine ⟨?_, ?_⟩
  · intro s hs
    have hfun : formalWordDeriv B e k J q s = fun z =>
        radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) s z -
          formalResidual C e k J q R s z := funext (heq s)
    rw [hfun]
    exact (h1.analytic s hs).sub (h2.analytic s hs)
  · have hfun : (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
        formalWordDeriv B e k J q x.1 x.2) = fun x =>
        radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) x.1 x.2 -
          formalResidual C e k J q R x.1 x.2 := by
      funext x
      exact heq x.1 x.2
    rw [hfun]
    exact h1.continuous.sub h2.continuous

private theorem formalJetDerivative_eq_radialIntegrand
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q R t : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) (ht : t ∈ Icc q R)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) :
    formalJetDerivative B e k J word q t z =
      complexProfileJet word
        (radialIntegrand C q R e (fun s y => formalWord B (e.val + 1) k J q s y) t)
        (zeroPositiveArguments S z) -
      complexProfileJet word (formalResidual C e k J q R t) (zeroPositiveArguments S z) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hF := paramAnalytic_formalWord C (i := e.val + 1) (k := k) (by omega) hk J hq0
    (R := R)
  have h1 := paramAnalytic_radialIntegrand C hq hR e hF
  have h2 := paramAnalytic_formalResidual C e hek hk J hq hR
  have heq : formalWordDeriv B e k J q t = fun y =>
      radialIntegrand C q R e (fun s y => formalWord B (e.val + 1) k J q s y) t y -
        formalResidual C e k J q R t y := by
    funext y
    rw [← formalResidual_eq C e hek J q R t y]
    ring
  have hzR := zeroPos_mem_box C hz R
  unfold formalJetDerivative
  rw [heq, complexProfileJet_sub (isOpen_coefBox C R)
    (h1.analytic t ht) (h2.analytic t ht) word hzR]

set_option maxHeartbeats 1000000 in
private theorem formalJetDerivativeDifference_integrableOn_of_le
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k J₁ J₂ : ℕ}
    (hek : e.val < k) (hk : k ≤ length)
    (h₁ : InfiniteResidualOrder A D J₁) (h₁₂ : J₁ ≤ J₂)
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D)
    {q : ℝ} (hq : C.threshold < q) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.zeroProfileBox) :
    IntegrableOn (fun t => formalJetDerivative B e k J₁ word q t z -
      formalJetDerivative B e k J₂ word q t z) (Ioi q) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  let β : ℝ := (slowWordDegree A.degree e.val k : ℝ) +
    (radialJetWeight S word : ℝ)
  let a : ℝ := β - J₁ - 1
  have horder : 1 + β < (J₁ : ℝ) := by
    have h := h₁ e.val k (by omega) hk word hword
    dsimp [β]
    linarith [h]
  have ha : a < -2 := by
    dsimp [a]
    linarith
  let X : ℝ := ∑ j ∈ Finset.Ico J₁ J₂,
    formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ))
  let Kᵣ : ℝ := 2 ^ D * C.constant * X
  let Kₛ : ℕ → ℝ := fun J =>
    2 ^ D * formalConst C * errorBase C ^ (J + 1) * (J.factorial : ℝ)
  let K : ℝ := Kᵣ + Kₛ J₁ + Kₛ J₂
  have hX : 0 ≤ X := by
    dsimp [X]
    apply Finset.sum_nonneg
    intro j hj
    have hFC := formalConst_nonneg C
    have hB := B.constant_positive
    positivity
  have hKᵣ : 0 ≤ Kᵣ := by
    have hC := C.constant_positive
    positivity
  have hKₛ : ∀ J, 0 ≤ Kₛ J := by
    intro J
    have hFC := formalConst_nonneg C
    have hE := one_le_errorBase C
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (add_nonneg hKᵣ (hKₛ J₁)) (hKₛ J₂)
  have hlog : Tendsto (fun t : ℝ => logWeight q t ^ length / t) atTop (𝓝 0) :=
    logWeight_pow_div_tendsto_zero hq1 length
  have hlogEv : ∀ᶠ t : ℝ in atTop, logWeight q t ^ length / t ≤ 1 := by
    exact (hlog.eventually (Iio_mem_nhds (by norm_num))).mono fun t ht => le_of_lt ht
  obtain ⟨Tlog, hTlog⟩ := eventually_atTop.1 hlogEv
  let Tcut : ℝ := max (4 * q + 1)
    (max q ((J₁ : ℝ) / C.cutoff + (J₂ : ℝ) / C.cutoff))
  have hTcut_q : q ≤ Tcut := by
    dsimp [Tcut]
    exact (le_max_left q _).trans (le_max_right _ _)
  have hTcut_4q : 4 * q < Tcut := by
    dsimp [Tcut]
    exact (by linarith : 4 * q < 4 * q + 1).trans_le (le_max_left _ _)
  have hdiv₁nonneg : 0 ≤ (J₁ : ℝ) / C.cutoff :=
    div_nonneg (Nat.cast_nonneg _) C.cutoff_positive.le
  have hdiv₂nonneg : 0 ≤ (J₂ : ℝ) / C.cutoff :=
    div_nonneg (Nat.cast_nonneg _) C.cutoff_positive.le
  have hTcut_div₁ : (J₁ : ℝ) / C.cutoff ≤ Tcut := by
    dsimp [Tcut]
    exact (le_add_of_nonneg_right hdiv₂nonneg).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hTcut_div₂ : (J₂ : ℝ) / C.cutoff ≤ Tcut := by
    dsimp [Tcut]
    exact (le_add_of_nonneg_left hdiv₁nonneg).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let T : ℝ := max Tcut Tlog
  have hqT : q ≤ T := hTcut_q.trans (le_max_left _ _)
  have hTcutT : Tcut ≤ T := le_max_left _ _
  have hTlogT : Tlog ≤ T := le_max_right _ _
  have hTpos : 0 < T := hq0.trans_le hqT
  have hcutoff_mul : ∀ (J : ℕ) (ρ : ℝ), (J : ℝ) / C.cutoff ≤ ρ →
      (J : ℝ) ≤ C.cutoff * ρ := by
    intro J ρ hρ
    calc
      (J : ℝ) = C.cutoff * ((J : ℝ) / C.cutoff) := by
        field_simp [ne_of_gt C.cutoff_positive]
      _ ≤ C.cutoff * ρ := mul_le_mul_of_nonneg_left hρ C.cutoff_positive.le
  let f : ℝ → ℂ := fun t =>
    formalJetDerivative B e k J₁ word q t z - formalJetDerivative B e k J₂ word q t z
  let R₀ : ℝ := max (T + 1) (4 * q + 1)
  have hR₀ : 4 * q < R₀ := by
    dsimp [R₀]
    exact (by linarith : 4 * q < 4 * q + 1).trans_le (le_max_right _ _)
  have hTR₀ : T ≤ R₀ := by
    dsimp [R₀]
    exact (by linarith : T ≤ T + 1).trans (le_max_left _ _)
  have hqR₀ : q ≤ R₀ := hqT.trans hTR₀
  let z₀ : ComplexSpace (S.count + 1 + p) := zeroPositiveArguments S z
  have hz₀ : z₀ ∈ C.box R₀ := zeroPos_mem_box C hz R₀
  have hPA₁ := paramAnalytic_formalWordDeriv C e hek hk J₁ hq hR₀
  have hPA₂ := paramAnalytic_formalWordDeriv C e hek hk J₂ hq hR₀
  obtain ⟨δ₁, hδ₁, hball₁, M₁, hM₁⟩ := hPA₁.local_bound (isOpen_coefBox C R₀) hz₀
  obtain ⟨δ₂, hδ₂, hball₂, M₂, hM₂⟩ := hPA₂.local_bound (isOpen_coefBox C R₀) hz₀
  have hjet₁ : ∀ t ∈ Icc q R₀,
      ‖complexProfileJet word (formalWordDeriv B e k J₁ q t) z₀‖ ≤
        M₁ * ((word.length : ℝ) / (δ₁ / 2)) ^ word.length := by
    intro t ht
    exact hPA₁.jet_bound hδ₁ hball₁ hM₁ word ht
      (Metric.mem_closedBall_self (by positivity))
  have hjet₂ : ∀ t ∈ Icc q R₀,
      ‖complexProfileJet word (formalWordDeriv B e k J₂ q t) z₀‖ ≤
        M₂ * ((word.length : ℝ) / (δ₂ / 2)) ^ word.length := by
    intro t ht
    exact hPA₂.jet_bound hδ₂ hball₂ hM₂ word ht
      (Metric.mem_closedBall_self (by positivity))
  have hM₁nonneg : 0 ≤ M₁ := by
    have h := hM₁ q ⟨le_rfl, hqR₀⟩ z₀ (Metric.mem_closedBall_self hδ₁.le)
    exact le_trans (norm_nonneg _) h
  have hM₂nonneg : 0 ≤ M₂ := by
    have h := hM₂ q ⟨le_rfl, hqR₀⟩ z₀ (Metric.mem_closedBall_self hδ₂.le)
    exact le_trans (norm_nonneg _) h
  have hfac₁ : 0 ≤ ((word.length : ℝ) / (δ₁ / 2)) ^ word.length := by positivity
  have hfac₂ : 0 ≤ ((word.length : ℝ) / (δ₂ / 2)) ^ word.length := by positivity
  let M₀ : ℝ := M₁ * ((word.length : ℝ) / (δ₁ / 2)) ^ word.length +
    M₂ * ((word.length : ℝ) / (δ₂ / 2)) ^ word.length
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hAESM₁ : AEStronglyMeasurable
      (fun t => formalJetDerivative B e k J₁ word q t z) (volume.restrict (Ioc q T)) := by
    have hbase := hPA₁.aestronglyMeasurable_jet (isOpen_coefBox C R₀) hqR₀ word hz₀
    rw [uIoc_of_le hqR₀] at hbase
    have hsub : Ioc q T ⊆ Ioc q R₀ := Ioc_subset_Ioc le_rfl hTR₀
    have hbase' := hbase.mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa [formalJetDerivative, z₀] using hbase'
  have hAESM₂ : AEStronglyMeasurable
      (fun t => formalJetDerivative B e k J₂ word q t z) (volume.restrict (Ioc q T)) := by
    have hbase := hPA₂.aestronglyMeasurable_jet (isOpen_coefBox C R₀) hqR₀ word hz₀
    rw [uIoc_of_le hqR₀] at hbase
    have hsub : Ioc q T ⊆ Ioc q R₀ := Ioc_subset_Ioc le_rfl hTR₀
    have hbase' := hbase.mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa [formalJetDerivative, z₀] using hbase'
  have hAESM₀ : AEStronglyMeasurable f (volume.restrict (Ioc q T)) := by
    have hEq : (fun t => formalJetDerivative B e k J₁ word q t z) -
        (fun t => formalJetDerivative B e k J₂ word q t z) =ᵐ[volume.restrict (Ioc q T)] f := by
      filter_upwards [] with t
      rfl
    exact (hAESM₁.sub hAESM₂).congr hEq
  have hbound₀ : ∀ t ∈ Ioc q T, ‖f t‖ ≤ M₀ := by
    intro t ht
    have htR₀ : t ∈ Icc q R₀ := ⟨le_of_lt ht.1, ht.2.trans hTR₀⟩
    have h1 := hjet₁ t htR₀
    have h2 := hjet₂ t htR₀
    dsimp [f, M₀]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hcompact : IntegrableOn f (Ioc q T) :=
    IntegrableOn.of_bound measure_Ioc_lt_top hAESM₀ M₀
      (ae_restrict_of_forall_mem measurableSet_Ioc hbound₀)
  have hpointLog : ∀ t ∈ Ioi T,
      ‖f t‖ ≤ K * (t ^ a * logWeight q t ^ length) := by
    intro t htT
    have htq : q ≤ t := hqT.trans (le_of_lt htT)
    have ht1 : 1 ≤ t := hq1.le.trans htq
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht1
    have hdiv₁t : (J₁ : ℝ) / C.cutoff ≤ t :=
      (hTcut_div₁.trans hTcutT).trans (le_of_lt htT)
    have hdiv₂t : (J₂ : ℝ) / C.cutoff ≤ t :=
      (hTcut_div₂.trans hTcutT).trans (le_of_lt htT)
    let R : ℝ := max (t + 1) (4 * q + 1)
    have hR : 4 * q < R := by
      dsimp [R]
      exact (by linarith : 4 * q < 4 * q + 1).trans_le (le_max_right _ _)
    have htR : t ≤ R := by
      dsimp [R]
      exact (by linarith : t ≤ t + 1).trans (le_max_left _ _)
    have hts : t ∈ Icc q R := ⟨htq, htR⟩
    have hzR : zeroPositiveArguments S z ∈ C.box R := zeroPos_mem_box C hz R
    let W₁ : ℝ → ComplexSpace (S.count + 1 + p) → ℂ :=
      fun s y => formalWord B (e.val + 1) k J₁ q s y
    let W₂ : ℝ → ComplexSpace (S.count + 1 + p) → ℂ :=
      fun s y => formalWord B (e.val + 1) k J₂ q s y
    let Y : ℝ → ComplexSpace (S.count + 1 + p) → ℂ := fun s y => W₁ s y - W₂ s y
    have hW₁ : ParamAnalytic (C.box R) W₁ q R := by
      simpa [W₁] using paramAnalytic_formalWord C (i := e.val + 1) (k := k)
        (by omega) hk J₁ (by linarith [C.threshold_large, hq]) (R := R)
    have hW₂ : ParamAnalytic (C.box R) W₂ q R := by
      simpa [W₂] using paramAnalytic_formalWord C (i := e.val + 1) (k := k)
        (by omega) hk J₂ (by linarith [C.threshold_large, hq]) (R := R)
    have hY : ParamAnalytic (C.box R) Y q R := by
      refine ⟨?_, ?_⟩
      · intro s hs y hy
        exact (hW₁.analytic s hs y hy).sub (hW₂.analytic s hs y hy)
      · exact ContinuousOn.congr (hW₁.continuous.sub hW₂.continuous)
          (fun x _ => rfl)
    have hYb : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
        ‖complexProfileJet word' (Y t) (zeroPositiveArguments S z)‖ ≤
          X * 1 * (t ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
            (radialJetWeight S word' : ℝ) - J₁) * logWeight q t ^ length) := by
      intro word' hword'
      simpa [X, Y, W₁, W₂, one_mul] using
        (norm_formalWordJetDifference_le C (i := e.val + 1) (k := k)
          (J₁ := J₁) (J₂ := J₂) (by omega) hk (by linarith [C.threshold_large, hq])
          htq h₁₂ hword' (zeroPos_mem_box C hz t))
    have hrad₁ := paramAnalytic_radialIntegrand C hq hR e hW₁
    have hrad₂ := paramAnalytic_radialIntegrand C hq hR e hW₂
    have hRadEq :
        radialIntegrand C q R e W₁ t - radialIntegrand C q R e W₂ t =
          radialIntegrand C q R e Y t := by
      funext y
      change (radialPower (A.degree e) t / (t : ℂ) *
          C.coefficient q R e t y * W₁ t y) -
        (radialPower (A.degree e) t / (t : ℂ) *
          C.coefficient q R e t y * W₂ t y) =
        radialPower (A.degree e) t / (t : ℂ) *
          C.coefficient q R e t y * (W₁ t y - W₂ t y)
      ring
    have hRadJetEq :
        complexProfileJet word (radialIntegrand C q R e Y t) (zeroPositiveArguments S z) =
          complexProfileJet word (radialIntegrand C q R e W₁ t) (zeroPositiveArguments S z) -
            complexProfileJet word (radialIntegrand C q R e W₂ t) (zeroPositiveArguments S z) := by
      have hj := congrArg (fun g : ComplexSpace (S.count + 1 + p) → ℂ =>
        complexProfileJet word g (zeroPositiveArguments S z)) hRadEq
      have hsub := complexProfileJet_sub (isOpen_coefBox C R)
        (hrad₁.analytic t hts) (hrad₂.analytic t hts) word hzR
      exact hj.symm.trans hsub
    have hDerivEq : f t =
        complexProfileJet word (radialIntegrand C q R e Y t) (zeroPositiveArguments S z) -
          complexProfileJet word (formalResidual C e k J₁ q R t) (zeroPositiveArguments S z) +
          complexProfileJet word (formalResidual C e k J₂ q R t) (zeroPositiveArguments S z) := by
      dsimp [f]
      rw [formalJetDerivative_eq_radialIntegrand C e hek hk J₁ word hq hR hts hz,
        formalJetDerivative_eq_radialIntegrand C e hek hk J₂ word hq hR hts hz,
        hRadJetEq]
      ring
    have hrad := norm_jet_radialIntegrand_le C e hek hq hR hts hY hX (by norm_num)
      J₁ hzR hYb word hword
    have hR₀ : 0 ≤ Real.rpow t a * logWeight q t ^ length :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (pow_nonneg
        (zero_le_one.trans (one_le_logWeight (by linarith [C.threshold_large, hq]) htq)) _)
    have hres : ∀ J, J₁ ≤ J → (J : ℝ) / C.cutoff ≤ t →
        ‖complexProfileJet word (formalResidual C e k J q R t)
          (zeroPositiveArguments S z)‖ ≤ Kₛ J * (t ^ a * logWeight q t ^ length) := by
      intro J hJle hJdiv
      by_cases hJone : 1 ≤ J
      · have hJcut := hcutoff_mul J t hJdiv
        have hest := norm_jet_formalResidual_le C e hek hk hq hR hts hJone hJcut
          word hword hzR
        have hJcast : (J₁ : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJle
        have hExp : (slowWordDegree A.degree e.val k : ℝ) +
            (radialJetWeight S word : ℝ) - (J : ℝ) - 1 ≤ a := by
          dsimp [a, β]
          linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le ht1 hExp
        have hlog0 : 0 ≤ logWeight q t ^ length :=
          pow_nonneg (zero_le_one.trans
            (one_le_logWeight (by linarith [C.threshold_large, hq]) htq)) _
        have hK₀ : 0 ≤ Kₛ J := hKₛ J
        calc ‖complexProfileJet word (formalResidual C e k J q R t)
              (zeroPositiveArguments S z)‖ ≤
              Kₛ J * (t ^ ((slowWordDegree A.degree e.val k : ℝ) +
                (radialJetWeight S word : ℝ) - (J : ℝ) - 1) * logWeight q t ^ length) := by
                  simpa [Kₛ] using hest
          _ ≤ Kₛ J * (t ^ a * logWeight q t ^ length) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hlog0) hK₀
      · have hJzero : J = 0 := by omega
        subst J
        have hzero : formalResidual C e k 0 q R t = fun _ => 0 := by
          funext y
          simp [formalResidual]
        rw [hzero, complexProfileJet_zero_fun]
        have hK₀ : 0 ≤ Kₛ 0 := hKₛ 0
        simpa using mul_nonneg hK₀ hR₀
    have hres₁ := hres J₁ le_rfl hdiv₁t
    have hres₂ := hres J₂ h₁₂ hdiv₂t
    have hrad' : ‖complexProfileJet word
        (radialIntegrand C q R e Y t) (zeroPositiveArguments S z)‖ ≤ Kᵣ *
          (t ^ a * logWeight q t ^ length) := by
      simpa [Kᵣ] using hrad
    let U₀ : ℂ := complexProfileJet word
      (radialIntegrand C q R e Y t) (zeroPositiveArguments S z)
    let U₁ : ℂ := complexProfileJet word
      (formalResidual C e k J₁ q R t) (zeroPositiveArguments S z)
    let U₂ : ℂ := complexProfileJet word
      (formalResidual C e k J₂ q R t) (zeroPositiveArguments S z)
    calc
      ‖f t‖ ≤ ‖U₀‖ + ‖U₁‖ + ‖U₂‖ := by
        rw [hDerivEq]
        calc ‖U₀ - U₁ + U₂‖ ≤ ‖U₀ - U₁‖ + ‖U₂‖ := norm_add_le _ _
          _ ≤ (‖U₀‖ + ‖U₁‖) + ‖U₂‖ := add_le_add (norm_sub_le U₀ U₁) le_rfl
          _ = _ := by ring
      _ ≤ Kᵣ * (t ^ a * logWeight q t ^ length) +
            Kₛ J₁ * (t ^ a * logWeight q t ^ length) +
            Kₛ J₂ * (t ^ a * logWeight q t ^ length) := by
              dsimp [U₀, U₁, U₂]
              gcongr
      _ = K * (t ^ a * logWeight q t ^ length) := by dsimp [K]; ring
  have hsubset : Ioi T ⊆ Ici q := fun t ht => hqT.trans (le_of_lt ht)
  have hbound : ∀ t ∈ Ioi T, ‖f t‖ ≤ K * t ^ (a + 1) := by
    intro t ht
    have hratio := hTlog t (hTlogT.trans (le_of_lt ht))
    have htpos : 0 < t := hq0.trans_le (hsubset ht)
    have hlogpow : logWeight q t ^ length ≤ t := by
      rw [div_le_iff₀ htpos] at hratio
      simpa using hratio
    have hpow : t ^ a * logWeight q t ^ length ≤ t ^ (a + 1) := by
      calc t ^ a * logWeight q t ^ length ≤ t ^ a * t :=
            mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg htpos.le _)
        _ = t ^ (a + 1) := by
            calc
              _ = t ^ a * t ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = t ^ (a + 1) := by rw [Real.rpow_add htpos]
    calc ‖f t‖ ≤ K * (t ^ a * logWeight q t ^ length) := hpointLog t ht
      _ ≤ K * t ^ (a + 1) := mul_le_mul_of_nonneg_left hpow hK
  have hcover : (⋃ n : ℕ, Ioc T (T + (n : ℝ) + 1)) = Ioi T := by
    ext t
    constructor
    · intro ht
      rcases Set.mem_iUnion.mp ht with ⟨n, hn⟩
      exact hn.1
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - T)
      apply Set.mem_iUnion.mpr
      refine ⟨n, ⟨ht, ?_⟩⟩
      have hn' : t - T < (n : ℝ) := by exact_mod_cast hn
      linarith
  have hmeasOn : ∀ n : ℕ, AEStronglyMeasurable f
      (volume.restrict (Ioc T (T + (n : ℝ) + 1))) := by
    intro n
    let Rₙ : ℝ := T + (n : ℝ) + 1
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    have hTRₙ : T ≤ Rₙ := by dsimp [Rₙ]; linarith [hnnonneg]
    have hqRₙ : q ≤ Rₙ := hqT.trans hTRₙ
    have h4qT : 4 * q < T := lt_of_lt_of_le hTcut_4q hTcutT
    have h4qRₙ : 4 * q < Rₙ := h4qT.trans_le hTRₙ
    let z₀ : ComplexSpace (S.count + 1 + p) := zeroPositiveArguments S z
    have hz₀ : z₀ ∈ C.box Rₙ := zeroPos_mem_box C hz Rₙ
    have hPA₁ := paramAnalytic_formalWordDeriv C e hek hk J₁ hq h4qRₙ
    have hPA₂ := paramAnalytic_formalWordDeriv C e hek hk J₂ hq h4qRₙ
    have hbase₁ := hPA₁.aestronglyMeasurable_jet (isOpen_coefBox C Rₙ) hqRₙ word hz₀
    have hbase₂ := hPA₂.aestronglyMeasurable_jet (isOpen_coefBox C Rₙ) hqRₙ word hz₀
    rw [uIoc_of_le hqRₙ] at hbase₁ hbase₂
    have hsub : Ioc T Rₙ ⊆ Ioc q Rₙ := Ioc_subset_Ioc hqT le_rfl
    have hbase₁' := hbase₁.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbase₂' := hbase₂.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hAESM₁ : AEStronglyMeasurable
        (fun t => formalJetDerivative B e k J₁ word q t z) (volume.restrict (Ioc T Rₙ)) := by
      have hEq : (fun t => complexProfileJet word
          (fun y => formalWordDeriv B e k J₁ q t y) z₀) =ᵐ[volume.restrict (Ioc T Rₙ)]
          (fun t => formalJetDerivative B e k J₁ word q t z) := by
        filter_upwards [] with t
        rfl
      exact hbase₁'.congr hEq
    have hAESM₂ : AEStronglyMeasurable
        (fun t => formalJetDerivative B e k J₂ word q t z) (volume.restrict (Ioc T Rₙ)) := by
      have hEq : (fun t => complexProfileJet word
          (fun y => formalWordDeriv B e k J₂ q t y) z₀) =ᵐ[volume.restrict (Ioc T Rₙ)]
          (fun t => formalJetDerivative B e k J₂ word q t z) := by
        filter_upwards [] with t
        rfl
      exact hbase₂'.congr hEq
    have hEq : (fun t => formalJetDerivative B e k J₁ word q t z) -
        (fun t => formalJetDerivative B e k J₂ word q t z) =ᵐ[
          volume.restrict (Ioc T Rₙ)] f := by
      filter_upwards [] with t
      rfl
    exact (hAESM₁.sub hAESM₂).congr hEq
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi T)) := by
    rw [← hcover]
    exact AEStronglyMeasurable.iUnion hmeasOn
  have htail : IntegrableOn f (Ioi T) := by
    have ha₁ : a + 1 < -1 := by linarith [ha]
    have hderiv : ∀ x ∈ Ici T,
        HasDerivAt (fun s : ℝ => s ^ (a + 2) / (a + 2)) (x ^ (a + 1)) x := by
      intro x hx
      have hxpos : 0 < x := hTpos.trans_le hx
      convert! (Real.hasDerivAt_rpow_const (p := a + 2) (Or.inl hxpos.ne')).div_const
        (a + 2) using 1
      · simp [(by linarith [ha] : a + 2 ≠ 0), show a + 2 - 1 = a + 1 by ring]
    have hlim : Tendsto (fun t : ℝ => t ^ (a + 2) / (a + 2)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (y := -(a + 2)) (by linarith [ha])
      simpa using h.div_const (a + 2)
    have hpowInt : IntegrableOn (fun t : ℝ => t ^ (a + 1)) (Ioi T) :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv
        (fun t ht => Real.rpow_nonneg (le_of_lt (lt_trans hTpos ht)) _ ) hlim
    have hmajor : Integrable (fun t : ℝ => K * t ^ (a + 1))
        (volume.restrict (Ioi T)) := by
      change Integrable (fun t : ℝ => t ^ (a + 1)) (volume.restrict (Ioi T)) at hpowInt
      exact hpowInt.const_mul K
    change Integrable f (volume.restrict (Ioi T))
    exact hmajor.mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  have hcompactIoc : IntegrableOn f (Ioc q T) := hcompact
  rw [← Ioc_union_Ioi_eq_Ioi hqT]
  exact hcompactIoc.union htail

private theorem formalJetDerivativeDifference_integrableOn
    (C : RadialSlowCoefficients A B D) (e : Fin length) {k J₁ J₂ : ℕ}
    (hek : e.val < k) (hk : k ≤ length)
    (h₁ : InfiniteResidualOrder A D J₁) (h₂ : InfiniteResidualOrder A D J₂)
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D)
    {q : ℝ} (hq : C.threshold < q) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.zeroProfileBox) :
    IntegrableOn (fun t => formalJetDerivative B e k J₁ word q t z -
      formalJetDerivative B e k J₂ word q t z) (Ioi q) := by
  by_cases h : J₁ ≤ J₂
  · exact formalJetDerivativeDifference_integrableOn_of_le C e hek hk h₁ h word hword hq hz
  · have h' : J₂ ≤ J₁ := by omega
    have hs := formalJetDerivativeDifference_integrableOn_of_le C e
      (J₁ := J₂) (J₂ := J₁) hek hk h₂ h' word hword hq hz
    have heq : (fun t => -(formalJetDerivative B e k J₂ word q t z -
        formalJetDerivative B e k J₁ word q t z)) =
      (fun t => formalJetDerivative B e k J₁ word q t z -
        formalJetDerivative B e k J₂ word q t z) := by
      funext t
      ring
    rw [← heq]
    exact hs.neg

/- Proof sketch. WLOG `J₁ ≤ J₂` (both statements are symmetric up to sign). On
`C.box R`, `R ≥ t`, `radialWordPartial = formalWord` (`radialWordPartial_eq`), so the first
difference is the jet at `zeroPositiveArguments S z` of
`∑ j ∈ Ico J₁ J₂, radialPower (d - j) t * formalTerm B e k j q t`, bounded by
`norm_jet_formalTerm_le` (`RadialBounds.lean:77`) and `norm_radialPower`:
`≤ K · t^(d + weight - j) · (1 + log (t/q))^length`; by `InfiniteResidualOrder`
`d + weight - j < -1`, and `(1 + log (t/q))^length · t^(-1) → 0`. For the derivatives,
`formalWordDeriv B e k J₂ - formalWordDeriv B e k J₁` is a finite sum of products
`t^(d_e - 1) · t^(d' - b) · formalTerm (e+1) b · A.coefficient e j · t^(-j)` with
`b + j ≥ J₁`; jets by `complexProfileJet_mul` and the Cauchy bounds used in
`norm_jet_formalResidual_le` (`RadialBounds.lean:267`) give
`≤ K · t^(d + weight - J₁ - 1) · (1 + log (t/q))^length`, integrable on `Ioi q`
since the exponent is `< -2` (compare with `t^(-3/2)`, `integrableOn_Ioi_rpow_of_lt`);
measurability from continuity (`formal_jet_regularity`-type argument or
`ParamAnalytic.continuousOn_jet`). -/
/-- Two admissible formal truncations differ by jets tending to zero at
infinity, with integrable radial derivatives.
Source: `06-additive.tex:986–994`. -/
theorem formal_jet_decay (C : RadialSlowCoefficients A B D) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) {J₁ J₂ : ℕ} (h₁ : InfiniteResidualOrder A D J₁)
    (h₂ : InfiniteResidualOrder A D J₂) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {q : ℝ} (hq : C.threshold < q)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) :
    Tendsto (fun w => formalRadialWordJet B e.val k J₁ word q w z -
      formalRadialWordJet B e.val k J₂ word q w z) atTop (𝓝 0) ∧
    IntegrableOn (fun t => formalJetDerivative B e k J₁ word q t z -
      formalJetDerivative B e k J₂ word q t z) (Ioi q) := by
  exact ⟨formalJetDifference_tendsto C (i := e.val) (k := k) (J₁ := J₁) (J₂ := J₂)
      (by omega) hk h₁ h₂ (word := word) hword hq hz,
    formalJetDerivativeDifference_integrableOn C e hek hk h₁ h₂ word hword hq hz⟩

end Hilbert16.AdditiveA
