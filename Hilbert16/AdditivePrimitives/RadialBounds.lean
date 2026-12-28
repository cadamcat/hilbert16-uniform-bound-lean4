import Hilbert16.AdditivePrimitives.JetLeibniz
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Weighted bounds for the radial error equation

The jets of the integrand of the error equation are bounded by the weighted
power `s^(β - J - 1) ℓ(s)^S` with a Gevrey factor `Ĥ^(J+1) J!`, where `β` is
the word degree plus the radial jet weight. The first part uses the Leibniz
rule with the coefficient bounds and the bound for the shorter word; the
residual part uses the Gevrey bounds of the formal coefficients and the
Gevrey remainder of the slow coefficients.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

section Constants

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- A common Gevrey base. -/
def gevreyBase : ℝ := max (max B.constant C.constant) 1

/-- The Gevrey base of the error bounds. -/
def errorBase : ℝ := 2 * gevreyBase C ^ 2

/-- The Cauchy factor for jets of order at most `D`. -/
def cauchyFactor : ℝ := ((D : ℝ) / coefMargin C + 1) ^ D

/-- The constant of the formal term jet bounds. -/
def formalConst : ℝ := ((length + 1 : ℕ) : ℝ) * cauchyFactor C

theorem one_le_gevreyBase : 1 ≤ gevreyBase C := le_max_right _ _

theorem one_le_errorBase : 1 ≤ errorBase C := by
  unfold errorBase
  have := one_le_gevreyBase C
  nlinarith

theorem one_le_cauchyFactor : 1 ≤ cauchyFactor C := by
  unfold cauchyFactor
  have hδ := coefMargin_pos C
  have h : 0 ≤ (D : ℝ) / coefMargin C := by positivity
  exact one_le_pow₀ (by linarith)

theorem formalConst_nonneg : 0 ≤ formalConst C := by
  unfold formalConst; have := one_le_cauchyFactor C; positivity

theorem jetFactor_le {n : ℕ} (hn : n ≤ D) : ((n : ℝ) / coefMargin C) ^ n ≤ cauchyFactor C := by
  unfold cauchyFactor
  have hδ := coefMargin_pos C
  have h1 : (n : ℝ) / coefMargin C ≤ (D : ℝ) / coefMargin C + 1 := by
    have : (n : ℝ) / coefMargin C ≤ (D : ℝ) / coefMargin C :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn) hδ.le
    linarith
  have h0 : 0 ≤ (n : ℝ) / coefMargin C := by positivity
  have h2 : (1 : ℝ) ≤ (D : ℝ) / coefMargin C + 1 := by
    have : 0 ≤ (D : ℝ) / coefMargin C := by positivity
    linarith
  calc ((n : ℝ) / coefMargin C) ^ n ≤ ((D : ℝ) / coefMargin C + 1) ^ n := pow_le_pow_left₀ h0 h1 n
    _ ≤ _ := pow_le_pow_right₀ h2 hn

/-- The logarithmic weight `ℓ(w) = 1 + log (w / q)`. -/
def logWeight (q w : ℝ) : ℝ := 1 + Real.log (w / q)

theorem one_le_logWeight {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w) : 1 ≤ logWeight q w := by
  unfold logWeight
  have : 0 ≤ Real.log (w / q) := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  linarith

/-- Simplified jet bound for formal terms. -/
theorem norm_jet_formalTerm_le {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (j : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (formalTerm B i k j q w) z‖ ≤
      formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
        (w ^ (radialJetWeight S word : ℝ) * logWeight q w ^ length) := by
  refine (norm_jet_formalTerm C hik hk j hq hqw hwR word hz).trans ?_
  have hG : 0 ≤ B.constant ^ (j + 1) * (j.factorial : ℝ) := by
    have := B.constant_positive; positivity
  have hw : 0 ≤ w ^ (radialJetWeight S word : ℝ) := Real.rpow_nonneg (hq.le.trans hqw) _
  have hl := one_le_logWeight hq hqw
  have h1 : ((k - i + 1 : ℕ) : ℝ) ≤ ((length + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h2 := jetFactor_le C hword
  have h3 : (1 + Real.log (w / q)) ^ (k - i) ≤ logWeight q w ^ length :=
    pow_le_pow_right₀ hl (by omega)
  have h0 : 0 ≤ ((word.length : ℝ) / coefMargin C) ^ word.length := by
    have := coefMargin_pos C; positivity
  have hcf := one_le_cauchyFactor C
  have hl0 : 0 ≤ (1 + Real.log (w / q)) ^ (k - i) := by
    have : 0 ≤ 1 + Real.log (w / q) := by have := hl; unfold logWeight at this; linarith
    positivity
  have e1 : ((k - i + 1 : ℕ) : ℝ) * (B.constant ^ (j + 1) * (j.factorial : ℝ)) ≤
      ((length + 1 : ℕ) : ℝ) * (B.constant ^ (j + 1) * (j.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 hG
  have e2 := mul_le_mul e1 h2 h0 (by positivity)
  have e3 := mul_le_mul_of_nonneg_right e2 hw
  have e4 := mul_le_mul e3 h3 hl0 (by positivity)
  unfold formalConst
  calc _ ≤ _ := e4
    _ = _ := by ring

end Constants

section Integrand

theorem norm_leibniz_le {m : ℕ} (word : List (Fin m)) {f g : ComplexSpace m → ℂ}
    {z : ComplexSpace m} {Q : ℝ}
    (hQ : ∀ s : Finset (Fin word.length),
      ‖Elimination.complexProfileJet (selectedJetWord word s) f z‖ *
        ‖Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ s)) g z‖ ≤ Q) :
    ‖∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        Elimination.complexProfileJet (selectedJetWord word s) f z *
          Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ s)) g z‖ ≤
      2 ^ word.length * Q := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        ‖Elimination.complexProfileJet (selectedJetWord word s) f z *
          Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ s)) g z‖
      ≤ ∑ _s ∈ (Finset.univ : Finset (Fin word.length)).powerset, Q :=
        Finset.sum_le_sum fun s _ => by rw [norm_mul]; exact hQ s
    _ = 2 ^ word.length * Q := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem norm_radialPower_div {d : ℚ} {s : ℝ} (hs : 0 < s) :
    ‖radialPower d s / (s : ℂ)‖ = s ^ ((d : ℝ) - 1) := by
  rw [norm_div, norm_radialPower d hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    Real.rpow_sub_one hs.ne']

/-- Jets of the first part of the error integrand. -/
theorem norm_jet_radialIntegrand_le (e : Fin length) {k : ℕ} (hek : e.val < k) {q R s : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) (hs : s ∈ Icc q R)
    {Y : ℝ → ComplexSpace (S.count + 1 + p) → ℂ} (hY : ParamAnalytic (C.box R) Y q R)
    {X M : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M) (J : ℕ) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R)
    (hYb : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
      ‖Elimination.complexProfileJet word' (Y s) z‖ ≤ X * M *
        (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word' : ℝ) - J) *
          logWeight q s ^ length))
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D) :
    ‖Elimination.complexProfileJet word (radialIntegrand C q R e Y s) z‖ ≤
      2 ^ D * C.constant * X * M *
        (s ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) *
          logWeight q s ^ length) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hs0 : 0 < s := hq0.trans_le hs.1
  have hU := isOpen_coefBox C R
  have hc : AnalyticOnNhd ℂ (C.coefficient q R e s) (C.box R) := C.analytic q R e s hq hR hs
  have hYs : AnalyticOnNhd ℂ (Y s) (C.box R) := hY.analytic s hs
  have hfun : radialIntegrand C q R e Y s = fun y =>
      (radialPower (A.degree e) s / (s : ℂ)) * (C.coefficient q R e s y * Y s y) := by
    funext y; unfold radialIntegrand; ring
  rw [hfun, complexProfileJet_const_mul hU (hc.mul hYs) _ word z hz,
    complexProfileJet_mul hU hc hYs word hz, norm_mul, norm_radialPower_div hs0]
  set Q : ℝ := C.constant * X * M *
    (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word : ℝ) - J) *
      logWeight q s ^ length) with hQdef
  have hQ : ∀ σ : Finset (Fin word.length),
      ‖Elimination.complexProfileJet (selectedJetWord word σ) (C.coefficient q R e s) z‖ *
        ‖Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ σ)) (Y s) z‖ ≤ Q := by
    intro σ
    have h1 := C.bounded q R e (selectedJetWord word σ) s z hq hR
      ((selectedJetWord_length_le word σ).trans hword) hs hz
    have h2 := hYb (selectedJetWord word (Finset.univ \ σ))
      ((selectedJetWord_length_le word _).trans hword)
    have hw := radialJetWeight_selected (S := S) (p := p) word σ
    have hl : 0 ≤ logWeight q s ^ length :=
      pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hs.1)) _
    calc _ ≤ (C.constant * Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ)) *
          (X * M * (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
            (radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) - J) *
              logWeight q s ^ length)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by
            have := C.constant_positive
            exact mul_nonneg this.le (Real.rpow_nonneg hs0.le _))
      _ = Q := by
          rw [hQdef, ← hw]
          simp only [Rat.cast_add]
          have : Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ) *
              s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                (radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) - J) =
              s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                ((radialJetWeight S (selectedJetWord word σ) : ℝ) +
                  (radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ)) - J) := by
            rw [show Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ) =
              s ^ (radialJetWeight S (selectedJetWord word σ) : ℝ) from rfl, ← Real.rpow_add hs0]
            congr 1; ring
          calc C.constant * Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ) *
                (X * M * (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                  (radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) - J) *
                    logWeight q s ^ length))
              = C.constant * X * M * ((Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ) *
                  s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) +
                    (radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) - J)) *
                    logWeight q s ^ length) := by ring
            _ = _ := by rw [this]
  have hL := norm_leibniz_le word hQ
  have hQ0 : 0 ≤ Q := by
    have := C.constant_positive
    have hl : 0 ≤ logWeight q s ^ length :=
      pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hs.1)) _
    have hr : 0 ≤ s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word : ℝ) - J) :=
      Real.rpow_nonneg hs0.le _
    rw [hQdef]; positivity
  have h2D : (2 : ℝ) ^ word.length ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hword
  have hpow : s ^ ((A.degree e : ℝ) - 1) *
      s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word : ℝ) - J) =
      s ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) := by
    rw [← Real.rpow_add hs0, slowWordDegree_cons A.degree e hek]
    congr 1; push_cast; ring
  calc s ^ ((A.degree e : ℝ) - 1) * ‖∑ σ ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        Elimination.complexProfileJet (selectedJetWord word σ) (C.coefficient q R e s) z *
          Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ σ)) (Y s) z‖
      ≤ s ^ ((A.degree e : ℝ) - 1) * (2 ^ D * Q) :=
        mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right h2D hQ0))
          (Real.rpow_nonneg hs0.le _)
    _ = _ := by
        rw [hQdef]
        calc s ^ ((A.degree e : ℝ) - 1) * (2 ^ D * (C.constant * X * M *
              (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word : ℝ) - J) *
                logWeight q s ^ length)))
            = 2 ^ D * C.constant * X * M * ((s ^ ((A.degree e : ℝ) - 1) *
                s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word : ℝ) - J)) *
                  logWeight q s ^ length) := by ring
          _ = _ := by rw [hpow]

end Integrand

section Residual

theorem nat_mul_pow_le_errorPow {H : ℝ} (hH : 1 ≤ H) (J : ℕ) :
    (J : ℝ) * H ^ (J + 2) ≤ (2 * H ^ 2) ^ (J + 1) := by
  have h1 : (J : ℝ) ≤ 2 ^ (J + 1) := by
    have := Nat.lt_two_pow_self (n := J)
    have h2 : (2 : ℝ) ^ J ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (by exact_mod_cast this.le : (J : ℝ) ≤ 2 ^ J).trans h2
  have h3 : H ^ (J + 2) ≤ H ^ (2 * (J + 1)) := pow_le_pow_right₀ hH (by omega)
  calc (J : ℝ) * H ^ (J + 2) ≤ 2 ^ (J + 1) * H ^ (2 * (J + 1)) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = (2 * H ^ 2) ^ (J + 1) := by rw [mul_pow, ← pow_mul]

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem gevrey_pair_le {b J : ℕ} (hb : b ≤ J) :
    B.constant ^ (b + 1) * C.constant ^ (J - b + 1) ≤ gevreyBase C ^ (J + 2) := by
  have hG : B.constant ≤ gevreyBase C := (le_max_left _ _).trans (le_max_left _ _)
  have hC : C.constant ≤ gevreyBase C := (le_max_right _ _).trans (le_max_left _ _)
  calc B.constant ^ (b + 1) * C.constant ^ (J - b + 1)
      ≤ gevreyBase C ^ (b + 1) * gevreyBase C ^ (J - b + 1) :=
        mul_le_mul (pow_le_pow_left₀ B.constant_positive.le hG _)
          (pow_le_pow_left₀ C.constant_positive.le hC _) (by have := C.constant_positive; positivity)
          (by have := one_le_gevreyBase C; positivity)
    _ = gevreyBase C ^ (J + 2) := by rw [← pow_add]; congr 1; omega

/-- Jets of the substitution residual. -/
theorem norm_jet_formalResidual_le (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length)
    {q R s : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) (hs : s ∈ Icc q R) {J : ℕ}
    (hJ1 : 1 ≤ J) (hJc : (J : ℝ) ≤ C.cutoff * s) (word : List (Fin (S.count + 1 + p)))
    (hword : word.length ≤ D) {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (formalResidual C e k J q R s) z‖ ≤
      2 ^ D * formalConst C * errorBase C ^ (J + 1) * (J.factorial : ℝ) *
        (s ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) *
          logWeight q s ^ length) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hs0 : 0 < s := hq0.trans_le hs.1
  have hU := isOpen_coefBox C R
  set d' : ℚ := slowWordDegree A.degree (e.val + 1) k with hd'
  have hT : ∀ b, AnalyticOnNhd ℂ (formalTerm B (e.val + 1) k b q s) (C.box R) :=
    fun b => analyticOnNhd_formalTerm C (by omega) hk b hq0 hs.1 hs.2
  have hΔ : ∀ b, AnalyticOnNhd ℂ (fun y => C.coefficient q R e s y -
      radialSlowPartial A e (J - b) q s y) (C.box R) :=
    fun b => (C.analytic q R e s hq hR hs).sub (analyticOnNhd_radialSlowPartial C e (J - b) hq0 hs.1 hs.2)
  have hprod : ∀ b, AnalyticOnNhd ℂ (fun y => formalTerm B (e.val + 1) k b q s y *
      (C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y)) (C.box R) :=
    fun b => (hT b).mul (hΔ b)
  have hsum : AnalyticOnNhd ℂ (fun y => ∑ b ∈ Finset.range J, radialPower (d' - b) s *
      (formalTerm B (e.val + 1) k b q s y *
        (C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y))) (C.box R) := by
    intro y hy
    exact Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.mul (hprod b y hy)
  have hfun : formalResidual C e k J q R s = fun y => (radialPower (A.degree e) s / (s : ℂ)) *
      ∑ b ∈ Finset.range J, radialPower (d' - b) s * (formalTerm B (e.val + 1) k b q s y *
        (C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y)) := by
    funext y; unfold formalResidual
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hfun, complexProfileJet_const_mul hU hsum _ word z hz,
    complexProfileJet_sum hU _ (fun b _ => analyticOnNhd_const.mul (hprod b)) word hz,
    norm_mul, norm_radialPower_div hs0]
  set M : ℝ := 2 ^ D * formalConst C * gevreyBase C ^ (J + 2) * (J.factorial : ℝ) *
    (s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) * logWeight q s ^ length) with hMdef
  have hl : 0 ≤ logWeight q s ^ length :=
    pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hs.1)) _
  have hFC := formalConst_nonneg C
  have hM0 : 0 ≤ M := by
    have := one_le_gevreyBase C
    have : 0 ≤ s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) := Real.rpow_nonneg hs0.le _
    rw [hMdef]; positivity
  have hb : ∀ b ∈ Finset.range J, ‖Elimination.complexProfileJet word (fun y => radialPower (d' - b) s *
      (formalTerm B (e.val + 1) k b q s y *
        (C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y))) z‖ ≤ M := by
    intro b hbJ
    rw [Finset.mem_range] at hbJ
    rw [complexProfileJet_const_mul hU (hprod b) _ word z hz,
      complexProfileJet_mul hU (hT b) (hΔ b) word hz, norm_mul, norm_radialPower (d' - b) hs0]
    set Q : ℝ := formalConst C * gevreyBase C ^ (J + 2) * (J.factorial : ℝ) *
      (s ^ ((radialJetWeight S word : ℝ) - (J - b : ℕ)) * logWeight q s ^ length) with hQdef
    have hQ : ∀ σ : Finset (Fin word.length),
        ‖Elimination.complexProfileJet (selectedJetWord word σ) (formalTerm B (e.val + 1) k b q s) z‖ *
          ‖Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ σ))
            (fun y => C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y) z‖ ≤ Q := by
      intro σ
      have h1 := norm_jet_formalTerm_le C (i := e.val + 1) (k := k) (by omega) hk b hq0 hs.1 hs.2
        ((selectedJetWord_length_le word σ).trans hword) hz
      have h2 := C.remainder q R e (selectedJetWord word (Finset.univ \ σ)) (J - b) s z hq hR
        ((selectedJetWord_length_le word _).trans hword) (by omega)
        (le_trans (by exact_mod_cast Nat.sub_le J b) hJc) hs hz
      have hw := radialJetWeight_selected (S := S) (p := p) word σ
      have hfac : (b.factorial : ℝ) * ((J - b).factorial : ℝ) ≤ (J.factorial : ℝ) := by
        have := Nat.le_of_dvd (Nat.factorial_pos J) (Nat.factorial_mul_factorial_dvd_factorial hbJ.le)
        exact_mod_cast this
      have hpair := gevrey_pair_le C hbJ.le
      calc _ ≤ (formalConst C * (B.constant ^ (b + 1) * (b.factorial : ℝ)) *
            (s ^ (radialJetWeight S (selectedJetWord word σ) : ℝ) * logWeight q s ^ length)) *
            (C.constant ^ (J - b + 1) * ((J - b).factorial : ℝ) *
              Real.rpow s ((radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) -
                ((J - b : ℕ) : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by
              have := formalConst_nonneg C; have := B.constant_positive
              have : 0 ≤ s ^ (radialJetWeight S (selectedJetWord word σ) : ℝ) :=
                Real.rpow_nonneg hs0.le _
              positivity)
        _ = formalConst C * (B.constant ^ (b + 1) * C.constant ^ (J - b + 1)) *
            ((b.factorial : ℝ) * ((J - b).factorial : ℝ)) *
            (s ^ ((radialJetWeight S word : ℝ) - (J - b : ℕ)) * logWeight q s ^ length) := by
            rw [← hw]
            have : s ^ (radialJetWeight S (selectedJetWord word σ) : ℝ) *
                Real.rpow s ((radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) -
                  ((J - b : ℕ) : ℝ)) =
                s ^ (((radialJetWeight S (selectedJetWord word σ) +
                  radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℚ) : ℝ) -
                    ((J - b : ℕ) : ℝ)) := by
              rw [show Real.rpow s ((radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) -
                ((J - b : ℕ) : ℝ)) = s ^ ((radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) -
                ((J - b : ℕ) : ℝ)) from rfl, ← Real.rpow_add hs0]
              congr 1; push_cast; ring
            calc _ = formalConst C * (B.constant ^ (b + 1) * C.constant ^ (J - b + 1)) *
                  ((b.factorial : ℝ) * ((J - b).factorial : ℝ)) *
                  ((s ^ (radialJetWeight S (selectedJetWord word σ) : ℝ) *
                    Real.rpow s ((radialJetWeight S (selectedJetWord word (Finset.univ \ σ)) : ℝ) -
                      ((J - b : ℕ) : ℝ))) * logWeight q s ^ length) := by ring
              _ = _ := by rw [this]
        _ ≤ Q := by
            rw [hQdef]
            have hs' : 0 ≤ s ^ ((radialJetWeight S word : ℝ) - (J - b : ℕ)) * logWeight q s ^ length :=
              mul_nonneg (Real.rpow_nonneg hs0.le _) hl
            have hfac0 : 0 ≤ (b.factorial : ℝ) * ((J - b).factorial : ℝ) := by positivity
            have hp0 : 0 ≤ B.constant ^ (b + 1) * C.constant ^ (J - b + 1) := by
              have := B.constant_positive; have := C.constant_positive; positivity
            have hG0 : 0 ≤ gevreyBase C ^ (J + 2) := by have := one_le_gevreyBase C; positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpair hFC) hfac
              hfac0 (mul_nonneg hFC hG0)) hs'
    have hL := norm_leibniz_le word hQ
    have h2D : (2 : ℝ) ^ word.length ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hword
    have hQ0 : 0 ≤ Q := by
      have := one_le_gevreyBase C
      have : 0 ≤ s ^ ((radialJetWeight S word : ℝ) - (J - b : ℕ)) := Real.rpow_nonneg hs0.le _
      rw [hQdef]; positivity
    have hpow : s ^ (((d' - b : ℚ)) : ℝ) * s ^ ((radialJetWeight S word : ℝ) - (J - b : ℕ)) =
        s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) := by
      rw [← Real.rpow_add hs0]; congr 1; push_cast [Nat.cast_sub hbJ.le]; ring
    calc s ^ (((d' - b : ℚ)) : ℝ) * ‖∑ σ ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          Elimination.complexProfileJet (selectedJetWord word σ) (formalTerm B (e.val + 1) k b q s) z *
            Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ σ))
              (fun y => C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y) z‖
        ≤ s ^ (((d' - b : ℚ)) : ℝ) * (2 ^ D * Q) :=
          mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right h2D hQ0))
            (Real.rpow_nonneg hs0.le _)
      _ = M := by
          rw [hQdef, hMdef, ← hpow]
          ring
  have hsumb : ‖∑ b ∈ Finset.range J, Elimination.complexProfileJet word (fun y => radialPower (d' - b) s *
      (formalTerm B (e.val + 1) k b q s y *
        (C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y))) z‖ ≤ (J : ℝ) * M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfinal : (J : ℝ) * gevreyBase C ^ (J + 2) ≤ errorBase C ^ (J + 1) :=
    nat_mul_pow_le_errorPow (one_le_gevreyBase C) J
  have hpow2 : s ^ ((A.degree e : ℝ) - 1) * s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) =
      s ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) := by
    rw [← Real.rpow_add hs0, slowWordDegree_cons A.degree e hek]
    congr 1; push_cast; ring
  have hX0 : 0 ≤ s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J) * logWeight q s ^ length :=
    mul_nonneg (Real.rpow_nonneg hs0.le _) hl
  calc s ^ ((A.degree e : ℝ) - 1) * ‖∑ b ∈ Finset.range J, Elimination.complexProfileJet word
        (fun y => radialPower (d' - b) s * (formalTerm B (e.val + 1) k b q s y *
          (C.coefficient q R e s y - radialSlowPartial A e (J - b) q s y))) z‖
      ≤ s ^ ((A.degree e : ℝ) - 1) * ((J : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsumb (Real.rpow_nonneg hs0.le _)
    _ = 2 ^ D * formalConst C * ((J : ℝ) * gevreyBase C ^ (J + 2)) * (J.factorial : ℝ) *
          ((s ^ ((A.degree e : ℝ) - 1) * s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J)) *
            logWeight q s ^ length) := by rw [hMdef]; ring
    _ ≤ 2 ^ D * formalConst C * errorBase C ^ (J + 1) * (J.factorial : ℝ) *
          ((s ^ ((A.degree e : ℝ) - 1) * s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J)) *
            logWeight q s ^ length) := by
        have : 0 ≤ (s ^ ((A.degree e : ℝ) - 1) * s ^ ((d' : ℝ) + (radialJetWeight S word : ℝ) - J)) *
            logWeight q s ^ length :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs0.le _)) hl
        gcongr
    _ = _ := by rw [hpow2]

end Residual

section Outer

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem constant_le_errorBase : B.constant ≤ errorBase C := by
  have h1 : B.constant ≤ gevreyBase C := (le_max_left _ _).trans (le_max_left _ _)
  have h2 := one_le_gevreyBase C
  unfold errorBase
  nlinarith

/-- The outer value of the error: a geometric Gevrey tail. -/
theorem norm_jet_radialError_outer (ε : ℝ) (hε0 : 0 < ε) (hεG : 4 * B.constant * ε ≤ 1)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    {J : ℕ} (hJ1 : 1 ≤ J) (hJε : (J : ℝ) ≤ ε * R) (word : List (Fin (S.count + 1 + p)))
    (hword : word.length ≤ D) {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (radialError C ε J i k q R R) z‖ ≤
      (4 / 3) * formalConst C * errorBase C ^ (J + 1) * (J.factorial : ℝ) *
        (R ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - J) *
          logWeight q R ^ length) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hqR : q ≤ R := by linarith
  have hR0 : 0 < R := hq0.trans_le hqR
  have hU := isOpen_coefBox C R
  set K := outerOrder ε R with hKdef
  have hJfl : J ≤ ⌊ε * R⌋₊ := Nat.le_floor hJε
  have hK : K = ⌊ε * R⌋₊ := by rw [hKdef, outerOrder]; exact max_eq_right (hJ1.trans hJfl)
  have hJK : J ≤ K := hK ▸ hJfl
  have hKR : (K : ℝ) ≤ ε * R := by rw [hK]; exact Nat.floor_le (by positivity)
  set d : ℚ := slowWordDegree A.degree i k
  have heq : ∀ y ∈ C.box R, radialError C ε J i k q R R y =
      (fun y => ∑ j ∈ Finset.Ico J K, radialPower (d - j) R * formalTerm B i k j q R y) y := by
    intro y hy
    unfold radialError
    rw [radialValue_outer C ε hik hk q R y, ← outerOrder, ← hKdef,
      radialWordPartial_eq C hik hk K hq0 hqR le_rfl hy]
    unfold formalWord
    beta_reduce
    rw [Finset.sum_Ico_eq_sub _ hJK]
  have hT : ∀ j, AnalyticOnNhd ℂ (formalTerm B i k j q R) (C.box R) :=
    fun j => analyticOnNhd_formalTerm C hik hk j hq0 hqR le_rfl
  rw [complexProfileJet_congr hU heq word z hz,
    complexProfileJet_sum hU _ (fun j _ => analyticOnNhd_const.mul (hT j)) word hz]
  have hl : 0 ≤ logWeight q R ^ length :=
    pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hqR)) _
  have hFC := formalConst_nonneg C
  have hterm : ∀ j ∈ Finset.Ico J K, ‖Elimination.complexProfileJet word
      (fun y => radialPower (d - j) R * formalTerm B i k j q R y) z‖ ≤
      formalConst C * (R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) * logWeight q R ^ length) *
        (B.constant ^ (j + 1) * (j.factorial : ℝ) / R ^ j) := by
    intro j _
    rw [complexProfileJet_const_mul hU (hT j) _ word z hz, norm_mul, norm_radialPower _ hR0]
    have h := norm_jet_formalTerm_le C hik hk j hq0 hqR le_rfl hword hz
    have hpow : R ^ (((d - j : ℚ)) : ℝ) = R ^ (d : ℝ) / R ^ j := by
      push_cast
      rw [Real.rpow_sub hR0, Real.rpow_natCast]
    rw [hpow]
    calc R ^ (d : ℝ) / R ^ j * ‖Elimination.complexProfileJet word (formalTerm B i k j q R) z‖
        ≤ R ^ (d : ℝ) / R ^ j * (formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
          (R ^ (radialJetWeight S word : ℝ) * logWeight q R ^ length)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have htail := gevrey_tail_le (G := B.constant) (R := R) (θ := 1 / 4) (J := J) (K := K)
    B.constant_positive.le hR0 (by norm_num) (by norm_num) (by
      calc B.constant * K ≤ B.constant * (ε * R) :=
            mul_le_mul_of_nonneg_left hKR B.constant_positive.le
        _ = (B.constant * ε) * R := by ring
        _ ≤ (1 / 4) * R := by
            apply mul_le_mul_of_nonneg_right _ hR0.le; linarith)
  have hA0 : 0 ≤ formalConst C * (R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) *
      logWeight q R ^ length) := by
    have : 0 ≤ R ^ (d : ℝ) := Real.rpow_nonneg hR0.le _
    have : 0 ≤ R ^ (radialJetWeight S word : ℝ) := Real.rpow_nonneg hR0.le _
    positivity
  have hGJ : B.constant ^ (J + 1) ≤ errorBase C ^ (J + 1) :=
    pow_le_pow_left₀ B.constant_positive.le (constant_le_errorBase C) _
  calc ‖∑ j ∈ Finset.Ico J K, Elimination.complexProfileJet word
        (fun y => radialPower (d - j) R * formalTerm B i k j q R y) z‖
      ≤ ∑ j ∈ Finset.Ico J K, formalConst C * (R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) *
          logWeight q R ^ length) * (B.constant ^ (j + 1) * (j.factorial : ℝ) / R ^ j) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = formalConst C * (R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) *
          logWeight q R ^ length) * ∑ j ∈ Finset.Ico J K,
            B.constant ^ (j + 1) * (j.factorial : ℝ) / R ^ j := by rw [Finset.mul_sum]
    _ ≤ formalConst C * (R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) *
          logWeight q R ^ length) * ((1 - 1 / 4)⁻¹ *
            (B.constant ^ (J + 1) * (J.factorial : ℝ) / R ^ J)) :=
        mul_le_mul_of_nonneg_left htail hA0
    _ = (4 / 3) * formalConst C * B.constant ^ (J + 1) * (J.factorial : ℝ) *
          ((R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) / R ^ J) * logWeight q R ^ length) := by
        norm_num; ring
    _ ≤ (4 / 3) * formalConst C * errorBase C ^ (J + 1) * (J.factorial : ℝ) *
          ((R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) / R ^ J) * logWeight q R ^ length) := by
        have : 0 ≤ (R ^ (d : ℝ) * R ^ (radialJetWeight S word : ℝ) / R ^ J) * logWeight q R ^ length := by
          have : 0 ≤ R ^ (d : ℝ) := Real.rpow_nonneg hR0.le _
          have : 0 ≤ R ^ (radialJetWeight S word : ℝ) := Real.rpow_nonneg hR0.le _
          positivity
        gcongr
    _ = _ := by
        congr 2
        rw [← Real.rpow_add hR0, ← Real.rpow_natCast, ← Real.rpow_sub hR0]

end Outer

end Hilbert16.AdditivePrimitives
