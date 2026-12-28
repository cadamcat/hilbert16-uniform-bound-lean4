import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Inner estimates of the outer-normalized radial primitives

At the inner endpoint the logarithmic weight is one. The comparison at a
shifted slow order `J + J₀`, together with the finitely many omitted formal
terms, gives the normalized Gevrey remainder for every admissible order `J`;
the extra factorial is cancelled by the extra power of the radius because the
order stays below a proportional cutoff.
Source: `06-additive.tex:949–968`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem logWeight_self {q : ℝ} (hq : 0 < q) : logWeight q q = 1 := by
  simp [logWeight, div_self hq.ne']

/-- Factorials grow slower than powers below the radius. -/
theorem factorial_div_pow_le {q : ℝ} (hq : 0 < q) {J j : ℕ} (hJj : J ≤ j) (hjq : (j : ℝ) ≤ q) :
    (j.factorial : ℝ) / q ^ j ≤ (J.factorial : ℝ) / q ^ J := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hJj
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hj : ((J + n : ℕ) : ℝ) ≤ q := by
      have : ((J + n : ℕ) : ℝ) ≤ ((J + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    refine le_trans ?_ (ih (by omega) hj)
    rw [show J + (n + 1) = (J + n) + 1 by ring, Nat.factorial_succ, pow_succ]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((J + n : ℕ) : ℝ) + 1 ≤ q := by
      have := hjq; push_cast at this ⊢; linarith
    have h2 : 0 ≤ ((J + n).factorial : ℝ) * q ^ (J + n) := by positivity
    push_cast at h1 h2 ⊢
    nlinarith

/-- The sum of the error constants over all word lengths. -/
def errSum : ℝ := ∑ d ∈ Finset.range (length + 1), errConst C d

theorem errConst_le_errSum {d : ℕ} (hd : d ≤ length) : errConst C d ≤ errSum C :=
  Finset.single_le_sum (f := errConst C) (fun d _ => errConst_nonneg C d)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

theorem errSum_nonneg : 0 ≤ errSum C :=
  Finset.sum_nonneg fun d _ => errConst_nonneg C d

/-- Splitting the actual value into the error and the formal truncation at the inner point. -/
theorem value_sub_partial_eq (ε : ℝ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) {q R : ℝ}
    (hq0 : 0 < q) (hqR : q ≤ R) {J J' : ℕ} (hJJ' : J ≤ J') {x : ComplexSpace (S.count + 1 + p)}
    (hx : x ∈ C.box R) :
    radialValue C ε i k q R q x - radialWordPartial B i k J q q x =
      radialError C ε J' i k q R q x + ∑ j ∈ Finset.Ico J J',
        radialPower (slowWordDegree A.degree i k - j) q * formalTerm B i k j q q x := by
  rw [radialWordPartial_eq C hik hk J hq0 le_rfl hqR hx]
  unfold radialError formalWord
  rw [Finset.sum_Ico_eq_sub _ hJJ']
  ring

theorem rpow_sub_nat_eq {q : ℝ} (hq : 0 < q) (w : ℝ) (n : ℕ) : q ^ (w - n) = q ^ w / q ^ n := by
  rw [Real.rpow_sub hq, Real.rpow_natCast]

theorem norm_radialPower_inv (d : ℚ) {q : ℝ} (hq : 0 < q) :
    ‖(radialPower d q)⁻¹‖ = q ^ (-(d : ℝ)) := by
  rw [norm_inv, norm_radialPower d hq, Real.rpow_neg hq.le]

/-- The normalized inner Gevrey remainder below the proportional cutoff. -/
theorem inner_remainder_le (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hεG : 4 * B.constant * ε ≤ 1)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D) {J : ℕ}
    (hJq : ((J + comparisonOrder (A := A) (D := D) : ℕ) : ℝ) ≤ min C.cutoff ε * q)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (fun x => (radialPower (slowWordDegree A.degree i k) q)⁻¹ *
        (radialValue C ε i k q R q x - radialWordPartial B i k J q q x)) z‖ ≤
      (errSum C + comparisonOrder (A := A) (D := D) * formalConst C) *
        errorBase C ^ comparisonOrder (A := A) (D := D) * errorBase C ^ (J + 1) *
          (J.factorial : ℝ) * q ^ ((radialJetWeight S word : ℝ) - J) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hqR : q ≤ R := by linarith
  have hU := isOpen_coefBox C R
  set J0 := comparisonOrder (A := A) (D := D) with hJ0def
  set J' := J + J0 with hJ'def
  have hc1 : min C.cutoff ε ≤ C.cutoff := min_le_left _ _
  have hc2 : min C.cutoff ε ≤ ε := min_le_right _ _
  have hJ'c : (J' : ℝ) ≤ C.cutoff * q := hJq.trans (mul_le_mul_of_nonneg_right hc1 hq0.le)
  have hJ'e : (J' : ℝ) ≤ ε * q := hJq.trans (mul_le_mul_of_nonneg_right hc2 hq0.le)
  have hJ'q : (J' : ℝ) ≤ q := hJ'e.trans (by nlinarith)
  set d : ℚ := slowWordDegree A.degree i k with hd
  set wt : ℝ := (radialJetWeight S word : ℝ) with hwt
  have hErr := (paramAnalytic_radialError C ε J' hik hk hq hR).analytic q ⟨le_rfl, hqR⟩
  have hT : ∀ j, AnalyticOnNhd ℂ (formalTerm B i k j q q) (C.box R) :=
    fun j => analyticOnNhd_formalTerm C hik hk j hq0 le_rfl hqR
  have hS : AnalyticOnNhd ℂ (fun x => ∑ j ∈ Finset.Ico J J', radialPower (d - j) q *
      formalTerm B i k j q q x) (C.box R) := fun x hx =>
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hT j x hx)
  have heq : ∀ x ∈ C.box R, (fun x => (radialPower d q)⁻¹ *
      (radialValue C ε i k q R q x - radialWordPartial B i k J q q x)) x =
      (fun x => (radialPower d q)⁻¹ * (radialError C ε J' i k q R q x +
        ∑ j ∈ Finset.Ico J J', radialPower (d - j) q * formalTerm B i k j q q x)) x := by
    intro x hx
    simp only
    rw [value_sub_partial_eq C ε hik hk hq0 hqR (by omega : J ≤ J') hx]
  have hsum' : AnalyticOnNhd ℂ (fun x => radialError C ε J' i k q R q x + ∑ j ∈ Finset.Ico J J',
      radialPower (d - j) q * formalTerm B i k j q q x) (C.box R) := hErr.add hS
  rw [complexProfileJet_congr hU heq word z hz,
    complexProfileJet_const_mul hU hsum' _ word z hz,
    show (fun x => radialError C ε J' i k q R q x + ∑ j ∈ Finset.Ico J J', radialPower (d - j) q *
      formalTerm B i k j q q x) = radialError C ε J' i k q R q + fun x => ∑ j ∈ Finset.Ico J J',
        radialPower (d - j) q * formalTerm B i k j q q x from rfl,
    complexProfileJet_add hU hErr hS word z hz,
    complexProfileJet_sum hU _ (fun j _ => analyticOnNhd_const.mul (hT j)) word hz,
    norm_mul, norm_radialPower_inv d hq0]
  -- the error part
  have hcomp := radialError_comparison C ε hε0 hεG (J := J') (by omega) hq hR le_rfl hqR hJ'c hJ'e
    (k - i) k (Nat.sub_le k i) hk q ⟨le_rfl, hqR⟩ word hword z hz
  rw [Nat.sub_sub_self hik, logWeight_self hq0, one_pow, mul_one] at hcomp
  have hE : q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word (radialError C ε J' i k q R q) z‖ ≤
      errSum C * errorBase C ^ J0 * errorBase C ^ (J + 1) * (q ^ wt * ((J.factorial : ℝ) / q ^ J)) := by
    have hX := errConst_le_errSum C (d := k - i) (by omega)
    have hpow : q ^ (-(d : ℝ)) * q ^ ((d : ℝ) + wt - J') = q ^ wt / q ^ J' := by
      rw [← Real.rpow_add hq0, ← rpow_sub_nat_eq hq0]; congr 1; ring
    have hfac := factorial_div_pow_le hq0 (J := J) (j := J') (by omega) hJ'q
    have hHb := one_le_errorBase C
    have hb0 : 0 ≤ errorBase C ^ (J' + 1) * (J'.factorial : ℝ) := by positivity
    calc q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word (radialError C ε J' i k q R q) z‖
        ≤ q ^ (-(d : ℝ)) * (errConst C (k - i) * (errorBase C ^ (J' + 1) * (J'.factorial : ℝ)) *
            q ^ ((d : ℝ) + wt - J')) :=
          mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hq0.le _)
      _ = errConst C (k - i) * errorBase C ^ (J' + 1) * (q ^ wt * ((J'.factorial : ℝ) / q ^ J')) := by
          rw [← mul_assoc, mul_comm (q ^ (-(d : ℝ))), mul_assoc, hpow]; ring
      _ ≤ errSum C * errorBase C ^ (J' + 1) * (q ^ wt * ((J.factorial : ℝ) / q ^ J)) := by
          have h0 : 0 ≤ q ^ wt := Real.rpow_nonneg hq0.le _
          have := errConst_nonneg C (k - i)
          gcongr
          exact mul_nonneg (errSum_nonneg C) (by positivity)
      _ = _ := by rw [hJ'def, show J + J0 + 1 = (J + 1) + J0 by ring, pow_add]; ring
  -- the formal part
  have hF : q ^ (-(d : ℝ)) * ‖∑ j ∈ Finset.Ico J J', Elimination.complexProfileJet word
      (fun x => radialPower (d - j) q * formalTerm B i k j q q x) z‖ ≤
      J0 * formalConst C * errorBase C ^ J0 * errorBase C ^ (J + 1) *
        (q ^ wt * ((J.factorial : ℝ) / q ^ J)) := by
    have hterm : ∀ j ∈ Finset.Ico J J', q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word
        (fun x => radialPower (d - j) q * formalTerm B i k j q q x) z‖ ≤
        formalConst C * errorBase C ^ J0 * errorBase C ^ (J + 1) *
          (q ^ wt * ((J.factorial : ℝ) / q ^ J)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [complexProfileJet_const_mul hU (hT j) _ word z hz, norm_mul, norm_radialPower _ hq0]
      have h := norm_jet_formalTerm_le C hik hk j hq0 le_rfl hqR hword hz
      rw [logWeight_self hq0, one_pow, mul_one] at h
      have hpow : q ^ (-(d : ℝ)) * q ^ (((d - j : ℚ)) : ℝ) = 1 / q ^ j := by
        rw [← Real.rpow_add hq0]; push_cast
        rw [show -(d : ℝ) + ((d : ℝ) - j) = 0 - j by ring, rpow_sub_nat_eq hq0, Real.rpow_zero]
      have hfac := factorial_div_pow_le hq0 (J := J) (j := j) hj.1 (by
        have : (j : ℝ) ≤ J' := by exact_mod_cast hj.2.le
        linarith)
      have hG : B.constant ^ (j + 1) ≤ errorBase C ^ J0 * errorBase C ^ (J + 1) := by
        rw [← pow_add]
        calc B.constant ^ (j + 1) ≤ errorBase C ^ (j + 1) :=
              pow_le_pow_left₀ B.constant_positive.le (constant_le_errorBase C) _
          _ ≤ errorBase C ^ (J0 + (J + 1)) := pow_le_pow_right₀ (one_le_errorBase C) (by omega)
      have hFC := formalConst_nonneg C
      have h0 : 0 ≤ q ^ wt := Real.rpow_nonneg hq0.le _
      calc q ^ (-(d : ℝ)) * (q ^ (((d - j : ℚ)) : ℝ) *
            ‖Elimination.complexProfileJet word (formalTerm B i k j q q) z‖)
          ≤ q ^ (-(d : ℝ)) * (q ^ (((d - j : ℚ)) : ℝ) * (formalConst C *
              (B.constant ^ (j + 1) * (j.factorial : ℝ)) * q ^ wt)) := by
            gcongr
        _ = formalConst C * B.constant ^ (j + 1) * (q ^ wt * ((j.factorial : ℝ) / q ^ j)) := by
            rw [← mul_assoc, hpow]; ring
        _ ≤ formalConst C * (errorBase C ^ J0 * errorBase C ^ (J + 1)) *
            (q ^ wt * ((J.factorial : ℝ) / q ^ J)) := by
            have := B.constant_positive
            gcongr
            exact mul_nonneg hFC (by have := one_le_errorBase C; positivity)
        _ = _ := by ring
    calc q ^ (-(d : ℝ)) * ‖∑ j ∈ Finset.Ico J J', Elimination.complexProfileJet word
          (fun x => radialPower (d - j) q * formalTerm B i k j q q x) z‖
        ≤ ∑ j ∈ Finset.Ico J J', q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word
          (fun x => radialPower (d - j) q * formalTerm B i k j q q x) z‖ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hq0.le _)
      _ ≤ ∑ _j ∈ Finset.Ico J J', formalConst C * errorBase C ^ J0 * errorBase C ^ (J + 1) *
          (q ^ wt * ((J.factorial : ℝ) / q ^ J)) := Finset.sum_le_sum hterm
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hJ'def, Nat.add_sub_cancel_left]
          ring
  have hsplit : q ^ ((radialJetWeight S word : ℝ) - J) = q ^ wt / q ^ J := rpow_sub_nat_eq hq0 _ _
  calc q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word (radialError C ε J' i k q R q) z +
        ∑ j ∈ Finset.Ico J J', Elimination.complexProfileJet word
          (fun x => radialPower (d - j) q * formalTerm B i k j q q x) z‖
      ≤ q ^ (-(d : ℝ)) * ‖Elimination.complexProfileJet word (radialError C ε J' i k q R q) z‖ +
        q ^ (-(d : ℝ)) * ‖∑ j ∈ Finset.Ico J J', Elimination.complexProfileJet word
          (fun x => radialPower (d - j) q * formalTerm B i k j q q x) z‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hq0.le _)
    _ ≤ _ := add_le_add hE hF
    _ = _ := by rw [hsplit]; ring

end Hilbert16.AdditivePrimitives
