import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Integral bound of the endpoint layers along the polygon
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have hp : ∏ i ∈ Finset.range 10, ((i + 11 : ℝ) / (i + 10)) = 2 := by
    norm_num [Finset.prod_range_succ]
  have heq : Real.log 2 = ∑ i ∈ Finset.range 10, Real.log ((i + 11 : ℝ) / (i + 10)) := by
    rw [← hp, Real.log_prod]
    intro i hi
    positivity
  have hterms : ∀ i ∈ Finset.range 10,
      (1 : ℝ) / (i + 11) ≤ Real.log ((i + 11 : ℝ) / (i + 10)) := by
    intro i hi
    have hpos : 0 < ((i + 11 : ℝ) / (i + 10)) := by positivity
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (((i + 11 : ℝ) / (i + 10))⁻¹) = (i + 10) / (i + 11) := by
      field_simp
    rw [hinv] at h
    have hfrac : (1 : ℝ) - (i + 10) / (i + 11) = 1 / (i + 11) := by
      field_simp
      ring
    rw [← hfrac]
    exact h
  have hsum : (2 : ℝ) / 3 < ∑ i ∈ Finset.range 10, (1 : ℝ) / (i + 11) := by
    norm_num [Finset.sum_range_succ]
  rw [heq]
  exact hsum.trans_le (Finset.sum_le_sum fun i hi => hterms i hi)

private lemma log_five_gt_three_halves : (3 : ℝ) / 2 < Real.log 5 := by
  have hlog54 : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    norm_num at h ⊢
    exact h
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    calc
      Real.log 5 = Real.log (4 * (5 / 4)) := by norm_num
      _ = Real.log 4 + Real.log (5 / 4) := Real.log_mul (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 + Real.log (5 / 4) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        ring
  rw [hlog5]
  have := log_two_gt_two_thirds
  linarith

private lemma exp_neg_quarter_pow (k : ℕ) :
    Real.exp (-(k : ℝ) / 4) ≤ (4 / 5 : ℝ) ^ k := by
  have hbase : Real.exp (-(1 : ℝ) / 4) ≤ (4 / 5 : ℝ) := by
    have hrewrite : Real.exp (-(1 : ℝ) / 4) = (Real.exp (1 / 4))⁻¹ := by
      rw [show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring, Real.exp_neg]
    rw [hrewrite]
    calc
      (Real.exp (1 / 4))⁻¹ ≤ (5 / 4)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos (1 / 4)) (by norm_num : (0 : ℝ) < 5 / 4)).2 <|
          by linarith [Real.add_one_le_exp (1 / 4)]
      _ = 4 / 5 := by norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : Real.exp (-((k + 1 : ℕ) : ℝ) / 4) =
        Real.exp (-(k : ℝ) / 4) * Real.exp (-(1 : ℝ) / 4) := by
      have hexp : -((k + 1 : ℕ) : ℝ) / 4 =
          (-(k : ℝ) / 4) + (-(1 : ℝ) / 4) := by
        push_cast
        ring
      rw [hexp, Real.exp_add]
    rw [heq, pow_succ]
    exact mul_le_mul ih hbase (by positivity) (by positivity)

private lemma intervalIntegral_exp_neg_quarter (N : ℕ) :
    ∫ x in (0 : ℝ)..(N : ℝ) / 4, Real.exp (-x) ≤
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x : ℝ => Real.exp (-x)) (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (k : ℝ) / 4) (n := N)
      (by
        intro k hk
        have hc : ContinuousOn (fun x : ℝ => Real.exp (-x))
            (Set.uIcc ((k : ℝ) / 4) (((k + 1 : ℕ) : ℝ) / 4)) := by fun_prop
        exact hc.intervalIntegrable (μ := MeasureTheory.volume))
  have hsum' :
      ∑ k ∈ Finset.range N,
        ∫ x in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4), Real.exp (-x) =
        ∫ x in (0 : ℝ)..(N : ℝ) / 4, Real.exp (-x) := by simpa using hsum
  rw [← hsum']
  calc
    ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4),
        Real.exp (-x) ≤
      ∑ k ∈ Finset.range N, (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hstep : ∀ x ∈ Set.Icc ((k : ℝ) / 4) (((k + 1 : ℕ) : ℝ) / 4),
            Real.exp (-x) ≤ (4 / 5 : ℝ) ^ k := by
          intro x hx
          calc
            Real.exp (-x) ≤ Real.exp (-(k : ℝ) / 4) :=
              Real.exp_le_exp.mpr (by linarith [hx.1])
            _ ≤ (4 / 5 : ℝ) ^ k := exp_neg_quarter_pow k
        have hmono := intervalIntegral.integral_mono_on
            (show (k : ℝ) / 4 ≤ ((k + 1 : ℕ) : ℝ) / 4 by
              push_cast
              linarith)
            ((by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-x))
              (Set.uIcc ((k : ℝ) / 4) (((k + 1 : ℕ) : ℝ) / 4))).intervalIntegrable
                (μ := MeasureTheory.volume))
            ((continuousOn_const : ContinuousOn (fun _ : ℝ => (4 / 5 : ℝ) ^ k)
              (Set.uIcc ((k : ℝ) / 4) (((k + 1 : ℕ) : ℝ) / 4))).intervalIntegrable
                (μ := MeasureTheory.volume))
            hstep
        calc
          ∫ x in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4), Real.exp (-x) ≤
              ((((k + 1 : ℕ) : ℝ) / 4) - (k : ℝ) / 4) * (4 / 5 : ℝ) ^ k := by
                simpa [intervalIntegral.integral_const] using hmono
          _ = (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ k := by
                congr 1
                push_cast
                ring
    _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k := by
      rw [Finset.mul_sum]

private lemma intervalIntegral_exp_neg_le (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..a, Real.exp (-x) ≤ 5 / 4 := by
  let N : ℕ := ⌈4 * a⌉₊
  have hceil : 4 * a ≤ (N : ℝ) := by
    dsimp [N]
    exact_mod_cast (Nat.le_ceil (4 * a))
  have hlen : a ≤ (N : ℝ) / 4 := by nlinarith
  have hmono := intervalIntegral.integral_mono_interval
    (μ := MeasureTheory.volume) (c := 0) (d := (N : ℝ) / 4)
    (a := 0) (b := a) (by norm_num) ha hlen
    (by
      exact MeasureTheory.ae_of_all
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) ((N : ℝ) / 4)))
        (fun x => (Real.exp_pos (-x)).le))
    ((by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-x))
      (Set.uIcc (0 : ℝ) ((N : ℝ) / 4))).intervalIntegrable
        (μ := MeasureTheory.volume))
  have hgeom : (1 - (4 / 5 : ℝ)) *
      ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k = 1 - (4 / 5 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [ih]
  have hsum : ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k ≤ 5 := by
    have hpow : 0 ≤ (4 / 5 : ℝ) ^ N := by positivity
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k :=
      Finset.sum_nonneg fun k hk => by positivity
    nlinarith [hgeom]
  calc
    ∫ x in (0 : ℝ)..a, Real.exp (-x) ≤
        ∫ x in (0 : ℝ)..(N : ℝ) / 4, Real.exp (-x) := hmono
    _ ≤ (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k :=
      intervalIntegral_exp_neg_quarter N
    _ ≤ 5 / 4 := by nlinarith

private lemma norm_fin_append_le_max {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ) :
    ‖Fin.append f g‖ ≤ max ‖f‖ ‖g‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ max ‖f‖ ‖g‖)).2
  intro i
  refine Fin.addCases (m := m) (n := n) ?_ ?_ i
  · intro k
    simpa only [Fin.append_left] using
      (norm_le_pi_norm f k).trans (le_max_left ‖f‖ ‖g‖)
  · intro k
    simpa only [Fin.append_right] using
      (norm_le_pi_norm g k).trans (le_max_right ‖f‖ ‖g‖)

private lemma norm_weighted_exp_profile {E : ChargeList} (w : ComplexSpace E.count)
    (D : ℂ) (hD : 0 ≤ D.re) :
    ‖fun i => w i * Complex.exp (-(E.weight i : ℂ) * D)‖ ≤
      ‖w‖ * Real.exp (-D.re) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖w‖ * Real.exp (-D.re))).2
  intro i
  have hw : (1 : ℝ) ≤ (E.weight i : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (E.positive i)
  have hexp : Real.exp (-(E.weight i : ℝ) * D.re) ≤ Real.exp (-D.re) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    ‖w i * Complex.exp (-(E.weight i : ℂ) * D)‖ =
        ‖w i‖ * Real.exp (-(E.weight i : ℝ) * D.re) := by
          simp [Complex.norm_exp, Complex.mul_re]
    _ ≤ ‖w‖ * Real.exp (-D.re) :=
      mul_le_mul (norm_le_pi_norm w i) hexp (by positivity) (by positivity)

private lemma layerFastProfile_norm_decay (S : LayerSpec) (q D : ℂ)
    (w : LayerBoundedPoint S) (hD : 0 ≤ D.re) (hQD : 0 ≤ (q - D).re) :
    ‖layerFastProfile S q D w‖ ≤
      max ‖w.1‖ ‖w.2.1‖ * Real.exp (-min D.re (q - D).re) := by
  unfold layerFastProfile
  apply (norm_fin_append_le_max _ _).trans
  apply max_le
  · have h := norm_weighted_exp_profile w.1 D hD
    have hmin : min D.re (q - D).re ≤ D.re := min_le_left _ _
    calc
      ‖fun i => w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)‖ ≤
          ‖w.1‖ * Real.exp (-D.re) := h
      _ ≤ max ‖w.1‖ ‖w.2.1‖ * Real.exp (-min D.re (q - D).re) := by
        gcongr
        exact le_max_left _ _
  · have h := norm_weighted_exp_profile w.2.1 (q - D) hQD
    have hmin : min D.re (q - D).re ≤ (q - D).re := min_le_right _ _
    calc
      ‖fun i => w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))‖ ≤
          ‖w.2.1‖ * Real.exp (-(q - D).re) := h
      _ ≤ max ‖w.1‖ ‖w.2.1‖ * Real.exp (-min D.re (q - D).re) := by
        apply mul_le_mul
        · exact le_max_right _ _
        · exact Real.exp_le_exp.mpr (by linarith)
        · positivity
        · positivity

private lemma exp_neg_log_norm {q : ℂ} (hq : 0 < ‖q‖) :
    Real.exp (-Real.log ‖q‖) = ‖q‖⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hq]

/-- The endpoint layers are integrable along each segment of the polygon, with total mass at most three times the larger amplitude. -/
theorem layerFastProfile_integral_le (S : LayerSpec) {T : ℝ} (hT : 5 ≤ T) {q : ℂ}
    (hq : q ∈ clockSector T 3) (j : Fin 3) (w : LayerBoundedPoint S) :
    ∫ σ in (0 : ℝ)..1, ‖layerFastProfile S q (polygonPoint q j σ) w‖ * ‖polygonVelocity q j‖ ≤
      3 * max ‖w.1‖ ‖w.2.1‖ := by
  change T < q.re ∧ 3 * Real.log ‖q‖ < q.re at hq
  have hqreal : 5 < q.re := lt_of_le_of_lt hT hq.1
  have hqre_norm : q.re ≤ ‖q‖ := (le_abs_self q.re).trans (Complex.abs_re_le_norm q)
  have hqnorm : 5 < ‖q‖ := hqreal.trans_le hqre_norm
  let ell : ℝ := Real.log ‖q‖
  let M : ℝ := max ‖w.1‖ ‖w.2.1‖
  have hell : 3 / 2 < ell := by
    dsimp [ell]
    exact (log_five_gt_three_halves.trans (Real.log_lt_log (by norm_num) hqnorm))
  have hellpos : 0 < ell := by linarith
  have h3ell : 3 * ell < q.re := by simpa [ell] using hq.2
  have hqnorm_pos : 0 < ‖q‖ := lt_trans (by norm_num) hqnorm
  have hSre : (Complex.log q).re = ell := by simp [ell, Complex.log_re]
  have harg : |q.arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hSim : |(Complex.log q).im| ≤ Real.pi / 2 := by
    simpa [Complex.log_im] using harg
  have hSupper : ‖Complex.log q‖ ≤ ell + 2 := by
    have htriangle : ‖Complex.log q‖ ≤
        |(Complex.log q).re| + |(Complex.log q).im| := by
      calc
        ‖Complex.log q‖ =
            ‖((Complex.log q).re : ℂ) + ((Complex.log q).im : ℂ) * Complex.I‖ :=
              congrArg norm (Complex.re_add_im (Complex.log q)).symm
        _ ≤ ‖((Complex.log q).re : ℂ)‖ + ‖((Complex.log q).im : ℂ) * Complex.I‖ :=
              norm_add_le _ _
        _ = |(Complex.log q).re| + |(Complex.log q).im| := by simp
    calc
      ‖Complex.log q‖ ≤ |(Complex.log q).re| + |(Complex.log q).im| := htriangle
      _ ≤ ell + Real.pi / 2 := by
        rw [hSre, abs_of_pos hellpos]
        linarith
      _ ≤ ell + 2 := by linarith [Real.pi_le_four]
  have hExpNorm : Real.exp (-ell) = ‖q‖⁻¹ := by
    simpa [ell] using exp_neg_log_norm hqnorm_pos
  have hExpIntegral :
      ∫ σ in (0 : ℝ)..1, Real.exp (-ell * σ) ≤ 5 / (4 * ell) := by
    have hc := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => Real.exp (-x)) (a := 0) (b := 1) (c := ell) hellpos.ne'
    have hc' :
        ∫ σ in (0 : ℝ)..1, Real.exp (-ell * σ) =
          ell⁻¹ * ∫ x in (0 : ℝ)..ell, Real.exp (-x) := by
      simpa [smul_eq_mul] using hc
    calc
      ∫ σ in (0 : ℝ)..1, Real.exp (-ell * σ) =
          ell⁻¹ * ∫ x in (0 : ℝ)..ell, Real.exp (-x) := hc'
      _ ≤ ell⁻¹ * (5 / 4) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_le ell hellpos.le)
          (inv_nonneg.mpr hellpos.le)
      _ = 5 / (4 * ell) := by field_simp
  have hSratio : ‖Complex.log q‖ * (5 / (4 * ell)) ≤ 35 / 12 := by
    have hlinear : ell + 2 ≤ (7 / 3) * ell := by nlinarith
    calc
      ‖Complex.log q‖ * (5 / (4 * ell)) ≤ (ell + 2) * (5 / (4 * ell)) :=
        mul_le_mul_of_nonneg_right hSupper (by positivity)
      _ ≤ ((7 / 3) * ell) * (5 / (4 * ell)) :=
        mul_le_mul_of_nonneg_right hlinear (by positivity)
      _ = 35 / 12 := by field_simp; ring
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMdef : M = max ‖w.1‖ ‖w.2.1‖ := rfl
  have hell_over_q : ell ≤ ‖q‖ / 3 := by nlinarith [h3ell, hqre_norm]
  have hfour_over_q : 4 ≤ (4 / 5 : ℝ) * ‖q‖ := by nlinarith
  have hvelocity_middle :
      ‖q - 2 * Complex.log q‖ ≤ (37 / 15 : ℝ) * ‖q‖ := by
    have htri : ‖q - 2 * Complex.log q‖ ≤ ‖q‖ + 2 * ‖Complex.log q‖ := by
      calc
        ‖q - 2 * Complex.log q‖ ≤ ‖q‖ + ‖2 * Complex.log q‖ := norm_sub_le _ _
        _ = ‖q‖ + 2 * ‖Complex.log q‖ := by simp
    calc
      ‖q - 2 * Complex.log q‖ ≤ ‖q‖ + 2 * ‖Complex.log q‖ := htri
      _ ≤ ‖q‖ + 2 * ell + 4 := by linarith [hSupper]
      _ ≤ (37 / 15 : ℝ) * ‖q‖ := by nlinarith [hell_over_q, hfour_over_q]
  fin_cases j
  · have hpoint : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        ‖layerFastProfile S q (polygonPoint q 0 σ) w‖ *
            ‖polygonVelocity q 0‖ ≤
          M * ‖Complex.log q‖ * Real.exp (-ell * σ) := by
      intro σ hσ
      have hσ0 : 0 ≤ σ := hσ.1
      have hσ1 : σ ≤ 1 := hσ.2
      have hDre : ((σ : ℂ) * Complex.log q).re = ell * σ := by
        simp [Complex.mul_re, hSre, mul_comm]
      have hQDre : (q - (σ : ℂ) * Complex.log q).re = q.re - ell * σ := by
        simp [Complex.sub_re, hDre]
      have hDle : ell * σ ≤ q.re - ell * σ := by nlinarith [h3ell, hellpos]
      have hD : 0 ≤ ((σ : ℂ) * Complex.log q).re := by rw [hDre]; positivity
      have hQD : 0 ≤ (q - (σ : ℂ) * Complex.log q).re := by rw [hQDre]; linarith
      have hprofile := layerFastProfile_norm_decay S q ((σ : ℂ) * Complex.log q) w hD hQD
      rw [hDre, hQDre, min_eq_left hDle] at hprofile
      rw [← hMdef] at hprofile
      rw [← neg_mul] at hprofile
      have hprod :
          ‖layerFastProfile S q ((σ : ℂ) * Complex.log q) w‖ * ‖Complex.log q‖ ≤
            M * ‖Complex.log q‖ * Real.exp (-ell * σ) := by
        calc
          ‖layerFastProfile S q ((σ : ℂ) * Complex.log q) w‖ * ‖Complex.log q‖ ≤
              (M * Real.exp (-ell * σ)) * ‖Complex.log q‖ :=
                mul_le_mul_of_nonneg_right hprofile (norm_nonneg _)
          _ = M * ‖Complex.log q‖ * Real.exp (-ell * σ) := by ring
      simpa [polygonPoint, polygonStart, polygonVelocity, polygonOffset] using hprod
    have hmono := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      ((by
        unfold layerFastProfile polygonPoint polygonStart polygonVelocity polygonOffset
        fun_prop : ContinuousOn
        (fun σ : ℝ => ‖layerFastProfile S q (polygonPoint q 0 σ) w‖ *
          ‖polygonVelocity q 0‖) (Set.uIcc (0 : ℝ) 1)).intervalIntegrable
            (μ := MeasureTheory.volume))
      ((by fun_prop : ContinuousOn
        (fun σ : ℝ => M * ‖Complex.log q‖ * Real.exp (-ell * σ))
          (Set.uIcc (0 : ℝ) 1)).intervalIntegrable (μ := MeasureTheory.volume)) hpoint
    calc
      ∫ σ in (0 : ℝ)..1,
          ‖layerFastProfile S q (polygonPoint q 0 σ) w‖ * ‖polygonVelocity q 0‖ ≤
          M * ‖Complex.log q‖ * (5 / (4 * ell)) := by
            calc
              _ ≤ ∫ σ in (0 : ℝ)..1, M * ‖Complex.log q‖ * Real.exp (-ell * σ) := hmono
              _ = M * ‖Complex.log q‖ *
                  ∫ σ in (0 : ℝ)..1, Real.exp (-ell * σ) := by
                    rw [intervalIntegral.integral_const_mul]
              _ ≤ M * ‖Complex.log q‖ * (5 / (4 * ell)) :=
                    mul_le_mul_of_nonneg_left hExpIntegral (by positivity)
      _ ≤ 3 * M := by
        have hcoef : ‖Complex.log q‖ * (5 / (4 * ell)) ≤ 3 := by
          exact (hSratio.trans (by norm_num))
        calc
          M * ‖Complex.log q‖ * (5 / (4 * ell) : ℝ) ≤ M * 3 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hcoef hM
          _ = 3 * M := by ring
  · have hpoint : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        ‖layerFastProfile S q (polygonPoint q 1 σ) w‖ *
            ‖polygonVelocity q 1‖ ≤ M * Real.exp (-ell) *
              ‖q - 2 * Complex.log q‖ := by
      intro σ hσ
      have hσ0 : 0 ≤ σ := hσ.1
      have hσ1 : σ ≤ 1 := hσ.2
      let δ : ℝ := q.re - 2 * ell
      have hδ : 0 < δ := by dsimp [δ]; linarith [h3ell, hellpos]
      have hDre :
          (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)).re = ell + σ * δ := by
        simp [Complex.add_re, Complex.mul_re, Complex.sub_re, hSre, δ]
      have hQDre :
          (q - (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q))).re =
            ell + (1 - σ) * δ := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_re, hSre, δ]
        ring
      have hD : 0 ≤ (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)).re := by
        rw [hDre]
        positivity
      have hQD :
          0 ≤ (q - (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q))).re := by
        rw [hQDre]
        positivity
      have hDge : ell ≤ (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)).re := by
        rw [hDre]
        nlinarith [hσ0, hδ]
      have hQDge : ell ≤
          (q - (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q))).re := by
        rw [hQDre]
        have h1σ : 0 ≤ 1 - σ := by linarith
        nlinarith [h1σ, hδ]
      have hmin : ell ≤ min
          (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)).re
          (q - (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q))).re :=
        le_min hDge hQDge
      have hprofile := layerFastProfile_norm_decay S q
        (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)) w hD hQD
      rw [← hMdef] at hprofile
      have hprofile' :
          ‖layerFastProfile S q
            (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)) w‖ ≤
          M * Real.exp (-ell) := by
        calc
          ‖layerFastProfile S q
              (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)) w‖ ≤
              M * Real.exp (-min
                (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)).re
                (q - (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q))).re) := hprofile
          _ ≤ M * Real.exp (-ell) := by
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [hmin])) hM
      have hprod :
          ‖layerFastProfile S q
              (Complex.log q + (σ : ℂ) * (q - 2 * Complex.log q)) w‖ *
                ‖q - 2 * Complex.log q‖ ≤
            M * Real.exp (-ell) * ‖q - 2 * Complex.log q‖ :=
        mul_le_mul_of_nonneg_right hprofile' (norm_nonneg _)
      simpa [polygonPoint, polygonStart, polygonVelocity, polygonOffset] using hprod
    have hmono := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      ((by
        unfold layerFastProfile polygonPoint polygonStart polygonVelocity polygonOffset
        fun_prop : ContinuousOn
        (fun σ : ℝ => ‖layerFastProfile S q (polygonPoint q 1 σ) w‖ *
          ‖polygonVelocity q 1‖) (Set.uIcc (0 : ℝ) 1)).intervalIntegrable
            (μ := MeasureTheory.volume))
      ((continuousOn_const : ContinuousOn
        (fun _ : ℝ => M * Real.exp (-ell) * ‖q - 2 * Complex.log q‖)
          (Set.uIcc (0 : ℝ) 1)).intervalIntegrable (μ := MeasureTheory.volume)) hpoint
    have hnormcoefficient : Real.exp (-ell) * ‖q - 2 * Complex.log q‖ ≤ 3 := by
      rw [hExpNorm]
      have hv : ‖q - 2 * Complex.log q‖ ≤ (37 / 15 : ℝ) * ‖q‖ := hvelocity_middle
      calc
        ‖q‖⁻¹ * ‖q - 2 * Complex.log q‖ ≤
            ‖q‖⁻¹ * ((37 / 15 : ℝ) * ‖q‖) :=
              mul_le_mul_of_nonneg_left hv (by positivity)
        _ = 37 / 15 := by field_simp
        _ ≤ 3 := by norm_num
    calc
      ∫ σ in (0 : ℝ)..1,
          ‖layerFastProfile S q (polygonPoint q 1 σ) w‖ * ‖polygonVelocity q 1‖ ≤
          ∫ σ in (0 : ℝ)..1, M * Real.exp (-ell) * ‖q - 2 * Complex.log q‖ := hmono
      _ = M * Real.exp (-ell) * ‖q - 2 * Complex.log q‖ := by simp
      _ ≤ M * 3 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnormcoefficient hM
      _ = 3 * M := by ring
  · have hpoint : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        ‖layerFastProfile S q (polygonPoint q 2 σ) w‖ *
            ‖polygonVelocity q 2‖ ≤ M * ‖Complex.log q‖ *
              Real.exp (-ell * (1 - σ)) := by
      intro σ hσ
      have hσ0 : 0 ≤ σ := hσ.1
      have hσ1 : σ ≤ 1 := hσ.2
      have hDre :
          (q - Complex.log q + (σ : ℂ) * Complex.log q).re = q.re - ell * (1 - σ) := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, hSre]
        ring
      have hQDre :
          (q - (q - Complex.log q + (σ : ℂ) * Complex.log q)).re = ell * (1 - σ) := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, hSre]
        ring
      have hDle : ell * (1 - σ) ≤ q.re - ell * (1 - σ) := by
        have h1σ : 0 ≤ 1 - σ := by linarith
        have h1σle : 1 - σ ≤ 1 := by linarith
        nlinarith [h3ell, hellpos, h1σ, h1σle]
      have hD : 0 ≤ (q - Complex.log q + (σ : ℂ) * Complex.log q).re := by
        rw [hDre]
        have h1σ : 0 ≤ 1 - σ := by linarith
        nlinarith
      have hQD : 0 ≤ (q - (q - Complex.log q + (σ : ℂ) * Complex.log q)).re := by
        rw [hQDre]
        positivity
      have hprofile := layerFastProfile_norm_decay S q
        (q - Complex.log q + (σ : ℂ) * Complex.log q) w hD hQD
      rw [hDre, hQDre, min_eq_right hDle, ← hMdef] at hprofile
      rw [← neg_mul] at hprofile
      have hprod :
          ‖layerFastProfile S q (q - Complex.log q + (σ : ℂ) * Complex.log q) w‖ *
              ‖Complex.log q‖ ≤ M * ‖Complex.log q‖ *
                Real.exp (-ell * (1 - σ)) := by
        calc
          ‖layerFastProfile S q (q - Complex.log q + (σ : ℂ) * Complex.log q) w‖ *
              ‖Complex.log q‖ ≤
              (M * Real.exp (-ell * (1 - σ))) * ‖Complex.log q‖ := by
                exact mul_le_mul_of_nonneg_right hprofile (norm_nonneg _)
          _ = M * ‖Complex.log q‖ * Real.exp (-ell * (1 - σ)) := by ring
      simpa [polygonPoint, polygonStart, polygonVelocity, polygonOffset] using hprod
    have hmono := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      ((by
        unfold layerFastProfile polygonPoint polygonStart polygonVelocity polygonOffset
        fun_prop : ContinuousOn
        (fun σ : ℝ => ‖layerFastProfile S q (polygonPoint q 2 σ) w‖ *
          ‖polygonVelocity q 2‖) (Set.uIcc (0 : ℝ) 1)).intervalIntegrable
            (μ := MeasureTheory.volume))
      ((by fun_prop : ContinuousOn
        (fun σ : ℝ => M * ‖Complex.log q‖ * Real.exp (-ell * (1 - σ)))
          (Set.uIcc (0 : ℝ) 1)).intervalIntegrable (μ := MeasureTheory.volume)) hpoint
    have hExpReflect :
        ∫ σ in (0 : ℝ)..1, Real.exp (-ell * (1 - σ)) =
          ∫ σ in (0 : ℝ)..1, Real.exp (-ell * σ) := by
      simpa using (intervalIntegral.integral_comp_sub_left
        (f := fun x : ℝ => Real.exp (-ell * x)) (a := 0) (b := 1) (d := 1))
    calc
      ∫ σ in (0 : ℝ)..1,
          ‖layerFastProfile S q (polygonPoint q 2 σ) w‖ * ‖polygonVelocity q 2‖ ≤
          M * ‖Complex.log q‖ * (5 / (4 * ell)) := by
            calc
              _ ≤ ∫ σ in (0 : ℝ)..1,
                  M * ‖Complex.log q‖ * Real.exp (-ell * (1 - σ)) := hmono
              _ = M * ‖Complex.log q‖ *
                  ∫ σ in (0 : ℝ)..1, Real.exp (-ell * (1 - σ)) := by
                    rw [intervalIntegral.integral_const_mul]
              _ = M * ‖Complex.log q‖ *
                  ∫ σ in (0 : ℝ)..1, Real.exp (-ell * σ) := by rw [hExpReflect]
              _ ≤ M * ‖Complex.log q‖ * (5 / (4 * ell)) :=
                    mul_le_mul_of_nonneg_left hExpIntegral (by positivity)
      _ ≤ 3 * M := by
        have hcoef : ‖Complex.log q‖ * (5 / (4 * ell)) ≤ 3 :=
          hSratio.trans (by norm_num)
        calc
          M * ‖Complex.log q‖ * (5 / (4 * ell)) ≤ M * 3 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hcoef hM
          _ = 3 * M := by ring

end Hilbert16.OneRateLayers
