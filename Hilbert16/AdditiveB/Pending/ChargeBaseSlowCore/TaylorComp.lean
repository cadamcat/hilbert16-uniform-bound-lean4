import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
/-! # Taylor coefficients of a function of the dummy charge and an analytic state -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators
open Polynomial Asymptotics Metric

private lemma cauchyTaylorCoeff_eq_iteratedDeriv {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) (2 * ρ))) (n : ℕ) :
    cauchyTaylorCoeff ρ f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_iff_norm]
    exact hz.trans_lt (by linarith)
  have hd : DifferentiableOn ℂ f (closedBall (0 : ℂ) ρ) :=
    fun z hz => (hf z (hsub hz)).differentiableWithinAt
  have hci := hd.circleIntegral_one_div_sub_center_pow_smul hρ n
  have hcongr : (∮ z in C(0, ρ), z⁻¹ ^ (n + 1) * f z) =
      ∮ z in C(0, ρ), (1 / (z - 0) ^ (n + 1)) • f z := by
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    have hz0 : z ≠ 0 := by
      intro h0
      have hzn : ‖z‖ = ρ := by simpa [mem_sphere_iff_norm] using hz
      rw [h0, norm_zero] at hzn
      exact (hρ.ne' hzn.symm).elim
    simp [smul_eq_mul, sub_zero, one_div, ← inv_pow]
  unfold cauchyTaylorCoeff
  rw [hcongr, hci, smul_eq_mul, div_eq_mul_inv]
  have h2 : (2 * ↑Real.pi * Complex.I) ≠ (0 : ℂ) := Complex.two_pi_I_ne_zero
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp [h2, hfac]

private lemma iteratedDeriv_eval_factorial (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0 = (n.factorial : ℂ) * p.coeff n := by
  have heval : (fun z : ℂ => p.eval z) =
      fun z => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    ext z
    exact p.eval_eq_sum_range z
  have hcd : ∀ i ∈ Finset.range (p.natDegree + 1),
      ContDiffAt ℂ n (fun z : ℂ => p.coeff i * z ^ i) 0 := by
    intro i _hi
    exact ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => p.coeff i) 0).mul
      (analyticAt_id.pow i)).contDiffAt
  rw [heval, iteratedDeriv_fun_sum hcd]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases hn : n ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single n (fun i _ hi => ?_) (fun h => (h hn).elim)]
    · rw [if_pos rfl, mul_comm]
    · rw [if_neg (Ne.symm hi)]; simp
  · have hdeg : p.natDegree < n := by
      simpa [Finset.mem_range] using hn
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hine : n ≠ i := by
      have hi' : i < p.natDegree + 1 := Finset.mem_range.mp hi
      omega
    rw [if_neg hine]; simp

private lemma coeff_double_sum (k : ℕ) (cjl : ℕ → ℕ → ℂ) (T : ℂ[X]) :
    (∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        C (cjl j l) * T ^ l * X ^ j).coeff k =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        cjl j l * (T ^ l).coeff (k - j) := by
  simp_rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l _ => ?_
  have hjk : j ≤ k := by
    rw [Finset.mem_range] at hj
    omega
  rw [coeff_mul_X_pow', if_pos hjk, coeff_C_mul]

private lemma eval_double_sum (k : ℕ) (cjl : ℕ → ℕ → ℂ) (T : ℂ[X]) (z : ℂ) :
    (∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        C (cjl j l) * T ^ l * X ^ j).eval z =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        cjl j l * (T.eval z) ^ l * z ^ j := by
  simp_rw [← coe_evalRingHom z, map_sum, coe_evalRingHom, eval_mul, eval_pow, eval_C, eval_X]

/-- An analytic function that is `O(z^n)` at `0` has vanishing derivatives of order `< n`. -/
private lemma iteratedDeriv_eq_zero_of_isBigO_pow {f : ℂ → ℂ} {n m : ℕ}
    (hf : AnalyticAt ℂ f 0) (hm : m < n) (hO : f =O[nhds (0 : ℂ)] fun z => z ^ n) :
    iteratedDeriv m f 0 = 0 := by
  rw [isBigO_iff'] at hO
  obtain ⟨Cb, hCb, hCb_ev⟩ := hO
  rw [eventually_nhds_iff_ball] at hCb_ev
  obtain ⟨δ, hδ, hδb⟩ := hCb_ev
  obtain ⟨rAn, hrAn, hAn⟩ := hf.exists_ball_analyticOnNhd
  have hD0 : ‖iteratedDeriv m f 0‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hK : 0 < (m.factorial : ℝ) * Cb := by positivity
    set R : ℝ := min (δ / 2) (min (rAn / 2) (min 1 (ε / ((m.factorial : ℝ) * Cb))))
    have hRpos : 0 < R := by
      have h1 : 0 < δ / 2 := by positivity
      have h2 : 0 < rAn / 2 := by positivity
      have h3 : (0 : ℝ) < 1 := by norm_num
      have h4 : 0 < ε / ((m.factorial : ℝ) * Cb) := div_pos hε hK
      exact lt_min h1 (lt_min h2 (lt_min h3 h4))
    have hRδ : R ≤ δ / 2 := min_le_left _ _
    have hRr : R ≤ rAn / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hR1 : R ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hRε : R ≤ ε / ((m.factorial : ℝ) * Cb) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) rAn := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      rw [mem_ball_iff_norm]
      exact hz.trans_lt (lt_of_le_of_lt hRr (by linarith))
    have hdc : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
      hAn.differentiableOn.diffContOnCl_ball hsub
    have hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ Cb * R ^ n := by
      intro z hz
      have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
      have hzball : z ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_iff_norm, sub_zero, hzn]
        exact lt_of_le_of_lt hRδ (by linarith)
      have hle := hδb z hzball
      simpa [norm_pow, hzn] using hle
    have hderiv := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hRpos hdc hC
    have hmle : m ≤ n := le_of_lt hm
    have hRne : R ≠ 0 := hRpos.ne'
    have hpow : R ^ n / R ^ m = R ^ (n - m) := by
      have hsplit : R ^ n = R ^ (n - m) * R ^ m := by rw [← pow_add, Nat.sub_add_cancel hmle]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero _ hRne)]
    have hrewrite : (m.factorial : ℝ) * (Cb * R ^ n) / R ^ m =
        (m.factorial : ℝ) * Cb * R ^ (n - m) := by
      calc (m.factorial : ℝ) * (Cb * R ^ n) / R ^ m
          = (m.factorial : ℝ) * Cb * (R ^ n / R ^ m) := by field_simp [hRne]
        _ = (m.factorial : ℝ) * Cb * R ^ (n - m) := by rw [hpow]
    have hpowle : R ^ (n - m) ≤ R := by
      have hone : 1 ≤ n - m := by omega
      simpa [pow_one] using pow_le_pow_of_le_one hRpos.le hR1 hone
    have hnonneg : 0 ≤ (m.factorial : ℝ) * Cb := hK.le
    have hstep1 : (m.factorial : ℝ) * Cb * R ^ (n - m) ≤ (m.factorial : ℝ) * Cb * R :=
      mul_le_mul_of_nonneg_left hpowle hnonneg
    have hstep2 : (m.factorial : ℝ) * Cb * R ≤
        (m.factorial : ℝ) * Cb * (ε / ((m.factorial : ℝ) * Cb)) :=
      mul_le_mul_of_nonneg_left hRε hnonneg
    have hlast : (m.factorial : ℝ) * Cb * (ε / ((m.factorial : ℝ) * Cb)) = ε := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hK.ne']
    have hcoe : m.factorial * (Cb * R ^ n) / R ^ m =
        (m.factorial : ℝ) * (Cb * R ^ n) / R ^ m := by norm_cast
    calc ‖iteratedDeriv m f 0‖
        ≤ m.factorial * (Cb * R ^ n) / R ^ m := hderiv
      _ = (m.factorial : ℝ) * Cb * R ^ (n - m) := by rw [hcoe, hrewrite]
      _ ≤ (m.factorial : ℝ) * Cb * R := hstep1
      _ ≤ (m.factorial : ℝ) * Cb * (ε / ((m.factorial : ℝ) * Cb)) := hstep2
      _ = ε := hlast
      _ = 0 + ε := by ring
  exact norm_eq_zero.mp (le_antisymm hD0 (norm_nonneg _))

private theorem sphere_mem_center_add_real {c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    c + (r : ℂ) ∈ sphere c r := by
  rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem diskTaylorRemainder {c : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c r))
    (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M)
    (K : ℕ) {w : ℂ} (hw : ‖w‖ ≤ r / 2) :
    ‖f (c + w) - ∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i f c * w ^ i / (i.factorial : ℂ)‖ ≤
      (2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by
  have hmem_sph : c + (r : ℂ) ∈ sphere c r := sphere_mem_center_add_real hr.le
  have hM0 : 0 ≤ M := (norm_nonneg (f (c + (r : ℂ)))).trans (hM _ hmem_sph)
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  have hw_lt : ‖w‖ < r := lt_of_le_of_lt hw (by linarith)
  have hmem_ball : c + w ∈ ball c r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw_lt
  have h_taylor := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hmem_ball
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * (w ^ n * iteratedDeriv n f c)
  have h_taylor' : HasSum a (f (c + w)) := by
    simpa only [add_sub_cancel_left, smul_eq_mul] using h_taylor
  have ha_eq (n : ℕ) : a n = iteratedDeriv n f c * w ^ n / (n.factorial : ℂ) := by
    dsimp [a]
    ring
  have h_sum_split :
      HasSum (fun n ↦ a (n + (K + 1))) (f (c + w) - ∑ i ∈ Finset.range (K + 1), a i) := by
    rw [hasSum_nat_add_iff (K + 1)]
    have hcancel :
        f (c + w) - ∑ i ∈ Finset.range (K + 1), a i + ∑ i ∈ Finset.range (K + 1), a i = f (c + w) :=
      sub_add_cancel _ _
    rwa [hcancel]
  have h_eq_tsum : f (c + w) - ∑ i ∈ Finset.range (K + 1), a i = ∑' n, a (n + (K + 1)) :=
    h_sum_split.tsum_eq.symm
  have h_sum_eq : (∑ i ∈ Finset.range (K + 1), a i) =
      ∑ i ∈ Finset.range (K + 1), iteratedDeriv i f c * w ^ i / (i.factorial : ℂ) :=
    Finset.sum_congr rfl (fun i _ => ha_eq i)
  let b : ℕ → ℝ := fun n ↦ (M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) * (1 / 2 : ℝ) ^ n
  have hb_sum : HasSum b ((2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) := by
    have hgeom := hasSum_geometric_two.mul_left ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1))
    have hrew : ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * 2 =
        (2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by ring
    exact hrew ▸ hgeom
  have ha_le (n : ℕ) : ‖a (n + (K + 1))‖ ≤ b n := by
    set m := n + (K + 1)
    have hm_fact : (m.factorial : ℝ) ≠ 0 := by positivity
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hf hM
    have hnorm_a : ‖a m‖ = (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ‖iteratedDeriv m f c‖ := by
      dsimp [a]
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      ring
    have hbound_m : ‖a m‖ ≤ (M / r ^ m) * ‖w‖ ^ m := by
      rw [hnorm_a]
      have h1 : (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ‖iteratedDeriv m f c‖ ≤
          (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ((m.factorial : ℝ) * M / r ^ m) := by
        gcongr
      have h2 : (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ((m.factorial : ℝ) * M / r ^ m) =
          (M / r ^ m) * ‖w‖ ^ m := by
        field_simp
      exact h1.trans_eq h2
    have hr_pow : r ^ m = r ^ (K + 1) * r ^ n := by
      dsimp [m]; rw [add_comm, pow_add]
    have hw_pow : ‖w‖ ^ m = ‖w‖ ^ (K + 1) * ‖w‖ ^ n := by
      dsimp [m]; rw [add_comm, pow_add]
    have hdecomp : (M / r ^ m) * ‖w‖ ^ m =
        ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n := by
      rw [hr_pow, hw_pow]
      have h1 : M / (r ^ (K + 1) * r ^ n) = (M / r ^ (K + 1)) * (1 / r ^ n) := by ring
      rw [h1]
      calc (M / r ^ (K + 1)) * (1 / r ^ n) * (‖w‖ ^ (K + 1) * ‖w‖ ^ n)
        _ = ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ ^ n / r ^ n) := by ring
        _ = ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n := by rw [div_pow]
    have hratio : ‖w‖ / r ≤ 1 / 2 := by
      have h1 : ‖w‖ / r ≤ (r / 2) / r := div_le_div_of_nonneg_right hw hr.le
      have h2 : (r / 2) / r = 1 / 2 := by field_simp
      linarith
    have hratio_nonneg : 0 ≤ ‖w‖ / r := div_nonneg hw_nonneg hr.le
    have hpow_le : (‖w‖ / r) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hratio_nonneg hratio n
    have hcoeff_nonneg : 0 ≤ (M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by positivity
    have hfinal : ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n ≤
        ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
    rw [hdecomp] at hbound_m
    exact hbound_m.trans hfinal
  have h_norm := tsum_of_norm_bounded hb_sum ha_le
  have h_eq :
      f (c + w) - ∑ i ∈ Finset.range (K + 1), iteratedDeriv i f c * w ^ i / (i.factorial : ℂ) =
      ∑' n, a (n + (K + 1)) := by
    rw [← h_sum_eq, h_eq_tsum]
  rw [h_eq]
  exact h_norm

private def sliceJointDeriv (F : ℂ × ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => F
  | k + 1 => fun z => fderiv ℂ (sliceJointDeriv F k) z (1, 0)

private theorem sliceJointDeriv_analytic {F : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (sliceJointDeriv F k) O := by
  intro k
  induction k with
  | zero => exact hF
  | succ k ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem sliceJointDeriv_eq {F : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (k : ℕ) (l w : ℂ), (l, w) ∈ O →
      iteratedDeriv k (fun ζ => F (ζ, w)) l = sliceJointDeriv F k (l, w) := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro l w hlw
      rw [iteratedDeriv_succ]
      let V : Set ℂ := {ζ | (ζ, w) ∈ O}
      have hV : IsOpen V := hO.preimage (continuous_id.prodMk continuous_const)
      have hlV : l ∈ V := hlw
      have heq : (iteratedDeriv k (fun ζ => F (ζ, w))) =ᶠ[nhds l]
          (fun ζ => sliceJointDeriv F k (ζ, w)) := by
        filter_upwards [hV.mem_nhds hlV] with ζ hζ
        exact ih ζ w hζ
      rw [heq.deriv_eq]
      have hJointDiff : DifferentiableAt ℂ (sliceJointDeriv F k) (l, w) :=
        (sliceJointDeriv_analytic hO hF k (l, w) hlw).differentiableAt
      have hmap : HasDerivAt (fun ζ : ℂ => (ζ, w)) ((1 : ℂ), (0 : ℂ)) l :=
        HasDerivAt.prodMk (hasDerivAt_id l) (hasDerivAt_const l w)
      exact (hJointDiff.hasFDerivAt.comp_hasDerivAt l hmap).deriv

private theorem slice_iteratedDeriv_analytic {F : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (k : ℕ) :
    AnalyticOnNhd ℂ (fun w => iteratedDeriv k (fun ζ => F (ζ, w)) 0) {w | (0, w) ∈ O} := by
  let A : Set ℂ := {w | (0, w) ∈ O}
  have hA : IsOpen A := hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (sliceJointDeriv F k) O := sliceJointDeriv_analytic hO hF k
  have hpair : AnalyticOnNhd ℂ (fun w : ℂ => ((0 : ℂ), w)) A := fun _ _ =>
    analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : ℂ => sliceJointDeriv F k (0, w)) A :=
    hJoint.comp hpair (fun _ hw => hw)
  have hEq : A.EqOn (fun w => sliceJointDeriv F k (0, w))
      (fun w => iteratedDeriv k (fun ζ => F (ζ, w)) 0) :=
    fun w hw => (sliceJointDeriv_eq hO hF k 0 w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

private lemma exists_uniform_slice_remainder {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {c₀ c : ℂ}
    {F : ℂ → ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ => F pv.1 pv.2)
      (ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s))
    (hc : ‖c - c₀‖ ≤ s / 2) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ closedBall c (s / 4), ∀ z : ℂ, ‖z‖ ≤ ρ / 2 →
      ‖F z v - ∑ i ∈ Finset.range (K + 1),
          iteratedDeriv i (fun P => F P v) 0 * z ^ i / (i.factorial : ℂ)‖ ≤
        C * ‖z‖ ^ (K + 1) := by
  let JF : ℂ × ℂ → ℂ := fun pv => F pv.1 pv.2
  let S : Set (ℂ × ℂ) := sphere (0 : ℂ) ρ ×ˢ closedBall c (s / 4)
  have hSsub : S ⊆ ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s := by
    intro q hq
    rw [mem_prod] at hq
    have hqn : ‖q.1‖ = ρ := by
      have hq1 := hq.1
      rw [mem_sphere_iff_norm, sub_zero] at hq1
      exact hq1
    have hqv : ‖q.2 - c‖ ≤ s / 4 := mem_closedBall_iff_norm.mp hq.2
    rw [mem_prod]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, sub_zero, hqn]
      linarith
    · rw [mem_ball_iff_norm]
      calc ‖q.2 - c₀‖ ≤ ‖q.2 - c‖ + ‖c - c₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ s / 4 + s / 2 := add_le_add hqv hc
        _ < s := by linarith
  have hcont : ContinuousOn (fun q => ‖JF q‖) S :=
    continuous_norm.comp_continuousOn ((hF.continuousOn).mono hSsub)
  have hSc : IsCompact S := (isCompact_sphere (0 : ℂ) ρ).prod (isCompact_closedBall c (s / 4))
  obtain ⟨B, hB⟩ := bddAbove_def.mp (hSc.bddAbove_image hcont)
  have hB0 : 0 ≤ B := by
    have hmem : ((ρ : ℂ), c) ∈ S := by
      rw [mem_prod]
      refine ⟨?_, mem_closedBall_self (by positivity)⟩
      rw [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (norm_nonneg _).trans (hB _ (mem_image_of_mem (fun q => ‖JF q‖) hmem))
  refine ⟨2 * B / ρ ^ (K + 1), by positivity, ?_⟩
  intro v hv z hz
  have hvball : v ∈ closedBall c (s / 4) := hv
  have hfan : AnalyticOnNhd ℂ (fun P => F P v) (ball (0 : ℂ) (2 * ρ)) := by
    have hcur := hF.curry_left (y := v)
    have hdom : {x | (x, v) ∈ ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s} = ball (0 : ℂ) (2 * ρ) := by
      ext x
      constructor
      · intro hx
        rw [mem_setOf_eq, mem_prod] at hx
        exact hx.1
      · intro hx
        rw [mem_setOf_eq, mem_prod]
        refine ⟨hx, ?_⟩
        rw [mem_ball_iff_norm]
        have hvn : ‖v - c‖ ≤ s / 4 := mem_closedBall_iff_norm.mp hvball
        calc ‖v - c₀‖ ≤ ‖v - c‖ + ‖c - c₀‖ := by
              simpa using (norm_add_le (v - c) (c - c₀))
          _ ≤ s / 4 + s / 2 := add_le_add hvn hc
          _ < s := by linarith
    rw [hdom] at hcur
    exact hcur
  have hcl : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) := by
    intro x hx
    rw [mem_closedBall_iff_norm] at hx
    rw [mem_ball_iff_norm]
    exact hx.trans_lt (by linarith)
  have hdc : DiffContOnCl ℂ (fun P => F P v) (ball (0 : ℂ) ρ) :=
    hfan.differentiableOn.diffContOnCl_ball hcl
  have hbound : ∀ w ∈ sphere (0 : ℂ) ρ, ‖F w v‖ ≤ B := by
    intro w hw
    have hmem : (w, v) ∈ S := by
      rw [mem_prod]
      exact ⟨hw, hvball⟩
    exact hB _ (mem_image_of_mem (fun q => ‖JF q‖) hmem)
  simpa using diskTaylorRemainder hρ hdc hbound K hz

private lemma exists_state_lipschitz {ρ s η : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hη : 0 < η)
    (hηρ : η ≤ ρ) (hηs : η ≤ s / 8) {c₀ c : ℂ} (hc : ‖c - c₀‖ ≤ s / 2)
    {F : ℂ → ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ => F pv.1 pv.2)
      (ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z v₁ v₂ : ℂ, ‖z‖ ≤ η → ‖v₁ - c‖ ≤ η → ‖v₂ - c‖ ≤ η →
      ‖F z v₁ - F z v₂‖ ≤ M * ‖v₁ - v₂‖ := by
  let JF : ℂ × ℂ → ℂ := fun pv => F pv.1 pv.2
  let U : Set (ℂ × ℂ) := ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s
  let K : Set (ℂ × ℂ) := closedBall ((0 : ℂ), c) η
  have hKsub : K ⊆ U := by
    intro q hq
    have hqn : ‖q - ((0 : ℂ), c)‖ ≤ η := mem_closedBall_iff_norm.mp hq
    have hsplit : q - ((0 : ℂ), c) = (q.1, q.2 - c) := by ext <;> simp
    rw [hsplit, Prod.norm_mk] at hqn
    have hq1 : ‖q.1‖ ≤ η := (le_max_left _ _).trans hqn
    have hq2 : ‖q.2 - c‖ ≤ η := (le_max_right _ _).trans hqn
    rw [mem_prod]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, sub_zero]
      exact hq1.trans_lt (lt_of_le_of_lt hηρ (by linarith [hρ]))
    · rw [mem_ball_iff_norm]
      calc ‖q.2 - c₀‖ ≤ ‖q.2 - c‖ + ‖c - c₀‖ := by
            simpa using (norm_add_le (q.2 - c) (c - c₀))
        _ ≤ η + s / 2 := add_le_add hq2 hc
        _ ≤ s / 8 + s / 2 := by linarith
        _ < s := by linarith
  have hfcont : ContinuousOn (fun q => ‖fderiv ℂ JF q‖) K :=
    continuous_norm.comp_continuousOn (((hF.fderiv).continuousOn).mono hKsub)
  obtain ⟨M₀, hM₀⟩ := bddAbove_def.mp ((isCompact_closedBall ((0 : ℂ), c) η).bddAbove_image hfcont)
  set M : ℝ := max M₀ 0
  refine ⟨M, le_max_right _ _, ?_⟩
  have hM : ∀ q ∈ K, ‖fderiv ℂ JF q‖ ≤ M := by
    intro q hq
    exact le_trans (hM₀ _ (mem_image_of_mem (fun q => ‖fderiv ℂ JF q‖) hq)) (le_max_left _ _)
  intro z v₁ v₂ hz hv₁ hv₂
  let path : ℝ → ℂ := fun t => v₂ + (t : ℂ) * (v₁ - v₂)
  let derivFun : ℝ → ℂ := fun t =>
    (v₁ - v₂) • ((fderiv ℂ JF (z, path t)) (0, 1))
  have hpath_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖path t - c‖ ≤ η := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hconv : path t - c = (1 - (t : ℂ)) * (v₂ - c) + (t : ℂ) * (v₁ - c) := by
      simp [path]; ring
    rw [hconv]
    have htn : ‖(t : ℂ)‖ = t := by simpa [Complex.norm_real] using abs_of_nonneg ht0
    have h1n : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
      have hsub : (1 : ℂ) - (t : ℂ) = (1 - t : ℝ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
    calc ‖(1 - (t : ℂ)) * (v₂ - c) + (t : ℂ) * (v₁ - c)‖
        ≤ ‖(1 - (t : ℂ)) * (v₂ - c)‖ + ‖(t : ℂ) * (v₁ - c)‖ := norm_add_le _ _
      _ = ‖(1 - (t : ℂ))‖ * ‖v₂ - c‖ + ‖(t : ℂ)‖ * ‖v₁ - c‖ := by rw [norm_mul, norm_mul]
      _ = (1 - t) * ‖v₂ - c‖ + t * ‖v₁ - c‖ := by rw [h1n, htn]
      _ ≤ (1 - t) * η + t * η := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hv₂ (sub_nonneg.mpr ht1)
          · exact mul_le_mul_of_nonneg_left hv₁ ht0
      _ = η := by ring
  have hmemK : ∀ t ∈ Icc (0 : ℝ) 1, (z, path t) ∈ K := by
    intro t ht
    rw [mem_closedBall_iff_norm, show (z, path t) - ((0 : ℂ), c) = (z, path t - c) by ext <;> simp,
      Prod.norm_mk]
    exact max_le hz (hpath_ball t ht)
  let fpath : ℝ → ℂ := (JF ∘ Prod.mk z) ∘ path
  have hderiv_at : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt fpath (derivFun t) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpath_der : HasDerivAt path (v₁ - v₂) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa [path, one_mul] using (h1.mul_const (v₁ - v₂)).const_add v₂
    have hU : (z, path t) ∈ U := hKsub (hmemK t htI)
    have hJF : HasFDerivAt JF (fderiv ℂ JF (z, path t)) (z, path t) :=
      ((hF _ hU).differentiableAt).hasFDerivAt
    have hι : HasDerivAt (fun v : ℂ => (z, v)) ((0 : ℂ), (1 : ℂ)) (path t) :=
      (hasDerivAt_const (path t) z).prodMk (hasDerivAt_id (path t))
    have hslice := hJF.comp_hasDerivAt (path t) hι
    simpa [derivFun, fpath] using hslice.scomp t hpath_der
  have hcont : ContinuousOn derivFun (Icc (0 : ℝ) 1) := by
    have hpair : ContinuousOn (fun t : ℝ => (z, path t)) (Icc 0 1) := by
      refine continuous_const.continuousOn.prodMk ?_
      refine continuousOn_const.add ?_
      refine ContinuousOn.mul ?_ continuousOn_const
      exact Complex.continuous_ofReal.continuousOn
    have hfderiv_cont : ContinuousOn (fderiv ℂ JF) K :=
      ((hF.fderiv).continuousOn).mono hKsub
    have hfd : ContinuousOn (fun t => fderiv ℂ JF (z, path t)) (Icc 0 1) :=
      hfderiv_cont.comp hpair (fun t ht => hmemK t ht)
    have happ : ContinuousOn (fun t => (fderiv ℂ JF (z, path t)) ((0 : ℂ), 1)) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).continuous.comp_continuousOn hfd
    exact ((continuous_const : Continuous (fun _ : ℝ => v₁ - v₂)).continuousOn.smul happ)
  have hint : IntervalIntegrable derivFun MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont
  have hint_eq : ∫ t in (0 : ℝ)..1, derivFun t = JF (z, v₁) - JF (z, v₂) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_at hint
    simpa [fpath, path, JF, Function.comp_def] using hftc
  have hnorm_le : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖derivFun t‖ ≤ M * ‖v₁ - v₂‖ := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num)] at ht
      exact Ioc_subset_Icc_self ht
    have hmem := hmemK t htI
    have hdle : ‖(fderiv ℂ JF (z, path t)) ((0 : ℂ), 1)‖ ≤ M := by
      calc ‖(fderiv ℂ JF (z, path t)) ((0 : ℂ), 1)‖
          ≤ ‖fderiv ℂ JF (z, path t)‖ * ‖((0 : ℂ), (1 : ℂ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℂ JF (z, path t)‖ := by simp [Prod.norm_mk]
        _ ≤ M := hM _ hmem
    calc ‖derivFun t‖ = ‖v₁ - v₂‖ * ‖(fderiv ℂ JF (z, path t)) ((0 : ℂ), 1)‖ := by
          simp [derivFun, norm_smul]
      _ ≤ ‖v₁ - v₂‖ * M := mul_le_mul_of_nonneg_left hdle (norm_nonneg _)
      _ = M * ‖v₁ - v₂‖ := by ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  rw [hint_eq] at hint_norm
  simpa [JF, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num), mul_one] using hint_norm

private theorem cauchyTaylorCoeff_comp_of_pos {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {c₀ : ℂ}
    {F : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => F Pv.1 Pv.2) (ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) (2 * ρ)))
    (hgc : ∀ P ∈ ball (0 : ℂ) (2 * ρ), ‖g P - c₀‖ ≤ s / 2) (k : ℕ) :
    cauchyTaylorCoeff ρ (fun P => F P (g P)) k =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        iteratedDeriv l (fun v => cauchyTaylorCoeff ρ (fun P => F P v) j) (g 0) / (l.factorial : ℂ) *
          ((∑ i ∈ Finset.Icc 1 k, monomial i (cauchyTaylorCoeff ρ g i)) ^ l).coeff (k - j) := by
  let JF : ℂ × ℂ → ℂ := fun pv => F pv.1 pv.2
  have hJF : AnalyticOnNhd ℂ JF (ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s) := hF
  let c : ℂ := g 0
  have hc : ‖c - c₀‖ ≤ s / 2 := hgc 0 (mem_ball_self (by linarith))
  have hc_ball : c ∈ ball c₀ s := by
    rw [mem_ball_iff_norm]
    exact lt_of_le_of_lt hc (half_lt_self hs)
  let T : ℂ[X] := ∑ i ∈ Finset.Icc 1 k, monomial i (cauchyTaylorCoeff ρ g i)
  let Fj : ℕ → ℂ → ℂ := fun j v => cauchyTaylorCoeff ρ (fun P => F P v) j
  let Aj : ℕ → ℂ → ℂ := fun j v =>
    iteratedDeriv j (fun P => F P v) 0 / (j.factorial : ℂ)
  let cjl : ℕ → ℕ → ℂ := fun j l => iteratedDeriv l (Fj j) c / (l.factorial : ℂ)
  let Q : ℂ[X] := ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
    C (cjl j l) * T ^ l * X ^ j
  have hcoeff : Q.coeff k =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        cjl j l * (T ^ l).coeff (k - j) :=
    coeff_double_sum k cjl T
  have hcomp_on : AnalyticOnNhd ℂ (fun P => F P (g P)) (ball (0 : ℂ) (2 * ρ)) := by
    refine hF.comp₂ analyticOnNhd_id hg ?_
    intro P hP
    refine ⟨hP, ?_⟩
    rw [mem_ball_iff_norm]
    exact lt_of_le_of_lt (hgc P hP) (half_lt_self hs)
  have hgi (i : ℕ) : cauchyTaylorCoeff ρ g i = iteratedDeriv i g 0 / (i.factorial : ℂ) :=
    cauchyTaylorCoeff_eq_iteratedDeriv hρ hg i
  have hT0 : T.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    unfold T
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi0 : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    simp [coeff_monomial, hi0]
  have hTO : (fun z : ℂ => T.eval z) =O[nhds 0] (fun z => z) := by
    refine IsBigO.of_bound (∑ i ∈ Finset.Icc 1 k, ‖cauchyTaylorCoeff ρ g i‖) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hzn : ‖z‖ < 1 := by simpa [mem_ball_iff_norm, sub_zero] using hz
    have heval : T.eval z = ∑ i ∈ Finset.Icc 1 k, cauchyTaylorCoeff ρ g i * z ^ i := by
      unfold T
      simp_rw [← coe_evalRingHom z, map_sum, coe_evalRingHom, eval_monomial]
    rw [heval]
    calc ‖∑ i ∈ Finset.Icc 1 k, cauchyTaylorCoeff ρ g i * z ^ i‖
        ≤ ∑ i ∈ Finset.Icc 1 k, ‖cauchyTaylorCoeff ρ g i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.Icc 1 k, ‖cauchyTaylorCoeff ρ g i‖ * ‖z‖ ^ i := by
          simp_rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Finset.Icc 1 k, ‖cauchyTaylorCoeff ρ g i‖ * ‖z‖ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hpow : ‖z‖ ^ i ≤ ‖z‖ := by
            simpa [pow_one] using pow_le_pow_of_le_one (norm_nonneg z) hzn.le hi1
          exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (∑ i ∈ Finset.Icc 1 k, ‖cauchyTaylorCoeff ρ g i‖) * ‖z‖ := by
          rw [← Finset.sum_mul]
  have hpartial (z : ℂ) :
      c + T.eval z =
        ∑ i ∈ Finset.range (k + 1), iteratedDeriv i g 0 * z ^ i / (i.factorial : ℂ) := by
    have hφ : c + T.eval z = ∑ i ∈ Finset.range (k + 1), cauchyTaylorCoeff ρ g i * z ^ i := by
      have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : 0 ∉ Finset.Icc 1 k := by simp [Finset.mem_Icc]
      rw [hsplit, Finset.sum_insert hnot]
      have h0 : cauchyTaylorCoeff ρ g 0 = c := by
        rw [hgi 0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have htail : T.eval z = ∑ i ∈ Finset.Icc 1 k, cauchyTaylorCoeff ρ g i * z ^ i := by
        unfold T
        simp_rw [← coe_evalRingHom z, map_sum, coe_evalRingHom, eval_monomial]
      rw [h0, htail]
      simp [pow_zero, mul_one, add_comm]
    rw [hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgi i]
    ring
  have hg_sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) := by
    intro x hx
    rw [mem_closedBall_iff_norm] at hx
    rw [mem_ball_iff_norm]
    exact hx.trans_lt (by linarith)
  have hg_dc : DiffContOnCl ℂ g (ball (0 : ℂ) ρ) :=
    hg.differentiableOn.diffContOnCl_ball hg_sub
  have hg_sph : sphere (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    rw [mem_ball_iff_norm, hw]
    linarith
  have hg_cont : ContinuousOn (fun w => ‖g w‖) (sphere (0 : ℂ) ρ) :=
    continuous_norm.comp_continuousOn ((hg.continuousOn).mono hg_sph)
  obtain ⟨Bg, hBg⟩ := bddAbove_def.mp ((isCompact_sphere (0 : ℂ) ρ).bddAbove_image hg_cont)
  have hBg_pt : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hBg0 : 0 ≤ Bg :=
    (norm_nonneg (g (ρ : ℂ))).trans (hBg _ (mem_image_of_mem (fun w => ‖g w‖) hBg_pt))
  have hBg_le : ∀ w ∈ sphere (0 : ℂ) ρ, ‖g w‖ ≤ Bg :=
    fun w hw => hBg _ (mem_image_of_mem (fun w => ‖g w‖) hw)
  set Cg : ℝ := 2 * Bg / ρ ^ (k + 1)
  have hgRem : ∀ z : ℂ, ‖z‖ ≤ ρ / 2 → ‖g z - (c + T.eval z)‖ ≤ Cg * ‖z‖ ^ (k + 1) := by
    intro z hz
    have hdisk := diskTaylorRemainder hρ hg_dc hBg_le k hz
    rw [zero_add] at hdisk
    rw [← hpartial z] at hdisk
    exact hdisk
  let η : ℝ := min ρ (s / 8)
  have hη : 0 < η := lt_min hρ (by linarith)
  have hηρ : η ≤ ρ := min_le_left _ _
  have hηs : η ≤ s / 8 := min_le_right _ _
  obtain ⟨M, hM0, hLip⟩ := exists_state_lipschitz hρ hs hη hηρ hηs hc hF
  obtain ⟨Crem, hCrem0, hCrem⟩ := exists_uniform_slice_remainder hρ hs hF hc k
  have hslice_set : {w : ℂ | ((0 : ℂ), w) ∈ ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s} = ball c₀ s := by
    ext w
    rw [mem_setOf_eq, mem_prod]
    constructor
    · rintro ⟨-, hw⟩
      exact hw
    · intro hw
      exact ⟨mem_ball_self (by linarith), hw⟩
  have hslice_an (j : ℕ) : AnalyticOnNhd ℂ (fun v => iteratedDeriv j (fun P => F P v) 0)
      (ball c₀ s) := by
    have h := slice_iteratedDeriv_analytic (isOpen_ball.prod isOpen_ball) hJF j
    rw [hslice_set] at h
    exact h
  have hAj_on (j : ℕ) : AnalyticOnNhd ℂ (Aj j) (ball c₀ s) := by
    have hmul : Aj j = fun v => iteratedDeriv j (fun P => F P v) 0 * (j.factorial : ℂ)⁻¹ := by
      ext v
      simp [Aj, div_eq_mul_inv]
    rw [hmul]
    exact (hslice_an j).mul analyticOnNhd_const
  have hAj_eq (j : ℕ) : EqOn (Fj j) (Aj j) (ball c₀ s) := by
    intro v hv
    have hfan : AnalyticOnNhd ℂ (fun P => F P v) (ball (0 : ℂ) (2 * ρ)) := by
      have hcur := hF.curry_left (y := v)
      have hdom : {x | (x, v) ∈ ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s} = ball (0 : ℂ) (2 * ρ) := by
        ext x
        rw [mem_setOf_eq, mem_prod]
        constructor
        · rintro ⟨hx, -⟩
          exact hx
        · intro hx
          exact ⟨hx, hv⟩
      rw [hdom] at hcur
      exact hcur
    simpa [Fj, Aj] using cauchyTaylorCoeff_eq_iteratedDeriv hρ hfan j
  have hder_eq (j l : ℕ) : iteratedDeriv l (Fj j) c = iteratedDeriv l (Aj j) c :=
    (hAj_eq j).iteratedDeriv_of_isOpen isOpen_ball l hc_ball
  have hcomp_at : AnalyticAt ℂ (fun P => F P (g P)) 0 :=
    hcomp_on 0 (mem_ball_self (by linarith))
  have hpoly_an (p : ℂ[X]) : AnalyticAt ℂ (fun z => p.eval z) 0 := by
    have heval : (fun z : ℂ => p.eval z) =
        fun z => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
      ext z
      exact p.eval_eq_sum_range z
    rw [heval]
    have hAn := Finset.analyticAt_sum (Finset.range (p.natDegree + 1))
      (fun i (_ : i ∈ Finset.range (p.natDegree + 1)) =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => p.coeff i) 0).mul (analyticAt_id.pow i))
    have hEq : (fun z => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i) =
        ∑ i ∈ Finset.range (p.natDegree + 1), (fun _ : ℂ => p.coeff i) * (id : ℂ → ℂ) ^ i := by
      funext z
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hEq]
    exact hAn
  have hQat : AnalyticAt ℂ (fun z => Q.eval z) 0 := hpoly_an Q
  have hT_an : AnalyticAt ℂ (fun z => T.eval z) 0 := hpoly_an T
  have hdiff_an : AnalyticAt ℂ (fun z => F z (g z) - Q.eval z) 0 := hcomp_at.sub hQat
  have hφcont : ContinuousAt (fun z => c + T.eval z) 0 :=
    continuous_const.continuousAt.add hT_an.continuousAt
  have hgcont : ContinuousAt g 0 := (hg 0 (mem_ball_self (by linarith))).continuousAt
  obtain ⟨δg, hδg, hgδ⟩ := Metric.continuousAt_iff.mp hgcont η hη
  obtain ⟨δφ, hδφ, hφδ⟩ := Metric.continuousAt_iff.mp hφcont η hη
  set δ : ℝ := min (min δg δφ) (min η (ρ / 2))
  have hδ : 0 < δ := lt_min (lt_min hδg hδφ) (lt_min hη (by linarith))
  have hδg_le : δ ≤ δg := (min_le_left _ _).trans (min_le_left _ _)
  have hδφ_le : δ ≤ δφ := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hO1 : (fun z => F z (g z) - F z (c + T.eval z)) =O[nhds 0] fun z => z ^ (k + 1) := by
    refine IsBigO.of_bound (M * Cg) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
    have hzn : ‖z‖ < δ := by simpa [mem_ball_iff_norm, sub_zero] using hz
    have hgle : ‖g z - c‖ ≤ η := by
      have hdist : dist (g z) (g 0) < η := by
        apply hgδ
        simpa [dist_eq_norm, sub_zero] using hzn.trans_le hδg_le
      simpa [dist_eq_norm, c] using hdist.le
    have hφle : ‖(c + T.eval z) - c‖ ≤ η := by
      have hdist : dist (c + T.eval z) (c + T.eval 0) < η := by
        apply hφδ
        simpa [dist_eq_norm, sub_zero] using hzn.trans_le hδφ_le
      simpa [dist_eq_norm, hT0, sub_zero] using hdist.le
    have hzη : ‖z‖ ≤ η := hzn.le.trans hδη
    have hzρ : ‖z‖ ≤ ρ / 2 := hzn.le.trans hδρ
    calc ‖F z (g z) - F z (c + T.eval z)‖
        ≤ M * ‖g z - (c + T.eval z)‖ := hLip z (g z) (c + T.eval z) hzη hgle hφle
      _ ≤ M * (Cg * ‖z‖ ^ (k + 1)) := mul_le_mul_of_nonneg_left (hgRem z hzρ) hM0
      _ = (M * Cg) * ‖z ^ (k + 1)‖ := by simp [norm_pow, mul_assoc, mul_left_comm, mul_comm]
  have hO2 : (fun z => F z (c + T.eval z) -
      ∑ j ∈ Finset.range (k + 1), Aj j (c + T.eval z) * z ^ j) =O[nhds 0]
      fun z => z ^ (k + 1) := by
    refine IsBigO.of_bound Crem ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
    have hzn : ‖z‖ < δ := by simpa [mem_ball_iff_norm, sub_zero] using hz
    have hzρ : ‖z‖ ≤ ρ / 2 := hzn.le.trans hδρ
    have hφle : ‖T.eval z‖ ≤ s / 4 := by
      have hdist : dist (c + T.eval z) (c + T.eval 0) < η := by
        apply hφδ
        simpa [dist_eq_norm, sub_zero] using hzn.trans_le hδφ_le
      have hη4 : η ≤ s / 4 := hηs.trans (by linarith)
      have : ‖T.eval z‖ ≤ η := by simpa [dist_eq_norm, hT0, sub_zero] using hdist.le
      exact this.trans hη4
    have hv : c + T.eval z ∈ closedBall c (s / 4) := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact hφle
    have hrem := hCrem (c + T.eval z) hv z hzρ
    have hsum : ∑ i ∈ Finset.range (k + 1),
        iteratedDeriv i (fun P => F P (c + T.eval z)) 0 * z ^ i / (i.factorial : ℂ) =
        ∑ j ∈ Finset.range (k + 1), Aj j (c + T.eval z) * z ^ j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Aj]
      exact (div_mul_eq_mul_div _ _ _).symm
    simpa [hsum, norm_pow] using hrem
  have hO3 : (fun z => ∑ j ∈ Finset.range (k + 1), Aj j (c + T.eval z) * z ^ j - Q.eval z)
      =O[nhds 0] fun z => z ^ (k + 1) := by
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (fun z => Aj j (c + T.eval z) * z ^ j -
          ∑ l ∈ Finset.range (k - j + 1), cjl j l * (T.eval z) ^ l * z ^ j) =O[nhds 0]
          fun z => z ^ (k + 1) := by
      intro j hj
      have hjk : j ≤ k := by
        rw [Finset.mem_range] at hj
        omega
      set m : ℕ := k - j + 1
      have hm : m = k - j + 1 := rfl
      have hmj : m + j = k + 1 := by omega
      set rA : ℝ := s / 8
      have hrA : 0 < rA := by positivity
      have hshift_on : AnalyticOnNhd ℂ (fun w => Aj j (c + w)) (ball (0 : ℂ) (s / 4)) := by
        refine (hAj_on j).comp (analyticOnNhd_const.add analyticOnNhd_id) ?_
        intro w hw
        rw [mem_ball_iff_norm] at hw ⊢
        have hw' : ‖w‖ < s / 4 := by simpa [sub_zero] using hw
        have heq : c + w - c₀ = w + (c - c₀) := by ring
        rw [heq]
        calc ‖w + (c - c₀)‖
            ≤ ‖w‖ + ‖c - c₀‖ := norm_add_le _ _
          _ ≤ ‖w‖ + s / 2 := by linarith
          _ < s / 4 + s / 2 := by linarith [hw']
          _ < s := by linarith
      have hclA : closedBall (0 : ℂ) rA ⊆ ball (0 : ℂ) (s / 4) := by
        intro w hw
        rw [mem_closedBall_iff_norm] at hw
        rw [mem_ball_iff_norm]
        exact hw.trans_lt (by dsimp [rA]; linarith)
      have hdcA : DiffContOnCl ℂ (fun w => Aj j (c + w)) (ball (0 : ℂ) rA) :=
        hshift_on.differentiableOn.diffContOnCl_ball hclA
      have hsphA : sphere (0 : ℂ) rA ⊆ ball (0 : ℂ) (s / 4) := by
        intro w hw
        rw [mem_sphere_iff_norm] at hw
        rw [mem_ball_iff_norm, hw]
        dsimp [rA]
        linarith
      have hcontA : ContinuousOn (fun w => ‖Aj j (c + w)‖) (sphere (0 : ℂ) rA) :=
        continuous_norm.comp_continuousOn (hshift_on.continuousOn.mono hsphA)
      obtain ⟨Bj, hBj⟩ := bddAbove_def.mp ((isCompact_sphere (0 : ℂ) rA).bddAbove_image hcontA)
      have hptA : (rA : ℂ) ∈ sphere (0 : ℂ) rA := by
        rw [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_of_nonneg hrA.le]
      have hboundA : ∀ w ∈ sphere (0 : ℂ) rA, ‖Aj j (c + w)‖ ≤ Bj :=
        fun w hw => hBj _ (mem_image_of_mem (fun w => ‖Aj j (c + w)‖) hw)
      set Cj : ℝ := 2 * Bj / rA ^ m
      have hshift_deriv (l : ℕ) :
          iteratedDeriv l (fun w => Aj j (c + w)) 0 = iteratedDeriv l (Aj j) c := by
        simpa using congr_fun (iteratedDeriv_comp_const_add l (Aj j) c) 0
      have hnear : ∀ᶠ z in nhds (0 : ℂ), ‖T.eval z‖ ≤ rA / 2 := by
        obtain ⟨δT, hδT, hTδ⟩ :=
          Metric.continuousAt_iff.mp hT_an.continuousAt (rA / 2) (by positivity)
        filter_upwards [ball_mem_nhds (0 : ℂ) hδT] with z hz
        have hzdist : dist z 0 < δT := by
          simpa [mem_ball_iff_norm, dist_eq_norm, sub_zero] using hz
        have hdist := hTδ hzdist
        rw [hT0, dist_eq_norm, sub_zero] at hdist
        exact hdist.le
      have herr : (fun z => Aj j (c + T.eval z) -
          ∑ l ∈ Finset.range m, cjl j l * (T.eval z) ^ l) =O[nhds 0]
          fun z => (T.eval z) ^ m := by
        refine IsBigO.of_bound Cj ?_
        filter_upwards [hnear] with z hz
        have hdisk := diskTaylorRemainder hrA hdcA hboundA (m - 1) hz
        have hmK : m - 1 + 1 = m := by omega
        simp only [hmK, zero_add] at hdisk
        have hsum : ∑ i ∈ Finset.range m,
            iteratedDeriv i (fun w => Aj j (c + w)) 0 * (T.eval z) ^ i / (i.factorial : ℂ) =
            ∑ l ∈ Finset.range m, cjl j l * (T.eval z) ^ l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hshift_deriv l]
          dsimp only [cjl]
          rw [hder_eq j l]
          exact (div_mul_eq_mul_div _ _ _).symm
        rw [hsum] at hdisk
        simpa [Cj, norm_pow] using hdisk
      have hleft := herr.mul (isBigO_refl (fun z : ℂ => z ^ j) (nhds (0 : ℂ)))
      have hright : (fun z => (T.eval z) ^ m * z ^ j) =O[nhds 0] fun z => z ^ (k + 1) := by
        refine ((hTO.pow m).mul (isBigO_refl (fun z : ℂ => z ^ j) (nhds (0 : ℂ)))).trans ?_
        refine IsBigO.of_bound 1 ?_
        filter_upwards with z
        simp only [norm_mul, norm_pow, one_mul]
        rw [← pow_add, hmj]
      refine (hleft.trans hright).congr_left fun z => ?_
      rw [sub_mul, Finset.sum_mul]
    have hsumO := IsBigO.sum hterm
    refine hsumO.congr_left fun z => ?_
    rw [Finset.sum_apply, Finset.sum_sub_distrib, eval_double_sum]
  have hO : (fun z => F z (g z) - Q.eval z) =O[nhds 0] fun z => z ^ (k + 1) := by
    have hsum := (hO1.add hO2).add hO3
    apply hsum.congr_left
    intro z
    ring
  have hzero := iteratedDeriv_eq_zero_of_isBigO_pow hdiff_an (Nat.lt_succ_self k) hO
  rw [iteratedDeriv_fun_sub hcomp_at.contDiffAt hQat.contDiffAt] at hzero
  have hpoly : iteratedDeriv k (fun z => Q.eval z) 0 = (k.factorial : ℂ) * Q.coeff k :=
    iteratedDeriv_eval_factorial Q k
  have hcauchy : cauchyTaylorCoeff ρ (fun P => F P (g P)) k =
      iteratedDeriv k (fun P => F P (g P)) 0 / (k.factorial : ℂ) :=
    cauchyTaylorCoeff_eq_iteratedDeriv hρ hcomp_on k
  have hderiv_eq : iteratedDeriv k (fun P => F P (g P)) 0 =
      iteratedDeriv k (fun z => Q.eval z) 0 :=
    sub_eq_zero.mp hzero
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [hcauchy, hderiv_eq, hpoly, hcoeff]
  rw [mul_div_cancel_left₀ _ hfac]

/-- The Taylor coefficient of order `k` of `P ↦ F (P, g P)`: expand `F` in `P` (coefficients `F_j (v)`), each `F_j` in the state at
`g 0`, and substitute `g - g 0 = ∑_{i ≥ 1} g_i P^i`; only the orders `i ≤ k` of `g` enter.
Proof sketch (generic). Write `F_j v := cauchyTaylorCoeff ρ (fun P => F P v) j`, `c := g 0`, `g_i := cauchyTaylorCoeff ρ g i`.
All Cauchy coefficients at radius `ρ` are Taylor coefficients at `0` (analyticity on `ball 0 (2ρ)`, Cauchy's integral formula,
`hasSum_taylorSeries_on_ball`-type). Step 1: replace `g` by its Taylor polynomial `g^{≤k}`: `F (P, g P) - F (P, g^{≤k} P) = O (P^{k+1})` (mean
value in the state on the segment, which stays in `ball c₀ s` for small `P` because `‖g P - c₀‖ ≤ s/2`), so the coefficients of order `k`
agree (a function analytic near `0` with `‖h P‖ ≤ C ‖P‖^{k+1}` has vanishing coefficients up to `k`, Cauchy estimates on small circles).
Step 2: for small `P` the double series `∑_j ∑_l F_j^{(l)} (c)/l! (g^{≤k} P - c)^l P^j` converges absolutely to `F (P, g^{≤k} P)` (Cauchy
estimates for the analytic `F` on a product of discs around `(0, c)` of radii `ρ` and `s/4`), and its coefficient of `P^k` is the right
side: `(g^{≤k} - c)^l` has order `≥ l`, so `l ≤ k - j`. -/
theorem cauchyTaylorCoeff_comp {ρ s : ℝ} (hρ : 0 < ρ) {c₀ : ℂ} {F : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => F Pv.1 Pv.2) (Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Metric.ball c₀ s))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (2 * ρ)))
    (hgc : ∀ P ∈ Metric.ball (0 : ℂ) (2 * ρ), ‖g P - c₀‖ ≤ s / 2) (k : ℕ) :
    cauchyTaylorCoeff ρ (fun P => F P (g P)) k =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        iteratedDeriv l (fun v => cauchyTaylorCoeff ρ (fun P => F P v) j) (g 0) / (l.factorial : ℂ) *
          ((∑ i ∈ Finset.Icc 1 k, Polynomial.monomial i (cauchyTaylorCoeff ρ g i)) ^ l).coeff (k - j) := by
  by_cases hs : 0 < s
  · exact cauchyTaylorCoeff_comp_of_pos hρ hs hF hg hgc k
  · have hsle : s ≤ 0 := le_of_not_gt hs
    by_cases hneg : s < 0
    · exfalso
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ) := mem_ball_self (by linarith)
      have hle : ‖g 0 - c₀‖ ≤ s / 2 := hgc 0 h0
      linarith [norm_nonneg (g 0 - c₀), hle, hneg]
    · have hs0 : s = 0 := le_antisymm hsle (le_of_not_gt hneg)
      have hconst : ∀ P ∈ Metric.ball (0 : ℂ) (2 * ρ), g P = c₀ := by
        intro P hP
        have hle : ‖g P - c₀‖ ≤ 0 := by simpa [hs0] using hgc P hP
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
      have hg0 : g 0 = c₀ := hconst 0 (mem_ball_self (by linarith))
      have hsphere_sub : sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (2 * ρ) := by
        intro z hz
        rw [mem_sphere_iff_norm] at hz
        rw [mem_ball_iff_norm, hz]
        linarith
      have hgi : ∀ i : ℕ, 1 ≤ i → cauchyTaylorCoeff ρ g i = 0 := by
        intro i hi
        have hEq : EqOn g (fun _ : ℂ => c₀) (Metric.ball (0 : ℂ) (2 * ρ)) := hconst
        have hder : iteratedDeriv i g 0 = iteratedDeriv i (fun _ : ℂ => c₀) 0 :=
          hEq.iteratedDeriv_of_isOpen isOpen_ball i (mem_ball_self (by linarith))
        have hi0 : i ≠ 0 := by omega
        rw [cauchyTaylorCoeff_eq_iteratedDeriv hρ hg i, hder, iteratedDeriv_const]
        simp [hi0]
      have hT : (∑ i ∈ Finset.Icc 1 k,
          Polynomial.monomial i (cauchyTaylorCoeff ρ g i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hgi i (Finset.mem_Icc.mp hi).1]
        exact monomial_zero_right i
      have hRHS :
          (∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
            iteratedDeriv l (fun v => cauchyTaylorCoeff ρ (fun P => F P v) j) (g 0) /
              (l.factorial : ℂ) *
              ((∑ i ∈ Finset.Icc 1 k, Polynomial.monomial i (cauchyTaylorCoeff ρ g i)) ^ l).coeff
                (k - j)) =
            cauchyTaylorCoeff ρ (fun P => F P c₀) k := by
        rw [hT]
        refine (Finset.sum_eq_single k (fun j hj hjne => ?_) (fun hk => ?_)).trans ?_
        · refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl0 : l = 0
          · have hkj : k - j ≠ 0 := by
              have hjlt : j < k + 1 := Finset.mem_range.mp hj
              omega
            rw [hl0, pow_zero, coeff_one, if_neg hkj, mul_zero]
          · rw [zero_pow hl0, coeff_zero, mul_zero]
        · exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
        · refine (Finset.sum_eq_single 0 (fun l _ hl0 => ?_) (fun h0 => ?_)).trans ?_
          · rw [zero_pow hl0, coeff_zero, mul_zero]
          · exact (h0 (Finset.mem_range.mpr (by simp : 0 < k - k + 1))).elim
          · rw [pow_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, coeff_one,
              if_pos (Nat.sub_self k), mul_one, hg0]
      rw [hRHS]
      unfold cauchyTaylorCoeff
      congr 1
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      change z⁻¹ ^ (k + 1) * F z (g z) = z⁻¹ ^ (k + 1) * F z c₀
      rw [hconst z (hsphere_sub hz)]

end Hilbert16.AdditiveB
