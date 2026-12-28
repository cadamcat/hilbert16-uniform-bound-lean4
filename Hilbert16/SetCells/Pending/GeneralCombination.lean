import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
/-!
# Combinations with unit multipliers are general of bounded order
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set
open Filter
open scoped Topology BigOperators

private theorem deriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • y)) :
    deriv (fun (s : ℝ) ↦ f (x + s • y)) t = fderiv ℝ f (x + t • y) y := by
  have hg : Differentiable ℝ (fun (s : ℝ) ↦ (x + s • y)) := by fun_prop
  convert fderiv_comp_deriv t hf hg.differentiableAt
  · simp
  · simpa using (deriv_smul_const (x := t) differentiableAt_id y).symm

private noncomputable def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x y

private lemma dirDeriv_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dirDeriv y f) x := by
  have h1 : AnalyticAt ℝ (fderiv ℝ f) x := AnalyticAt.fderiv hf
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  exact (L.analyticAt (fderiv ℝ f x)).comp h1

private lemma dirDeriv_iterate_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hf : AnalyticOnNhd ℝ f U)
    (y : E) (k : ℕ) :
    AnalyticOnNhd ℝ ((dirDeriv y)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact dirDeriv_analytic (ih x hx)

private lemma iteratedDeriv_shift (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun (s : ℝ) => f (t + s)) 0 = iteratedDeriv k f t := by
  have h := congr_fun (iteratedDeriv_comp_const_add k f t) 0
  simpa only [add_zero] using h

private lemma iteratedDeriv_at_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) (y : E) (k : ℕ) :
    ∀ w ∈ U, iteratedDeriv k (fun (s : ℝ) => f (w + s • y)) 0 = ((dirDeriv y)^[k] f) w := by
  induction k with
  | zero =>
    intro w _
    simp only [iteratedDeriv_zero, zero_smul, add_zero, Function.iterate_zero, id_eq]
  | succ k ih =>
    intro w hw
    have hline_cont : Continuous (fun (t : ℝ) => w + t • y) := by fun_prop
    have hpre : (fun (t : ℝ) => w + t • y) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
      apply hline_cont.continuousAt.preimage_mem_nhds
      have h0 : w + (0 : ℝ) • y = w := by simp
      rw [h0]
      exact hU.mem_nhds hw
    have heq : (fun (t : ℝ) => iteratedDeriv k (fun (s : ℝ) => f (w + s • y)) t) =ᶠ[𝓝 (0 : ℝ)]
        fun (t : ℝ) => ((dirDeriv y)^[k] f) (w + t • y) := by
      filter_upwards [hpre] with t ht
      have hwt : w + t • y ∈ U := ht
      have h1 := ih (w + t • y) hwt
      have h2 : (fun (s : ℝ) => f (w + t • y + s • y)) = fun (s : ℝ) => (fun (u : ℝ) => f (w + u • y)) (t + s) := by
        ext s
        simp only [add_smul, add_assoc]
      rw [h2, iteratedDeriv_shift (fun (u : ℝ) => f (w + u • y)) k t] at h1
      exact h1
    rw [iteratedDeriv_succ]
    have hderiv_eq : deriv (iteratedDeriv k (fun (s : ℝ) => f (w + s • y))) 0 =
        deriv (fun (t : ℝ) => ((dirDeriv y)^[k] f) (w + t • y)) 0 :=
      EventuallyEq.deriv_eq heq
    rw [hderiv_eq]
    have hdiff : DifferentiableAt ℝ ((dirDeriv y)^[k] f) (w + (0 : ℝ) • y) := by
      simp only [zero_smul, add_zero]
      exact (dirDeriv_iterate_analyticOnNhd hf y k w hw).differentiableAt
    have hstep := deriv_comp_add_smul (t := 0) hdiff
    simp only [zero_smul, add_zero] at hstep
    rw [Function.iterate_succ_apply', dirDeriv]
    exact hstep

private def eN {N : ℕ} : Space (N + 1) := Pi.single (Fin.last N) 1

private lemma snoc_init_add_eq {N : ℕ} (w : Space (N + 1)) (t : ℝ) :
    Fin.snoc (Fin.init w) (w (Fin.last N) + t) = w + t • eN := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [eN]
  · simp [eN]; rfl

private lemma analyticAt_slice {N : ℕ} {F : Space (N + 1) → ℝ} {w : Space (N + 1)}
    (hF : AnalyticAt ℝ F w) :
    AnalyticAt ℝ (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N) + t))) 0 := by
  have hline : AnalyticAt ℝ (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N) + t)) 0 := by
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact analyticAt_const.add analyticAt_id
    · simp only [Fin.snoc_castSucc]
      exact analyticAt_const
  have h0eq : (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N) + t)) 0 = w := by
    show Fin.snoc (Fin.init w) (w (Fin.last N) + 0) = w
    rw [add_zero, Fin.snoc_init_self]
  have hFw : AnalyticAt ℝ F ((fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N) + t)) 0) := by
    rw [h0eq]
    exact hF
  exact AnalyticAt.comp hFw hline

private lemma continuous_snocBox {N : ℕ} : Continuous (@snocBox N) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [snocBox, Fin.snoc_last]; fun_prop
  · simp only [snocBox, Fin.snoc_castSucc]; fun_prop

private lemma exists_prod_box_of_mem_nhds {N : ℕ} (w₀ : Space (N + 1)) {W : Set (Space (N + 1))}
    (hW : W ∈ 𝓝 w₀) :
    ∃ (B' : Set (Space N)) (J : Set ℝ),
      Fin.init w₀ ∈ B' ∧ w₀ (Fin.last N) ∈ J ∧ IsOpen B' ∧ IsOpen J ∧
      ∀ x ∈ B', ∀ t ∈ J, Fin.snoc x t ∈ W := by
  have hcont := continuous_snocBox (N := N)
  have h0 : snocBox (Fin.init w₀, w₀ (Fin.last N)) = w₀ := by
    simp [snocBox, Fin.snoc_init_self]
  have hpre : snocBox ⁻¹' W ∈ 𝓝 (Fin.init w₀, w₀ (Fin.last N)) := by
    apply hcont.continuousAt.preimage_mem_nhds
    rw [h0]
    exact hW
  obtain ⟨B', hB', J, hJ, hsub⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨B_open, hB_sub, hB_open, hmB⟩ := mem_nhds_iff.mp hB'
  obtain ⟨J_open, hJ_sub, hJ_open, hmJ⟩ := mem_nhds_iff.mp hJ
  refine ⟨B_open, J_open, hmB, hmJ, hB_open, hJ_open, fun x hx t ht => ?_⟩
  have : (x, t) ∈ snocBox ⁻¹' W := by
    apply hsub
    exact ⟨hB_sub hx, hJ_sub ht⟩
  exact this

private lemma iteratedDeriv_pow_mul_zero_of_lt (V : ℝ → ℝ) (hV : AnalyticAt ℝ V 0)
    {m n : ℕ} (hnm : n < m) :
    iteratedDeriv n (fun s : ℝ => s ^ m * V s) 0 = 0 := by
  have han : AnalyticAt ℝ (fun s : ℝ => s ^ m * V s) 0 := (analyticAt_id.pow m).mul hV
  have hle : (m : ℕ∞) ≤ analyticOrderAt (fun s : ℝ => s ^ m * V s) 0 := by
    rw [natCast_le_analyticOrderAt han]
    refine ⟨V, hV, ?_⟩
    filter_upwards with s
    simp only [sub_zero, smul_eq_mul]
  have hiff := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hle
  exact hiff n hnm

private lemma iteratedDeriv_pow_mul_ne_zero_of_eq (V : ℝ → ℝ) (hV : AnalyticAt ℝ V 0)
    (hV0 : V 0 ≠ 0) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => s ^ m * V s) 0 ≠ 0 := by
  have han : AnalyticAt ℝ (fun s : ℝ => s ^ m * V s) 0 := (analyticAt_id.pow m).mul hV
  have heq : analyticOrderAt (fun s : ℝ => s ^ m * V s) 0 = (m : ℕ∞) := by
    rw [han.analyticOrderAt_eq_natCast]
    refine ⟨V, hV, hV0, ?_⟩
    filter_upwards with s
    simp only [sub_zero, smul_eq_mul]
  have hiff := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp heq
  exact hiff.2

private lemma lower_triangular_bound : ∀ (d : ℕ) (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (_h_tri : ∀ i j : Fin (d + 1), i < j → A i j = 0)
    (_h_diag : ∀ i : Fin (d + 1), A i i ≠ 0),
    ∃ K > 0, ∀ c : Fin (d + 1) → ℝ, (∑ i, |c i|) ≤ K * (∑ j, |∑ m, A j m * c m|) := by
  intro d
  induction d with
  | zero =>
    intro A _ h_diag
    let K := (|A 0 0|)⁻¹
    have hK : 0 < K := inv_pos.mpr (abs_pos.mpr (h_diag 0))
    refine ⟨K, hK, fun c => ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, abs_mul]
    have : K * (|A 0 0| * |c 0|) = |c 0| := by
      dsimp [K]
      rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (h_diag 0)), one_mul]
    rw [this]
  | succ d ih =>
    intro A h_tri h_diag
    let A_sub : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j => A i.castSucc j.castSucc
    have h_tri_sub : ∀ i j : Fin (d + 1), i < j → A_sub i j = 0 := by
      intro i j hij
      exact h_tri i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have h_diag_sub : ∀ i : Fin (d + 1), A_sub i i ≠ 0 := by
      intro i
      exact h_diag i.castSucc
    obtain ⟨K_sub, hK_sub, h_bound_sub⟩ := ih A_sub h_tri_sub h_diag_sub
    let last := Fin.last (d + 1)
    let inv_diag := (|A last last|)⁻¹
    have h_inv_diag : 0 < inv_diag := inv_pos.mpr (abs_pos.mpr (h_diag last))
    let M_row := ∑ m : Fin (d + 1), |A last m.castSucc|
    let K_last := inv_diag * (1 + M_row * K_sub)
    have hK_last : 0 < K_last := by
      refine mul_pos h_inv_diag ?_
      refine add_pos_of_pos_of_nonneg zero_lt_one ?_
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_of_lt hK_sub)
    let K := K_sub + K_last
    have hK : 0 < K := add_pos hK_sub hK_last
    refine ⟨K, hK, fun c => ?_⟩
    let c_sub : Fin (d + 1) → ℝ := fun i => c i.castSucc
    let S_all := ∑ j : Fin (d + 2), |∑ m : Fin (d + 2), A j m * c m|
    have h_row_eq (j : Fin (d + 1)) :
        (∑ m : Fin (d + 2), A j.castSucc m * c m) = ∑ m : Fin (d + 1), A_sub j m * c_sub m := by
      rw [Fin.sum_univ_castSucc]
      have : A j.castSucc last = 0 := h_tri j.castSucc last (Fin.castSucc_lt_last j)
      rw [this, zero_mul, add_zero]
    have hS_split : S_all =
        (∑ j : Fin (d + 1), |∑ m : Fin (d + 1), A_sub j m * c_sub m|) +
        |∑ m : Fin (d + 2), A last m * c m| := by
      dsimp [S_all]
      rw [Fin.sum_univ_castSucc]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [h_row_eq j]
    have h_sub_le_all : (∑ j : Fin (d + 1), |∑ m : Fin (d + 1), A_sub j m * c_sub m|) ≤ S_all := by
      rw [hS_split]
      exact le_add_of_nonneg_right (abs_nonneg _)
    have h_bound_c_sub : (∑ i : Fin (d + 1), |c_sub i|) ≤ K_sub * S_all := by
      exact (h_bound_sub c_sub).trans (mul_le_mul_of_nonneg_left h_sub_le_all (le_of_lt hK_sub))
    have h_last_row : (∑ m : Fin (d + 2), A last m * c m) =
        (∑ m : Fin (d + 1), A last m.castSucc * c_sub m) + A last last * c last := by
      rw [Fin.sum_univ_castSucc]
    have h_last_split : A last last * c last =
        (∑ m : Fin (d + 2), A last m * c m) - (∑ m : Fin (d + 1), A last m.castSucc * c_sub m) := by
      linarith [h_last_row]
    have h_last_abs : |A last last| * |c last| ≤
        |∑ m : Fin (d + 2), A last m * c m| + ∑ m : Fin (d + 1), |A last m.castSucc| * |c_sub m| := by
      rw [← abs_mul, h_last_split]
      have h_triang := abs_sub (∑ m : Fin (d + 2), A last m * c m) (∑ m : Fin (d + 1), A last m.castSucc * c_sub m)
      have h_sum_abs := Finset.abs_sum_le_sum_abs (fun m : Fin (d + 1) => A last m.castSucc * c_sub m) Finset.univ
      simp_rw [abs_mul] at h_sum_abs
      exact h_triang.trans (add_le_add_right h_sum_abs _)
    have h_inner_le : (∑ m : Fin (d + 1), |A last m.castSucc| * |c_sub m|) ≤
        M_row * ∑ m : Fin (d + 1), |c_sub m| := by
      have : ∀ m : Fin (d + 1), |A last m.castSucc| ≤ M_row := fun m =>
        Finset.single_le_sum (fun (x : Fin (d + 1)) _ => abs_nonneg (A last x.castSucc)) (Finset.mem_univ m)
      have h_term : ∀ m : Fin (d + 1), |A last m.castSucc| * |c_sub m| ≤ M_row * |c_sub m| := fun m =>
        mul_le_mul_of_nonneg_right (this m) (abs_nonneg _)
      exact (Finset.sum_le_sum fun m _ => h_term m).trans (by rw [← Finset.mul_sum])
    have h_last_term_le : |∑ m : Fin (d + 2), A last m * c m| ≤ S_all := by
      rw [hS_split]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h_diag_c_last : |A last last| * |c last| ≤ (1 + M_row * K_sub) * S_all := by
      refine h_last_abs.trans ?_
      have h2 : |∑ m, A last m * c m| + ∑ m, |A last m.castSucc| * |c_sub m| ≤
          S_all + M_row * (K_sub * S_all) := by
        refine add_le_add h_last_term_le ?_
        exact h_inner_le.trans (mul_le_mul_of_nonneg_left h_bound_c_sub
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      refine h2.trans ?_
      rw [add_mul, one_mul, mul_assoc]
    have h_c_last : |c last| ≤ K_last * S_all := by
      have h_div := mul_le_mul_of_nonneg_left h_diag_c_last (le_of_lt h_inv_diag)
      dsimp [inv_diag, K_last] at h_div ⊢
      rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (h_diag last)), one_mul] at h_div
      rw [← mul_assoc] at h_div
      exact h_div
    rw [Fin.sum_univ_castSucc]
    have h_total : (∑ i : Fin (d + 1), |c i.castSucc|) + |c last| ≤ K_sub * S_all + K_last * S_all :=
      add_le_add h_bound_c_sub h_c_last
    refine h_total.trans ?_
    rw [← add_mul]

private lemma matrix_perturbation_nonzero {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (h_tri : ∀ i j : Fin (d + 1), i < j → A i j = 0)
    (h_diag : ∀ i : Fin (d + 1), A i i ≠ 0) :
    ∃ δ > 0, ∀ (M : Fin (d + 1) → Fin (d + 1) → ℝ),
      (∀ j m, |M j m - A j m| < δ) →
      ∀ c : Fin (d + 1) → ℝ, c ≠ 0 → ∃ j, ∑ m, M j m * c m ≠ 0 := by
  obtain ⟨K, hK_pos, hK_bound⟩ := lower_triangular_bound d A h_tri h_diag
  let d_pos : ℝ := (d + 1 : ℕ)
  have hd_pos : 0 < d_pos := Nat.cast_pos.mpr (Nat.succ_pos d)
  let denom := 2 * K * d_pos
  have hdenom : 0 < denom := mul_pos (mul_pos (by linarith) hK_pos) hd_pos
  let δ := denom⁻¹
  have hδ : 0 < δ := inv_pos.mpr hdenom
  refine ⟨δ, hδ, fun M hM c hc => ?_⟩
  by_contra! h_all_zero
  have h_diff_bound (j : Fin (d + 1)) :
      |∑ m, A j m * c m| ≤ δ * ∑ m, |c m| := by
    have h1 : (∑ m, A j m * c m) = - ∑ m, (M j m - A j m) * c m := by
      have hzero := h_all_zero j
      calc (∑ m, A j m * c m) = (∑ m, A j m * c m) - (∑ m, M j m * c m) := by rw [hzero, sub_zero]
      _ = ∑ m, (A j m * c m - M j m * c m) := by rw [← Finset.sum_sub_distrib]
      _ = - ∑ m, (M j m - A j m) * c m := by
        rw [← Finset.sum_neg_distrib]
        congr 1; ext m; ring
    rw [h1, abs_neg]
    have h2 := Finset.abs_sum_le_sum_abs (fun m => (M j m - A j m) * c m) Finset.univ
    simp_rw [abs_mul] at h2
    refine h2.trans ?_
    have h3 : (∑ m : Fin (d + 1), |M j m - A j m| * |c m|) ≤ ∑ m : Fin (d + 1), δ * |c m| := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact mul_le_mul_of_nonneg_right (le_of_lt (hM j m)) (abs_nonneg _)
    rw [← Finset.mul_sum] at h3
    exact h3
  have h_sum_all : (∑ j : Fin (d + 1), |∑ m, A j m * c m|) ≤ d_pos * (δ * ∑ m, |c m|) := by
    have h_sum_le : (∑ j : Fin (d + 1), |∑ m, A j m * c m|) ≤ ∑ j : Fin (d + 1), δ * ∑ m, |c m| :=
      Finset.sum_le_sum (fun j _ => h_diff_bound j)
    refine h_sum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [d_pos]
    exact le_rfl
  have h_c_bound := hK_bound c
  have h_contra : (∑ i, |c i|) ≤ (1 / 2) * ∑ i, |c i| := by
    have h_step : K * (∑ j, |∑ m, A j m * c m|) ≤ K * (d_pos * (δ * ∑ m, |c m|)) :=
      mul_le_mul_of_nonneg_left h_sum_all (le_of_lt hK_pos)
    have h_calc : K * (d_pos * (δ * ∑ m, |c m|)) = (1 / 2) * ∑ m, |c m| := by
      dsimp [δ, denom]
      have : K * (d_pos * ((2 * K * d_pos)⁻¹ * ∑ m, |c m|)) =
          (K * d_pos * (2 * (K * d_pos))⁻¹) * ∑ m, |c m| := by ring
      rw [this]
      have hKd : K * d_pos ≠ 0 := mul_ne_zero (ne_of_gt hK_pos) (ne_of_gt hd_pos)
      have h_half : K * d_pos * (2 * (K * d_pos))⁻¹ = (1 : ℝ) / 2 := by
        have h_inv : (2 * (K * d_pos))⁻¹ = 2⁻¹ * (K * d_pos)⁻¹ := mul_inv (a := 2) (b := K * d_pos)
        rw [h_inv, mul_comm (2⁻¹ : ℝ), ← mul_assoc, mul_inv_cancel₀ hKd, one_mul]
        norm_num
      rw [h_half]
    rw [h_calc] at h_step
    exact h_c_bound.trans h_step
  have hc_pos : 0 < ∑ i, |c i| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    have hpos : 0 < |c i| := abs_pos.mpr hi
    have hle : |c i| ≤ ∑ m : Fin (d + 1), |c m| :=
      Finset.single_le_sum (fun (m : Fin (d + 1)) _ => abs_nonneg (c m)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hpos hle
  linarith

/-- Near `w₀`, every nonzero combination `∑ cᵢ (t − t₀)^i Uᵢ` of nonvanishing
analytic multipliers is general in the last variable of order at most `d`.
Source: refs/lion-rolin-1997-aif-1583.txt:590–596 and 636–648 (les fonctions `H_k`
sont `y`-générales d'ordre au plus `d`).

Sketch. Let `M i j (x, t)` be the `j`-th derivative in the last variable of
`s ↦ (s − t₀)^i Uᵢ(x, s)` at `s = t`, for `i j ≤ d`. At `w₀` the matrix is
triangular (`M i j = 0` for `j < i`) with diagonal `i! Uᵢ(w₀) ≠ 0`, hence
invertible; its entries are continuous near `w₀` (analytic functions are
smooth), so the determinant stays nonzero on a product box. For `c ≠ 0` the
vector `∑ᵢ cᵢ M i j` is then nonzero, so some derivative of order `j ≤ d` of
the combination on the vertical line is nonzero at `t`, and the analytic order
there is at most `j`. -/
theorem combo_general {N d : ℕ} {UU : Fin (d + 1) → Space (N + 1) → ℝ} {w₀ : Space (N + 1)}
    (hUU : ∀ i, AnalyticAt ℝ (UU i) w₀) (hne : ∀ i, UU i w₀ ≠ 0) :
    ∃ (B' : Set (Space N)) (J : Set ℝ), Fin.init w₀ ∈ B' ∧ w₀ (Fin.last N) ∈ J ∧
      IsOpen B' ∧ IsOpen J ∧ ∀ x ∈ B', ∀ t ∈ J, ∀ c : Fin (d + 1) → ℝ, c ≠ 0 →
        yGeneralLE (fun v => ∑ i, c i * (v (Fin.last N) - w₀ (Fin.last N)) ^ (i : ℕ) * UU i v)
          (Fin.snoc x t) d := by
  let φ : Fin (d + 1) → Space (N + 1) → ℝ := fun m v =>
    (v (Fin.last N) - w₀ (Fin.last N)) ^ (m : ℕ) * UU m v
  have hφ_an (m : Fin (d + 1)) : AnalyticAt ℝ (φ m) w₀ := by
    have hcoord : AnalyticAt ℝ (fun v : Space (N + 1) => v (Fin.last N)) w₀ :=
      (ContinuousLinearMap.proj (Fin.last N) : Space (N + 1) →L[ℝ] ℝ).analyticAt w₀
    have hsub : AnalyticAt ℝ (fun v : Space (N + 1) => v (Fin.last N) - w₀ (Fin.last N)) w₀ :=
      hcoord.sub analyticAt_const
    exact (hsub.pow (m : ℕ)).mul (hUU m)
  choose! U_m hUm_nhds hφ_on using fun m => (hφ_an m).exists_mem_nhds_analyticOnNhd
  obtain ⟨U, hU_sub, hU_open, hmU⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr hUm_nhds)
  have hφ_on_U (m : Fin (d + 1)) : AnalyticOnNhd ℝ (φ m) U := fun w hw =>
    hφ_on m w (Set.mem_iInter.mp (hU_sub hw) m)
  let M (j m : Fin (d + 1)) : Space (N + 1) → ℝ := (dirDeriv eN)^[j.1] (φ m)
  have hM_on (j m : Fin (d + 1)) : AnalyticOnNhd ℝ (M j m) U :=
    dirDeriv_iterate_analyticOnNhd (hφ_on_U m) eN j.1
  have hM_cont (j m : Fin (d + 1)) : ContinuousAt (M j m) w₀ := (hM_on j m w₀ hmU).continuousAt
  let A (j m : Fin (d + 1)) : ℝ := M j m w₀
  have hA_iter (j m : Fin (d + 1)) :
      A j m = iteratedDeriv j.1 (fun (s : ℝ) => φ m (w₀ + s • eN)) 0 :=
    (iteratedDeriv_at_zero_eq hU_open (hφ_on_U m) eN j.1 w₀ hmU).symm
  have h_slice_eq (m : Fin (d + 1)) (s : ℝ) :
      φ m (w₀ + s • eN) = s ^ (m : ℕ) * UU m (Fin.snoc (Fin.init w₀) (w₀ (Fin.last N) + s)) := by
    have h_pt : (w₀ + s • eN : Space (N + 1)) = Fin.snoc (Fin.init w₀) (w₀ (Fin.last N) + s) :=
      (snoc_init_add_eq w₀ s).symm
    have heN : eN (Fin.last N) = (1 : ℝ) := by simp [eN]
    dsimp [φ]
    rw [heN, mul_one, add_sub_cancel_left, h_pt]
  have hA_eq (j m : Fin (d + 1)) :
      A j m = iteratedDeriv j.1 (fun (s : ℝ) => s ^ (m : ℕ) * UU m (Fin.snoc (Fin.init w₀) (w₀ (Fin.last N) + s))) 0 := by
    rw [hA_iter]
    congr 1; funext s; rw [h_slice_eq]
  let V (m : Fin (d + 1)) (s : ℝ) := UU m (Fin.snoc (Fin.init w₀) (w₀ (Fin.last N) + s))
  have hV_an (m : Fin (d + 1)) : AnalyticAt ℝ (V m) 0 := analyticAt_slice (hUU m)
  have hV_ne (m : Fin (d + 1)) : V m 0 ≠ 0 := by
    dsimp [V]
    rw [add_zero, Fin.snoc_init_self]
    exact hne m
  have h_tri (j m : Fin (d + 1)) (hjm : j < m) : A j m = 0 := by
    rw [hA_eq j m]
    exact iteratedDeriv_pow_mul_zero_of_lt (V m) (hV_an m) hjm
  have h_diag (m : Fin (d + 1)) : A m m ≠ 0 := by
    rw [hA_eq m m]
    exact iteratedDeriv_pow_mul_ne_zero_of_eq (V m) (hV_an m) (hV_ne m) m.1
  obtain ⟨δ, hδ_pos, h_pert⟩ := matrix_perturbation_nonzero A h_tri h_diag
  have hM_ball (j m : Fin (d + 1)) : { w | |M j m w - A j m| < δ } ∈ 𝓝 w₀ := by
    have hball : Metric.ball (A j m) δ ∈ 𝓝 (A j m) := Metric.ball_mem_nhds (A j m) hδ_pos
    exact (hM_cont j m).preimage_mem_nhds hball
  have hW_ball_nhds : (⋂ (j : Fin (d + 1)) (m : Fin (d + 1)), { w | |M j m w - A j m| < δ }) ∈ 𝓝 w₀ := by
    rw [Filter.iInter_mem]
    intro j
    rw [Filter.iInter_mem]
    intro m
    exact hM_ball j m
  let W := U ∩ (⋂ (j : Fin (d + 1)) (m : Fin (d + 1)), { w | |M j m w - A j m| < δ })
  have hW_nhds : W ∈ 𝓝 w₀ := Filter.inter_mem (hU_open.mem_nhds hmU) hW_ball_nhds
  obtain ⟨B', J, hmB', hmJ, hB'_open, hJ_open, h_box⟩ := exists_prod_box_of_mem_nhds w₀ hW_nhds
  refine ⟨B', J, hmB', hmJ, hB'_open, hJ_open, fun x hx t ht c hc => ?_⟩
  let w : Space (N + 1) := Fin.snoc (α := fun _ => ℝ) x t
  have hw_in_W : w ∈ W := h_box x hx t ht
  have hw_U : w ∈ U := hw_in_W.1
  have hw_M (j m : Fin (d + 1)) : |M j m w - A j m| < δ := by
    have := hw_in_W.2
    rw [Set.mem_iInter] at this
    have this_j := this j
    rw [Set.mem_iInter] at this_j
    exact this_j m
  obtain ⟨j, hj_ne⟩ := h_pert (fun j m => M j m w) hw_M c hc
  have h_iter_M (m : Fin (d + 1)) :
      iteratedDeriv j.1 (fun (s : ℝ) => φ m (w + s • eN)) 0 = M j m w :=
    iteratedDeriv_at_zero_eq hU_open (hφ_on_U m) eN j.1 w hw_U
  have h_sum_ne : iteratedDeriv j.1 (fun (s : ℝ) => ∑ m, c m * φ m (w + s • eN)) 0 ≠ 0 := by
    have h_slice_an (m : Fin (d + 1)) : AnalyticAt ℝ (fun (s : ℝ) => φ m (w + s • eN)) 0 := by
      have heq : (fun (s : ℝ) => φ m (w + s • eN)) = (fun (s : ℝ) => φ m (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) := by
        ext s; rw [snoc_init_add_eq]
      rw [heq]
      exact analyticAt_slice (hφ_on_U m w hw_U)
    have heq : (fun (s : ℝ) => ∑ m, c m * φ m (w + s • eN)) = (∑ m, fun (s : ℝ) => c m * φ m (w + s • eN)) := by
      ext s
      simp only [Finset.sum_apply]
    rw [heq]
    have h_cont : ∀ m ∈ Finset.univ, ContDiffAt ℝ (j.1 : WithTop ℕ∞) (fun (s : ℝ) => c m * φ m (w + s • eN)) 0 := by
      intro m _
      exact (analyticAt_const.mul (h_slice_an m)).contDiffAt
    rw [iteratedDeriv_sum h_cont]
    have h_term (m : Fin (d + 1)) :
        iteratedDeriv j.1 (fun (s : ℝ) => c m * φ m (w + s • eN)) 0 =
        c m * iteratedDeriv j.1 (fun (s : ℝ) => φ m (w + s • eN)) 0 := by
      exact iteratedDeriv_const_smul (R := ℝ) (h_slice_an m).contDiffAt (c m)
    simp_rw [h_term, h_iter_M]
    intro h_zero
    apply hj_ne
    have : (∑ m : Fin (d + 1), M j m w * c m) = ∑ m : Fin (d + 1), c m * M j m w := by
      congr 1; ext m; ring
    rw [this, h_zero]
  let F_c := fun v => ∑ i, c i * (v (Fin.last N) - w₀ (Fin.last N)) ^ (i : ℕ) * UU i v
  have h_fun_id (s : ℝ) :
      F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s)) = ∑ m, c m * φ m (w + s • eN) := by
    rw [snoc_init_add_eq]
    dsimp [F_c, φ]
    simp only [mul_assoc]
  have h_G_iter : iteratedDeriv j.1 (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) 0 ≠ 0 := by
    have : (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) = (fun (s : ℝ) => ∑ m, c m * φ m (w + s • eN)) := by
      ext s; rw [h_fun_id]
    rw [this]
    exact h_sum_ne
  dsimp only [yGeneralLE]
  have hw_eq : (Fin.snoc (α := fun _ => ℝ) x t) = w := rfl
  simp_rw [hw_eq]
  change analyticOrderAt (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) 0 ≤ (d : ℕ∞)
  by_cases hG_an : AnalyticAt ℝ (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) 0
  · by_contra h_not_le
    have h_gt : (d : ℕ∞) < analyticOrderAt (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) 0 :=
      not_le.mp h_not_le
    have h_le_d : d + 1 ≤ analyticOrderAt (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) 0 :=
      ENat.natCast_add_one_le_iff.mpr h_gt
    have hj_le : ((j.1 + 1 : ℕ) : ℕ∞) ≤ (d + 1 : ℕ∞) := by
      norm_cast
      have : j.1 ≤ d := Fin.is_le j
      omega
    have h_le_j : (j.1 + 1 : ℕ∞) ≤ analyticOrderAt (fun (s : ℝ) => F_c (Fin.snoc (Fin.init w) (w (Fin.last N) + s))) 0 :=
      hj_le.trans h_le_d
    have h_zero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG_an).mp h_le_j j.1 (Nat.lt_succ_self j.1)
    exact h_G_iter h_zero
  · rw [analyticOrderAt_of_not_analyticAt hG_an]
    exact bot_le

end Hilbert16.SetCells.Reduced
