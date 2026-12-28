import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The inner replacement of the infinite-anchor kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A finite family of positive reals has a common positive lower bound. -/
private lemma exists_pos_le_finset {ι : Type*} (f : ι → ℝ) (S : Finset ι) :
    (∀ i ∈ S, 0 < f i) → ∃ e : ℝ, 0 < e ∧ ∀ i ∈ S, e ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1, one_pos, fun i hi => by simp at hi⟩
  | insert j S _ ih =>
    intro hf
    obtain ⟨e, he, hle⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min e (f j), lt_min he (hf j (Finset.mem_insert_self j S)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

/-- The inner proportion is positive. -/
private lemma propInner_pos_aux (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) : 0 < propInner X word sign n' := by
  classical
  unfold propInner
  refine lt_min (by norm_num) ?_
  have key : ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; norm_num
    | insert x s _ ih =>
        intro hs
        rw [Finset.fold_insert_idem]
        exact lt_min (hs x (Finset.mem_insert_self x s))
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
  apply key
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨π, _, rfl⟩
  have hM : (1 : ℝ) ≤ max 1 (X.formal_bound word sign n' π).choose := le_max_left _ _
  exact lt_min (X.inner_formal word sign n' π).choose_spec.choose_spec.2.1
    (div_pos one_pos (by linarith))

/-- The inner proportion is at most `1 / (8 max 1 G₂)` for every prefactor. -/
private lemma propInner_le_aux (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propInner X word sign n' ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) := by
  classical
  unfold propInner
  refine (min_le_right _ _).trans ?_
  refine (Finset.fold_min_le _).mpr (Or.inr ⟨_, Finset.mem_image_of_mem _ hπ, ?_⟩)
  exact min_le_right _ _

/-- The formal constant of a prefactor, with the inner proportion bounded by it. -/
private lemma exists_formal_propInner (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    ∃ G2 : ℝ, 0 < G2 ∧
      (∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
        ‖X.formal word sign n' π jQ jq κ w‖ ≤
          G2 ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (∑ i, κ i)) ∧
      propInner X word sign n' ≤ 1 / (8 * max 1 G2) :=
  ⟨(X.formal_bound word sign n' π).choose, (X.formal_bound word sign n' π).choose_spec.1,
    (X.formal_bound word sign n' π).choose_spec.2, propInner_le_aux X word sign n' π hπ⟩
/-- The geometric series `∑ (1/2)^{|κ'|}` over the tail multi-indices. -/
private noncomputable def halfTsum : ℝ := ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)

private lemma halfTsum_nonneg : 0 ≤ halfTsum :=
  tsum_nonneg fun _ => by positivity

/-- The reduced inner room lies in the inner room of the charge data. -/
private lemma innerRoom_of_scaled (X : AdditiveChargeData K model) (sign : Bool) {q : ℂ}
    (hq : q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign) :
    q ∈ additiveInnerRoom X.threshold X.angle sign := by
  unfold additiveInnerRoom at hq ⊢
  obtain ⟨h1, h2⟩ := hq
  have hre : 0 < q.re := by linarith [X.threshold_large]
  have ha := X.angle_positive
  refine ⟨by linarith, lt_of_le_of_lt ?_ h2⟩
  nlinarith [mul_pos ha hre]

/-- The bounded ordinary part of the middle room lies in the room of the charge data. -/
private lemma chartBoundedOrd_mem_room (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {w : ComplexSpace n}
    (hw : w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G)) :
    chartBoundedOrd G w ∈ X.room := by
  have hρ := additiveOrdRadius_pos X G
  have hsub : w ∈ additiveGeomOrdDomain X G := by
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball] at hw ⊢
    linarith
  exact (additiveGeomOrdDomain_subset_target X G hsub).1.2

/-- Telescoping identity for the geometric series with ratio `3/4`. -/
private lemma sum_Ico_three_quarters_eq (J' k : ℕ) :
    ∑ jq ∈ Finset.Ico J' (J' + k), (3 / 4 : ℝ) ^ jq + 4 * (3 / 4 : ℝ) ^ (J' + k) =
      4 * (3 / 4 : ℝ) ^ J' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right _ _), pow_succ]
    linarith

/-- Geometric tail: a sum of `A (3/4)^{jq}` over `J' ≤ jq < J` is at most `4 A (3/4)^{J'}`. -/
private lemma geom_tail_le (A : ℝ) (hA : 0 ≤ A) (t : ℕ → ℝ) (J' J : ℕ)
    (ht : ∀ jq ∈ Finset.Ico J' J, t jq ≤ A * (3 / 4 : ℝ) ^ jq) :
    ∑ jq ∈ Finset.Ico J' J, t jq ≤ 4 * A * (3 / 4 : ℝ) ^ J' := by
  have hgeom : ∑ jq ∈ Finset.Ico J' J, (3 / 4 : ℝ) ^ jq ≤ 4 * (3 / 4 : ℝ) ^ J' := by
    rcases le_total J' J with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := sum_Ico_three_quarters_eq J' k
      have hk : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (J' + k) := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      positivity
  calc ∑ jq ∈ Finset.Ico J' J, t jq ≤ ∑ jq ∈ Finset.Ico J' J, A * (3 / 4 : ℝ) ^ jq :=
        Finset.sum_le_sum ht
    _ = A * ∑ jq ∈ Finset.Ico J' J, (3 / 4 : ℝ) ^ jq := by rw [Finset.mul_sum]
    _ ≤ A * (4 * (3 / 4 : ℝ) ^ J') := mul_le_mul_of_nonneg_left hgeom hA
    _ = 4 * A * (3 / 4 : ℝ) ^ J' := by ring

/-- `(3/4)^J ≤ exp(-y/8)` once `y/2 ≤ J`. -/
private lemma three_quarters_pow_le_exp (J : ℕ) (y : ℝ) (hy : y / 2 ≤ (J : ℝ)) :
    (3 / 4 : ℝ) ^ J ≤ Real.exp (-(y / 8)) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    have := Real.add_one_le_exp (-(1 / 4))
    linarith
  calc (3 / 4 : ℝ) ^ J ≤ (Real.exp (-(1 / 4))) ^ J := pow_le_pow_left₀ (by norm_num) h1 J
    _ = Real.exp (J * (-(1 / 4))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-(y / 8)) := Real.exp_le_exp.mpr (by linarith)

/-- Floor bounds for `x ≥ 2`. -/
private lemma floor_bounds_aux (x : ℝ) (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  have h1 := Nat.lt_floor_add_one x
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
  exact ⟨by linarith, by linarith, h2⟩

/-- Elementary bound: `G₂^jq jq! ‖q‖^{-jq} ≤ (3/4)^{jq}` when `jq/‖q‖ ≤ p` and `G₂ p ≤ 3/4`. -/
private lemma factorial_inv_pow_le (G2 : ℝ) (hG2 : 0 ≤ G2) (x : ℝ) (hx : 0 ≤ x) (jq : ℕ)
    (p : ℝ) (hp : (jq : ℝ) * x ≤ p) (hGp : G2 * p ≤ 3 / 4) :
    G2 ^ jq * (jq.factorial : ℝ) * x ^ jq ≤ (3 / 4 : ℝ) ^ jq := by
  have hfac : (jq.factorial : ℝ) ≤ (jq : ℝ) ^ jq := by
    exact_mod_cast Nat.factorial_le_pow jq
  have hp0 : 0 ≤ p := (mul_nonneg (Nat.cast_nonneg _) hx).trans hp
  calc G2 ^ jq * (jq.factorial : ℝ) * x ^ jq
      ≤ G2 ^ jq * (jq : ℝ) ^ jq * x ^ jq :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (pow_nonneg hG2 jq))
          (pow_nonneg hx jq)
    _ = (G2 * ((jq : ℝ) * x)) ^ jq := by ring
    _ ≤ (G2 * p) ^ jq :=
        pow_le_pow_left₀ (mul_nonneg hG2 (mul_nonneg (Nat.cast_nonneg _) hx))
          (mul_le_mul_of_nonneg_left hp hG2) jq
    _ ≤ (3 / 4 : ℝ) ^ jq := pow_le_pow_left₀ (mul_nonneg hG2 hp0) hGp jq

/-- Norm of one term `z₀^κ₀ z₁^κ₁ w^j E` when the factors are bounded. -/
private lemma norm_term_le (z0 z1 iQ E : ℂ) (M β X : ℝ) (B κ0 κ1 jQ : ℕ)
    (hM : 1 ≤ M) (hβ : 1 ≤ β) (hz0 : ‖z0‖ ≤ M) (hz1 : ‖z1‖ ≤ M)
    (hi : ‖iQ‖ ≤ β) (hE : ‖E‖ ≤ X) (h0 : κ0 ≤ B) (h1 : κ1 ≤ B) (hj : jQ ≤ B) :
    ‖z0 ^ κ0 * z1 ^ κ1 * iQ ^ jQ * E‖ ≤ M ^ B * M ^ B * β ^ B * X := by
  have hM0 : 0 ≤ M := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hp0 : ‖z0 ^ κ0‖ ≤ M ^ B := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz0 κ0).trans (pow_le_pow_right₀ hM h0)
  have hp1 : ‖z1 ^ κ1‖ ≤ M ^ B := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz1 κ1).trans (pow_le_pow_right₀ hM h1)
  have hp2 : ‖iQ ^ jQ‖ ≤ β ^ B := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hi jQ).trans (pow_le_pow_right₀ hβ hj)
  rw [norm_mul, norm_mul, norm_mul]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul hp0 hp1 (norm_nonneg _) (pow_nonneg hM0 B)) hp2
      (norm_nonneg _)
      (mul_nonneg (pow_nonneg hM0 B) (pow_nonneg hM0 B)))
    hE (norm_nonneg _)
    (mul_nonneg (mul_nonneg (pow_nonneg hM0 B) (pow_nonneg hM0 B)) (pow_nonneg hβ0 B))

/-- Exchange of the sum over `jq` with the sums over the two profile degrees. -/
private lemma swap_jq_inner {B Bq : ℕ} (g : ℕ → ℕ → ℕ → ℂ) :
    ∑ jq ∈ Finset.range Bq, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, g jq κ0 κ1 =
      ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, ∑ jq ∈ Finset.range Bq, g jq κ0 κ1 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ0 _ => ?_
  rw [Finset.sum_comm]

/-- The same exchange under the outer sum over `jQ`. -/
private lemma swap_jq_all {B Bq : ℕ} (G : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range Bq, ∑ κ0 ∈ Finset.range B,
        ∑ κ1 ∈ Finset.range B, G jQ jq κ0 κ1 =
      ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        ∑ jq ∈ Finset.range Bq, G jQ jq κ0 κ1 :=
  Finset.sum_congr rfl fun jQ _ => swap_jq_inner (G jQ)

/-- Norm of a triple sum, termwise bounded. -/
private lemma norm_triple_sum_le (B : ℕ) (f : ℕ → ℕ → ℕ → ℂ) (g : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ jQ ∈ Finset.range B, ∀ κ0 ∈ Finset.range B, ∀ κ1 ∈ Finset.range B,
      ‖f jQ κ0 κ1‖ ≤ g jQ κ0 κ1) :
    ‖∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, f jQ κ0 κ1‖ ≤
      ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B, g jQ κ0 κ1 :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun jQ hjQ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ0 hκ0 =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ1 hκ1 => h jQ hjQ κ0 hκ0 κ1 hκ1)))

/-- A constant factor passes through the triple sum. -/
private lemma sum_const_mul_triple (B : ℕ) (P e : ℝ) (K : ℕ → ℕ → ℕ → ℝ) :
    ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        P * (K jQ κ0 κ1 * e) =
      P * (∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        K jQ κ0 κ1) * e := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The inverse of `1 + θ` for a small perturbation. -/
private lemma norm_inv_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) : ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have h : ‖(1 + θ) - θ‖ ≤ ‖1 + θ‖ + ‖θ‖ := norm_sub_le _ _
  rw [add_sub_cancel_right, norm_one] at h
  have hlow : 29 / 32 ≤ ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc ‖1 + θ‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ = 32 / 29 := by norm_num

/-- The inverse outer clock on the middle room is at most `(1 + ‖y.1‖)^d (32/29)`. -/
private lemma norm_invClockQ_le (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (Y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G Y‖ ≤ 3 / 32) :
    ‖invClockQ hmodel X G Y‖ ≤ (1 + ‖Y.1‖) ^ X.denominator * (32 / 29) := by
  unfold invClockQ
  rw [norm_mul, norm_pow]
  have h1 : ‖Y.1 (slotHQ m)‖ ≤ 1 + ‖Y.1‖ := by
    have := norm_le_pi_norm Y.1 (slotHQ m)
    linarith [norm_nonneg Y.1]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) (norm_inv_one_add_le hθ)
    (norm_nonneg _) (by positivity)

/-- The tail of the five small arguments has norm at most the norm of the five arguments. -/
private lemma norm_chargeTail_le {s : Fin 5 → ℂ} {c : ℝ} (hc : 0 ≤ c) (hs : ‖s‖ ≤ c) :
    ‖chargeTail s‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  fin_cases i
  · exact (norm_le_pi_norm s 2).trans hs
  · exact (norm_le_pi_norm s 3).trans hs
  · exact (norm_le_pi_norm s 4).trans hs

/-- The series in the tail variables of one formal coefficient is bounded by the geometric
series `∑ (1/2)^{|κ'|}` times the coefficient bound. -/
private lemma norm_chargeSeries_formal_le (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (G₂ : ℝ) (hG₂ : 0 ≤ G₂)
    (hfb : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i))
    (jQ jq : ℕ) (α : Fin 2 → ℕ) (w : ComplexSpace a) (hw : w ∈ X.room)
    (ζ : Fin 3 → ℂ) (hζ : ‖ζ‖ ≤ 3 / 4 * X.radius) :
    ‖chargeSeries (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ‖ ≤
      G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
        ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) := by
  have hr : 0 < X.radius := X.radius_positive
  have hr' : X.radius ≠ 0 := hr.ne'
  have h2r : 0 < 2 * X.radius := by linarith
  have hsum_idx : ∀ κ' : Fin 3 → ℕ,
      (∑ i, (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) i) = α 0 + α 1 + ∑ i, κ' i := by
    intro κ'
    simp [Fin.sum_univ_five, Fin.sum_univ_three]
    ring
  have hK0 : 0 ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG₂ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hC0 : 0 ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
      (2 * X.radius) ^ (α 0 + α 1) := div_nonneg hK0 (pow_nonneg h2r.le _)
  have hterm : ∀ κ' : Fin 3 → ℕ,
      ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ κ'‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) := by
    intro κ'
    have h1 := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
    rw [hsum_idx κ'] at h1
    have h2 : ‖chargeMonomial ζ κ'‖ ≤ (3 / 4 * X.radius) ^ (∑ i, κ' i) := by
      unfold chargeMonomial
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun idx _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ idx).trans hζ) _
    have hs : (3 / 4 * X.radius) ^ (∑ i, κ' i) =
        (3 / 8 : ℝ) ^ (∑ i, κ' i) * (2 * X.radius) ^ (∑ i, κ' i) := by
      rw [← mul_pow]
      congr 1
      ring
    have hden : 0 ≤ (2 * X.radius) ^ (α 0 + α 1 + ∑ i, κ' i) := pow_nonneg h2r.le _
    rw [norm_mul]
    calc ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w‖ * ‖chargeMonomial ζ κ'‖
        ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1 + ∑ i, κ' i) * (3 / 4 * X.radius) ^ (∑ i, κ' i) :=
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hK0 hden)
      _ = G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * (3 / 8 : ℝ) ^ (∑ i, κ' i) := by
          rw [pow_add (2 * X.radius) (α 0 + α 1) (∑ i, κ' i), hs]
          field_simp
      _ ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hC0
  have hsum : Summable (fun κ' : Fin 3 → ℕ =>
      G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
        (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i)) :=
    (summable_half_pow_sum 3).mul_left _
  have hnorm : Summable (fun κ' : Fin 3 → ℕ =>
      ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ κ'‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  unfold chargeSeries
  calc ‖∑' κ' : Fin 3 → ℕ, X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
          chargeMonomial ζ κ'‖
      ≤ ∑' κ' : Fin 3 → ℕ, ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
          chargeMonomial ζ κ'‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' κ' : Fin 3 → ℕ, G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          Summable.tsum_le_tsum hterm hnorm hsum
    _ = G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          tsum_mul_left

/-- The infinite-anchor kernel and its profile-truncated optimal `h_q` series of bin `p` differ by
`C (1 + ‖y.1‖)^κc e^{-c |q|}` on the middle room, where the inner clock `q` (the parameter slot) is large in the
reduced inner room, the inverse inner clock of the slots is `q⁻¹`, and the bin anchor is within the factor `8`
of `|q|`.

Proof sketch: write `q := y.2.1`, `ζ := additiveSmallArgs hmodel X G (y.1, y.2.2)` (`‖ζ‖ ≤ 3/4 X.radius` on the
middle room, `PrefixBallDefs.lean:36`), `ζ' := chargeTail ζ`, `w := chartBoundedOrd G y.2.2 ∈ X.room`
(`additiveGeomOrdDomain_subset_target`), `J := binOrderInner X word sign n' p = ⌊(3/4) propInner · binAnchor p⌋₊`
(`PrefixShiftsBase.lean:2465`). By `hinv` the difference is
`U · Σ_{jQ < B} invClockQ^jQ · Σ_{κ0, κ1 < B} ζ₀^κ0 ζ₁^κ1 · E_{jQ,κ0,κ1}` with
`E := X.infinite … jQ ![κ0, κ1] q ζ' w − Σ_{jq < J} chargeSeries (κ' ↦ X.formal … jQ jq ![κ0, κ1, κ'…] w) ζ' q⁻¹^jq`.
Let `G₂ := (X.formal_bound word sign n' π).choose`; `propInner ≤ 1 / (8 max 1 G₂)` (`propInner`, `hπ`,
`Finset.fold_min_le`). For each of the finitely many `α = ![κ0, κ1]` take `G₁, prop₀(α)` from
`X.infinite_formal word sign n' π α`, put `prop' := min (min_α prop₀(α)) (propInner / 64)`, its `decay, constant`
(min resp. max over `α`), `J' := ⌊prop' ‖q‖⌋₊`; for `‖q‖ ≥ Q₀ := 2 / prop'` one has `prop' ‖q‖ ≤ 2 J'`,
`J' ≤ prop' ‖q‖` and `J' ≤ J` (from `binAnchor p ≥ ‖q‖ / 8`). Split `E` at `J'`: the first part is at most
`constant G₁^(jQ+1) jQ! e^{-decay ‖q‖}` (`X.infinite_formal`, `ζ' ∈ ball 0 X.radius`); in the second,
`J' ≤ jq < J`, each charge series is at most `8 G₂^(jQ+jq+1) jQ! jq! (2 X.radius)^(-(κ0+κ1))` (termwise
`X.formal_bound`, `‖ζ'^κ'‖ ≤ (3/4 X.radius)^|κ'|`, `summable_half_pow_sum`), and
`jq! ‖q‖^(-jq) G₂^jq ≤ (G₂ jq / ‖q‖)^jq ≤ (3/4)^jq` (`jq ≤ J ≤ 6 propInner ‖q‖`), so the tail is at most
`C (3/4)^(J') ≤ C e^{-(prop'/8) ‖q‖}` (`J' ≥ prop' ‖q‖ / 2`). The unit `U` is bounded on the middle room
(`exists_largePrefactorUnit_bound`, `PrefixColumnStructure/LargePrefactorUnitBound.lean`), `‖ζ₀‖, ‖ζ₁‖ ≤ X.radius`,
`‖invClockQ‖ ≤ (1 + ‖y.1‖)^d · 32/29` (as in `exists_additiveInfiniteInner_bound`,
`Pending/PrefixBallInfiniteInner.lean`); take `κc := X.denominator * B`, `c := min decay (prop'/8)`.
Source: `06-additive.tex:1385–1420`. -/
theorem additiveInfinite_formalKernel_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp B : ℕ) :
    ∃ C c κc Q₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ κc ∧
      ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p : ℤ),
        (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
        y.2.1 ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
        invClockInner X G (y.1, y.2.2) = (y.2.1)⁻¹ →
        Q₀ ≤ ‖y.2.1‖ → (1 / 8) * ‖y.2.1‖ ≤ binAnchor p → binAnchor p ≤ 8 * ‖y.2.1‖ →
        ‖additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B y -
            additiveInfiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p y‖ ≤
          C * (1 + ‖y.1‖) ^ κc * Real.exp (-(c * ‖y.2.1‖)) := by
  classical
  have hr : 0 < X.radius := X.radius_positive
  obtain ⟨G2, hG2pos, hfb, hpI⟩ := exists_formal_propInner X word sign n' π hπ
  have hPin0 : 0 < propInner X word sign n' := propInner_pos_aux X word sign n'
  have hG2Pin : G2 * propInner X word sign n' ≤ 1 / 8 := by
    have hGM : G2 ≤ max 1 G2 := le_max_right _ _
    have hM0 : (0 : ℝ) < max 1 G2 := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc G2 * propInner X word sign n' ≤ G2 * (1 / (8 * max 1 G2)) :=
          mul_le_mul_of_nonneg_left hpI hG2pos.le
      _ ≤ max 1 G2 * (1 / (8 * max 1 G2)) :=
          mul_le_mul_of_nonneg_right hGM (div_nonneg zero_le_one (by linarith))
      _ = 1 / 8 := by field_simp
  choose G0 p0 hG0 using X.infinite_formal word sign n' π
  obtain ⟨prop, hprop0, hprop_p0, hprop_Pin⟩ : ∃ prop : ℝ, 0 < prop ∧
      (∀ κ0 ∈ Finset.range B, ∀ κ1 ∈ Finset.range B, prop ≤ p0 ![κ0, κ1]) ∧
      prop ≤ propInner X word sign n' / 64 := by
    obtain ⟨e0, he0, he0le⟩ := exists_pos_le_finset (fun pr : ℕ × ℕ => p0 ![pr.1, pr.2])
      (Finset.range B ×ˢ Finset.range B) fun pr _ => (hG0 ![pr.1, pr.2]).2.1
    exact ⟨min e0 (propInner X word sign n' / 64), lt_min he0 (div_pos hPin0 (by norm_num)),
      fun κ0 hκ0 κ1 hκ1 => (min_le_left _ _).trans
        (he0le (κ0, κ1) (Finset.mem_product.mpr ⟨hκ0, hκ1⟩)), min_le_right _ _⟩
  have hα := fun (κ0 κ1 : ℕ) (hκ0 : κ0 ∈ Finset.range B) (hκ1 : κ1 ∈ Finset.range B) =>
    (hG0 ![κ0, κ1]).2.2 prop hprop0 (hprop_p0 κ0 hκ0 κ1 hκ1)
  choose! dec con hdec hcon hbd using hα
  obtain ⟨c, hc0, hcdec, hcprop⟩ : ∃ c : ℝ, 0 < c ∧
      (∀ κ0 ∈ Finset.range B, ∀ κ1 ∈ Finset.range B, c ≤ dec κ0 κ1) ∧ c ≤ prop / 8 := by
    obtain ⟨c1, hc1, hc1le⟩ := exists_pos_le_finset (fun pr : ℕ × ℕ => dec pr.1 pr.2)
      (Finset.range B ×ˢ Finset.range B) fun pr hpr => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact hdec pr.1 pr.2 h1 h2
    exact ⟨min c1 (prop / 8), lt_min hc1 (by linarith), fun κ0 hκ0 κ1 hκ1 =>
      (min_le_left _ _).trans (hc1le (κ0, κ1) (Finset.mem_product.mpr ⟨hκ0, hκ1⟩)),
      min_le_right _ _⟩
  obtain ⟨Lu, hLu0, hLu⟩ := exists_largePrefactorUnit_bound hmodel X G r0 π uExp vExp
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Lu * (max 1 X.radius) ^ B * (max 1 X.radius) ^ B *
      (32 / 29 : ℝ) ^ B * ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        (|con κ0 κ1 * G0 ![κ0, κ1] ^ (jQ + 1) * (jQ.factorial : ℝ)| +
          4 * |G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum|) :=
    ⟨_, rfl⟩
  have hM1 : 0 ≤ max 1 X.radius := le_trans zero_le_one (le_max_left _ _)
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLu0 (pow_nonneg hM1 B))
      (pow_nonneg hM1 B)) (pow_nonneg (by norm_num) B))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))
  refine ⟨C, c, ((X.denominator * B : ℕ) : ℝ), 2 / prop, hC0, hc0, Nat.cast_nonneg _, ?_⟩
  intro y p hmid hq hinv hQ0 hp1 hp2
  have hmidU : (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G := hmid
  obtain ⟨hball, hθQ, hθq, hsa⟩ := hmid
  have hqin := innerRoom_of_scaled X sign hq
  have hq2 : 2 ≤ prop * ‖y.2.1‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hprop0).mp hQ0
  have hζ'n : ‖chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))‖ ≤ 3 / 4 * X.radius :=
    norm_chargeTail_le (by linarith) hsa
  have hw : chartBoundedOrd G y.2.2 ∈ X.room := chartBoundedOrd_mem_room X G hball
  have hbA0 : 0 < binAnchor p := binAnchor_pos p
  have hq0 : 0 < ‖y.2.1‖ := by nlinarith [norm_nonneg y.2.1]
  have hJb : ((binOrderInner X word sign n' p : ℕ) : ℝ) ≤
      6 * propInner X word sign n' * ‖y.2.1‖ := by
    have h1 : ((binOrderInner X word sign n' p : ℕ) : ℝ) ≤
        (3 / 4) * propInner X word sign n' * binAnchor p := by
      unfold binOrderInner
      exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hPin0.le) hbA0.le)
    calc ((binOrderInner X word sign n' p : ℕ) : ℝ)
        ≤ (3 / 4) * propInner X word sign n' * binAnchor p := h1
      _ ≤ (3 / 4) * propInner X word sign n' * (8 * ‖y.2.1‖) :=
          mul_le_mul_of_nonneg_left hp2 (mul_nonneg (by norm_num) hPin0.le)
      _ = 6 * propInner X word sign n' * ‖y.2.1‖ := by ring
  have hJ'Jb : ⌊prop * ‖y.2.1‖⌋₊ ≤ binOrderInner X word sign n' p := by
    unfold binOrderInner
    apply Nat.floor_le_floor
    calc prop * ‖y.2.1‖ ≤ (propInner X word sign n' / 64) * ‖y.2.1‖ :=
          mul_le_mul_of_nonneg_right hprop_Pin (norm_nonneg _)
      _ ≤ (propInner X word sign n' / 64) * (8 * binAnchor p) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hPin0.le (by norm_num))
      _ ≤ (3 / 4) * propInner X word sign n' * binAnchor p := by
          nlinarith [mul_nonneg hPin0.le hbA0.le]
  have hE : ∀ (jQ κ0 κ1 J : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      κ0 < B → κ1 < B → q ∈ additiveInnerRoom X.threshold X.angle sign →
      ‖ζ'‖ ≤ 3 / 4 * X.radius → w ∈ X.room → 2 ≤ prop * ‖q‖ →
      (J : ℝ) ≤ 6 * propInner X word sign n' * ‖q‖ → ⌊prop * ‖q‖⌋₊ ≤ J →
      ‖X.infinite word sign n' π jQ ![κ0, κ1] q ζ' w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ' : Fin 3 → ℕ =>
            X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
        (|con κ0 κ1 * G0 ![κ0, κ1] ^ (jQ + 1) * (jQ.factorial : ℝ)| +
          4 * |G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum|) *
        Real.exp (-(c * ‖q‖)) := by
    intro jQ κ0 κ1 J q ζ' w hκ0 hκ1 hqin' hζ hw' hq2' hJ hJ'
    have hκ0m : κ0 ∈ Finset.range B := Finset.mem_range.mpr hκ0
    have hκ1m : κ1 ∈ Finset.range B := Finset.mem_range.mpr hκ1
    have hq0 : 0 < ‖q‖ := by nlinarith [norm_nonneg q]
    have hqne : ‖q‖ ≠ 0 := hq0.ne'
    have hζball : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) X.radius :=
      mem_ball_zero_iff.mpr (by linarith)
    have hfl := floor_bounds_aux (prop * ‖q‖) hq2'
    have hA0 : 0 ≤ G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum :=
      mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hG2pos.le _) (Nat.cast_nonneg _))
        (pow_nonneg (by linarith) _)) halfTsum_nonneg
    -- the first part: the remainder at the truncation index `⌊prop ‖q‖⌋₊`
    have h1 := hbd κ0 κ1 hκ0m hκ1m jQ q ζ' w hqin' hζball hw' ⌊prop * ‖q‖⌋₊ hfl.2.1 hfl.2.2
    have hdec_le : Real.exp (-(dec κ0 κ1 * ‖q‖)) ≤ Real.exp (-(c * ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (hcdec κ0 hκ0m κ1 hκ1m) (norm_nonneg q)
      linarith
    have hK1 : (con κ0 κ1 * G0 ![κ0, κ1] ^ (jQ + 1) * (jQ.factorial : ℝ)) *
        Real.exp (-(dec κ0 κ1 * ‖q‖)) ≤
        |con κ0 κ1 * G0 ![κ0, κ1] ^ (jQ + 1) * (jQ.factorial : ℝ)| * Real.exp (-(c * ‖q‖)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hdec_le (abs_nonneg _))
    -- the second part: the tail `⌊prop ‖q‖⌋₊ ≤ jq < J`
    have hterm : ∀ jq ∈ Finset.Ico ⌊prop * ‖q‖⌋₊ J,
        ‖chargeSeries (fun κ' : Fin 3 → ℕ =>
            X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
          G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum *
            (3 / 4 : ℝ) ^ jq := by
      intro jq hjq
      have hjqJ : jq < J := (Finset.mem_Ico.mp hjq).2
      have hc := norm_chargeSeries_formal_le X word sign n' π G2 hG2pos.le hfb jQ jq
        ![κ0, κ1] w hw' ζ' hζ
      have hjb : (jq : ℝ) * ‖q‖⁻¹ ≤ 6 * propInner X word sign n' := by
        have h3 : (jq : ℝ) ≤ 6 * propInner X word sign n' * ‖q‖ :=
          (Nat.cast_le.mpr hjqJ.le).trans hJ
        calc (jq : ℝ) * ‖q‖⁻¹ ≤ (6 * propInner X word sign n' * ‖q‖) * ‖q‖⁻¹ :=
              mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (norm_nonneg _))
          _ = 6 * propInner X word sign n' := by rw [mul_inv_cancel_right₀ hqne]
      have hGp : G2 * (6 * propInner X word sign n') ≤ 3 / 4 := by nlinarith [hG2Pin]
      have hpow := factorial_inv_pow_le G2 hG2pos.le ‖q‖⁻¹
        (inv_nonneg.mpr (norm_nonneg _)) jq (6 * propInner X word sign n') hjb hGp
      rw [norm_mul, norm_pow, norm_inv]
      calc ‖chargeSeries (fun κ' : Fin 3 → ℕ =>
              X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w) ζ'‖ * ‖q‖⁻¹ ^ jq
          ≤ (G2 ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
              (2 * X.radius) ^ (κ0 + κ1) * halfTsum) * ‖q‖⁻¹ ^ jq :=
            mul_le_mul_of_nonneg_right hc (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
        _ = G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum *
              (G2 ^ jq * (jq.factorial : ℝ) * ‖q‖⁻¹ ^ jq) := by ring
        _ ≤ G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum *
              (3 / 4 : ℝ) ^ jq := mul_le_mul_of_nonneg_left hpow hA0
    have hS : ‖∑ jq ∈ Finset.Ico ⌊prop * ‖q‖⌋₊ J, chargeSeries (fun κ' : Fin 3 → ℕ =>
            X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
        4 * (G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum) *
          (3 / 4 : ℝ) ^ ⌊prop * ‖q‖⌋₊ :=
      (norm_sum_le _ _).trans (geom_tail_le _ hA0
        (fun jq => ‖chargeSeries (fun κ' : Fin 3 → ℕ =>
            X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖)
        _ _ hterm)
    have hexp2 : (3 / 4 : ℝ) ^ ⌊prop * ‖q‖⌋₊ ≤ Real.exp (-(prop * ‖q‖ / 8)) :=
      three_quarters_pow_le_exp _ _ hfl.1
    have hcq : c * ‖q‖ ≤ prop / 8 * ‖q‖ := mul_le_mul_of_nonneg_right hcprop (norm_nonneg q)
    have hexp3 : Real.exp (-(prop * ‖q‖ / 8)) ≤ Real.exp (-(c * ‖q‖)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hK2 : 4 * (G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
          halfTsum) * (3 / 4 : ℝ) ^ ⌊prop * ‖q‖⌋₊ ≤
        4 * |G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum| *
          Real.exp (-(c * ‖q‖)) := by
      have hA4 : 0 ≤ 4 * (G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
          halfTsum) := mul_nonneg (by norm_num) hA0
      have hAabs : 4 * (G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
          halfTsum) ≤ 4 * |G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
          halfTsum| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      have hstep1 := mul_le_mul_of_nonneg_left hexp2 hA4
      have hstep2 := mul_le_mul_of_nonneg_left hexp3 (by positivity :
        (0 : ℝ) ≤ 4 * |G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
          halfTsum|)
      have hstep3 := mul_le_mul_of_nonneg_right hAabs (Real.exp_nonneg (-(prop * ‖q‖ / 8)))
      exact hstep1.trans (hstep3.trans hstep2)
    rw [← Finset.sum_range_add_sum_Ico _ hJ', ← sub_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (h1.trans hK1) (hS.trans hK2)).trans
      (le_of_eq (by ring)))
  have hinvb := norm_invClockQ_le hmodel X G (y.1, y.2.2) hθQ
  have hUb := hLu (y.1, y.2.2) hmidU
  have hT1 : (1 : ℝ) ≤ 1 + ‖y.1‖ := by linarith [norm_nonneg y.1]
  have hβ1 : (1 : ℝ) ≤ (1 + ‖y.1‖) ^ X.denominator * (32 / 29) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (by norm_num)
  have hM1' : (1 : ℝ) ≤ max 1 X.radius := le_max_left _ _
  have h34 : 3 / 4 * X.radius ≤ max 1 X.radius := le_trans (by linarith) (le_max_right _ _)
  have hζ0 : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ≤ max 1 X.radius :=
    ((norm_le_pi_norm _ 0).trans hsa).trans h34
  have hζ1 : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 1‖ ≤ max 1 X.radius :=
    ((norm_le_pi_norm _ 1).trans hsa).trans h34
  have hβpow : ((1 + ‖y.1‖) ^ X.denominator * (32 / 29 : ℝ)) ^ B =
      (1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29 : ℝ) ^ B := by
    rw [mul_pow, ← pow_mul]
  have key : additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B y -
      additiveInfiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p y =
      largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
        ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
          (additiveSmallArgs hmodel X G (y.1, y.2.2) 0 ^ κ0 *
            additiveSmallArgs hmodel X G (y.1, y.2.2) 1 ^ κ1 *
            invClockQ hmodel X G (y.1, y.2.2) ^ jQ) *
          (X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
              (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))
              (chartBoundedOrd G y.2.2) -
            ∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
              chargeSeries (fun κ' : Fin 3 → ℕ =>
                  X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2]
                    (chartBoundedOrd G y.2.2))
                (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) * (y.2.1)⁻¹ ^ jq) := by
    unfold additiveInfiniteInner additiveInfiniteFormalKernel
    simp only [hinv]
    rw [← mul_sub, swap_jq_all]
    congr 1
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [key, norm_mul]
  refine (mul_le_mul hUb (norm_triple_sum_le B
      (fun jQ κ0 κ1 => (additiveSmallArgs hmodel X G (y.1, y.2.2) 0 ^ κ0 *
            additiveSmallArgs hmodel X G (y.1, y.2.2) 1 ^ κ1 *
            invClockQ hmodel X G (y.1, y.2.2) ^ jQ) *
          (X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
              (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))
              (chartBoundedOrd G y.2.2) -
            ∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
              chargeSeries (fun κ' : Fin 3 → ℕ =>
                  X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2]
                    (chartBoundedOrd G y.2.2))
                (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) * (y.2.1)⁻¹ ^ jq))
      (fun jQ κ0 κ1 => ((max 1 X.radius) ^ B * (max 1 X.radius) ^ B *
          ((1 + ‖y.1‖) ^ X.denominator * (32 / 29 : ℝ)) ^ B) *
        ((|con κ0 κ1 * G0 ![κ0, κ1] ^ (jQ + 1) * (jQ.factorial : ℝ)| +
          4 * |G2 ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) * halfTsum|) *
          Real.exp (-(c * ‖y.2.1‖))))
      ?_) (norm_nonneg _) hLu0).trans (le_of_eq ?_)
  · intro jQ hjQ κ0 hκ0 κ1 hκ1
    exact norm_term_le _ _ _ _ _ _ _ B κ0 κ1 jQ hM1' hβ1 hζ0 hζ1 hinvb
      (hE jQ κ0 κ1 (binOrderInner X word sign n' p) y.2.1
        (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (chartBoundedOrd G y.2.2)
        (Finset.mem_range.mp hκ0) (Finset.mem_range.mp hκ1) hqin hζ'n hw hq2 hJb hJ'Jb)
      (Finset.mem_range.mp hκ0).le (Finset.mem_range.mp hκ1).le (Finset.mem_range.mp hjQ).le
  · rw [sum_const_mul_triple, hC, Real.rpow_natCast, hβpow]
    ring

end Hilbert16.AdditiveA
