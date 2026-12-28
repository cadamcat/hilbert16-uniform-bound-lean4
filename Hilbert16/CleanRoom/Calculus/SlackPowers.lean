import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
/-! # Powers of small heights against the slacks of the bands

A high power of a height of the size of the reciprocal of a large rate lies below the square of the slack of a cost
which grows like a lower power of the rate. The costs of the collar and of the side width of a band grow like powers
of its rate.
Source: `02-flags.tex:581–697,729–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem costSlack_anti {x y : ℝ} (h : |x| ≤ |y|) : costSlack y ≤ costSlack x := by
  unfold costSlack
  have x0 : 0 < 2 * (1 + |x|) := by have := abs_nonneg x; linarith
  exact one_div_le_one_div_of_le x0 (by linarith)

theorem costSlack_lt_one (x : ℝ) : costSlack x < 1 := (costSlack_le x).trans_lt (by norm_num)

/-- A power of a height below the reciprocal of a large number, of order above twice the growth of a cost, lies
below the square of an eighth of the slack of the cost. -/
theorem exists_rate_slack {B K C : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K) (C0 : 0 ≤ C) {e T : ℕ} (hT : 2 * e + 1 ≤ T) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, |y| ≤ C * x ^ e → ∀ t : ℝ, |t| ≤ K / x →
      B * |t| ^ T ≤ (costSlack y / 8) ^ 2 := by
  refine ⟨max 1 (256 * (C + 1) ^ 2 * B * (K + 1) ^ T), le_max_left _ _, fun x hx y hy t ht => ?_⟩
  have x1 : 1 ≤ x := (le_max_left _ _).trans hx
  have x0 : 0 < x := by linarith
  have big : 256 * (C + 1) ^ 2 * B * (K + 1) ^ T ≤ x := (le_max_right _ _).trans hx
  have C1 : 0 < C + 1 := by linarith
  have K1 : 0 < K + 1 := by linarith
  set E := x ^ e with hE
  set Q := x ^ (T - 2 * e) with hQ
  have E1 : 1 ≤ E := one_le_pow₀ x1
  have E0 : 0 < E := by linarith
  have Q0 : 0 < Q := pow_pos x0 _
  have xQ : x ≤ Q := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ Q := pow_le_pow_right₀ x1 (by omega)
  have xT : x ^ T = E ^ 2 * Q := by
    rw [hE, hQ, ← pow_mul, ← pow_add]
    congr 1
    omega
  -- the slack of the cost
  have cost : 1 + |y| ≤ (C + 1) * E := by nlinarith
  have inner0 : 0 < 2 * ((C + 1) * E) := by positivity
  have slack : 1 / (2 * ((C + 1) * E)) ≤ costSlack y := by
    unfold costSlack
    have y0 : 0 < 2 * (1 + |y|) := by have := abs_nonneg y; linarith
    exact one_div_le_one_div_of_le y0 (by linarith)
  have slack0 : 0 ≤ 1 / (2 * ((C + 1) * E)) := (one_div_pos.mpr inner0).le
  have square : (1 / (2 * ((C + 1) * E)) / 8) ^ 2 ≤ (costSlack y / 8) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg slack0 (by norm_num)) (div_le_div_of_nonneg_right slack (by norm_num)) 2
  refine le_trans ?_ square
  -- the power of the height
  have t0 : |t| ≤ (K + 1) / x := ht.trans (div_le_div_of_nonneg_right (by linarith) x0.le)
  have tpow : |t| ^ T ≤ (K + 1) ^ T / (E ^ 2 * Q) := by
    have h := pow_le_pow_left₀ (abs_nonneg t) t0 T
    rwa [div_pow, xT] at h
  have EQ0 : 0 < E ^ 2 * Q := by positivity
  have KT0 : 0 ≤ (K + 1) ^ T := pow_nonneg K1.le T
  have numerator : B * (K + 1) ^ T * (256 * (C + 1) ^ 2) ≤ Q := by nlinarith
  have C2 : 0 < 256 * (C + 1) ^ 2 := by positivity
  calc B * |t| ^ T ≤ B * ((K + 1) ^ T / (E ^ 2 * Q)) := mul_le_mul_of_nonneg_left tpow B0
    _ = B * (K + 1) ^ T / (E ^ 2 * Q) := by rw [mul_div_assoc]
    _ ≤ (Q / (256 * (C + 1) ^ 2)) / (E ^ 2 * Q) := by
        apply div_le_div_of_nonneg_right _ EQ0.le
        rw [le_div_iff₀ C2]
        exact numerator
    _ = (1 / (2 * ((C + 1) * E)) / 8) ^ 2 := by
        have Qn : Q ≠ 0 := Q0.ne'
        have En : E ≠ 0 := E0.ne'
        have Cn : C + 1 ≠ 0 := C1.ne'
        field_simp
        ring

/-- The same power lies below one. -/
theorem exists_rate_unit {B K : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K) {T : ℕ} (hT : 1 ≤ T) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ t : ℝ, |t| ≤ K / x → B * |t| ^ T ≤ 1 := by
  obtain ⟨X₀, X1, slack⟩ := exists_rate_slack B0 K0 (le_refl (0 : ℝ)) (e := 0) (T := T) (by omega)
  refine ⟨X₀, X1, fun x hx t ht => (slack x hx 0 (by simp) t ht).trans ?_⟩
  have h0 := costSlack_pos 0
  have h1 := costSlack_lt_one 0
  have : costSlack 0 / 8 ≤ 1 := by linarith
  calc (costSlack 0 / 8) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    _ = 1 := one_pow 2

/-- The collar cost of a band grows like the square of its rate. -/
theorem collarCost_le (G : AngularGeometry P) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
    |collarCost G j u| ≤ G.constant / G.epsilon j * P.rate j u ^ 2 := by
  have started : (G.room true j).start < u := by rw [G.common_start]; exact late
  have rate0 := G.rates_positive true j u started
  have K0 := G.constant_positive
  have eps0 := G.epsilon_positive j
  unfold collarCost
  rw [abs_of_nonneg (div_nonneg (mul_nonneg K0.le (sq_nonneg _)) eps0.le)]
  rw [div_mul_eq_mul_div]

/-- The side cost of a band grows like a power of its rate. -/
theorem sideCost_le (G : AngularGeometry P) (j : Fin m) {u : ℝ} (late : G.commonStart < u)
    (one : 1 ≤ P.rate j u) :
    |sideCost G j u| ≤ G.constant * (G.constant + 1) ^ G.bufferPower * P.rate j u ^ (G.bufferPower + 1) := by
  have started : (G.room true j).start < u := by rw [G.common_start]; exact late
  have rate0 : 0 < P.rate j u := by linarith
  have log1 := G.reference_positive true j j u started
  have bounds := (G.real_rate_bounds true j j u started).1
  have K0 := G.constant_positive
  have fle : P.referenceLog j u ≤ G.constant * P.rate j u := by
    rw [div_le_iff₀ K0] at bounds
    linarith
  have base : 1 + P.referenceLog j u ≤ (G.constant + 1) * P.rate j u := by nlinarith
  have base0 : 0 ≤ 1 + P.referenceLog j u := by linarith
  unfold sideCost
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg K0.le rate0.le) (pow_nonneg base0 _))]
  calc G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower
      ≤ G.constant * P.rate j u * ((G.constant + 1) * P.rate j u) ^ G.bufferPower :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ base0 base _) (mul_nonneg K0.le rate0.le)
    _ = G.constant * (G.constant + 1) ^ G.bufferPower * P.rate j u ^ (G.bufferPower + 1) := by
        rw [mul_pow, pow_succ]
        ring

/-- A point of the room of a band lies at a height below the constant over the rate. -/
theorem room_height_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) : |signedHeight sign z| ≤ G.constant / P.rate j z.re := by
  have h := G.angular_width sign j z hz
  cases sign <;> simpa [signedHeight, lateralSign, abs_neg] using h

end Hilbert16.CleanRoom
