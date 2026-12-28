import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Tails of both optimal orders with the actual inverse slots -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A Gevrey-type tail: when `‖c j‖ ≤ K H^j j!`, the terms `c j * z ^ j` with `N ≤ j < J` sum to
at most `2 K H^N N! ‖z‖^N`, provided `H J ‖z‖ ≤ 1/2`. -/
private lemma doubleTail_sum_Ico_le {Kc Hc : ℝ} (hK : 0 ≤ Kc) (hH : 0 ≤ Hc) (c : ℕ → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ Kc * Hc ^ j * (j.factorial : ℝ)) (z : ℂ) (N J : ℕ)
    (hsmall : Hc * (J : ℝ) * ‖z‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.Ico N J, c j * z ^ j‖ ≤ 2 * Kc * Hc ^ N * (N.factorial : ℝ) * ‖z‖ ^ N := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ j, A j = Kc * Hc ^ j * (j.factorial : ℝ) * ‖z‖ ^ j :=
    ⟨fun j => Kc * Hc ^ j * (j.factorial : ℝ) * ‖z‖ ^ j, fun j => rfl⟩
  have hA_nonneg : ∀ j, 0 ≤ A j := fun j => by
    rw [hA]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg hH j)) (Nat.cast_nonneg _))
      (pow_nonneg hz j)
  have hA_succ : ∀ j, A (j + 1) = A j * (Hc * ((j + 1 : ℕ) : ℝ) * ‖z‖) := by
    intro j
    rw [hA, hA, Nat.factorial_succ]
    push_cast
    ring
  have hA_ratio : ∀ j, j + 1 ≤ J → A (j + 1) ≤ A j * (1 / 2) := by
    intro j hj
    rw [hA_succ j]
    refine mul_le_mul_of_nonneg_left ?_ (hA_nonneg j)
    have hjJ : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjJ hH) hz).trans hsmall
  have hA_geom : ∀ k, N + k ≤ J → A (N + k) ≤ A N * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : A (N + k + 1) ≤ A (N + k) * (1 / 2) := hA_ratio (N + k) (by omega)
      have h2 : A (N + k) ≤ A N * (1 / 2) ^ k := ih (by omega)
      show A (N + k + 1) ≤ A N * (1 / 2) ^ (k + 1)
      calc A (N + k + 1) ≤ A (N + k) * (1 / 2) := h1
        _ ≤ (A N * (1 / 2) ^ k) * (1 / 2) := mul_le_mul_of_nonneg_right h2 (by norm_num)
        _ = A N * (1 / 2) ^ (k + 1) := by ring
  have hterm : ∀ j ∈ Finset.Ico N J, ‖c j * z ^ j‖ ≤ A j := by
    intro j _
    rw [norm_mul, norm_pow, hA]
    exact mul_le_mul_of_nonneg_right (hc j) (pow_nonneg hz j)
  calc ‖∑ j ∈ Finset.Ico N J, c j * z ^ j‖
      ≤ ∑ j ∈ Finset.Ico N J, ‖c j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico N J, A j := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.range (J - N), A (N + k) := Finset.sum_Ico_eq_sum_range A N J
    _ ≤ ∑ k ∈ Finset.range (J - N), A N * (1 / 2) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        exact hA_geom k (by have := Finset.mem_range.mp hk; omega)
    _ = A N * ∑ k ∈ Finset.range (J - N), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ A N * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (hA_nonneg N)
    _ = 2 * Kc * Hc ^ N * (N.factorial : ℝ) * ‖z‖ ^ N := by rw [hA]; ring

/-- Splitting a rectangular sum over `[0, J_Q) × [0, J_q)` minus the square `[0, N)²`. -/
private lemma doubleTail_sum_split (f : ℕ → ℕ → ℂ) {JQ Jq N : ℕ} (hNQ : N ≤ JQ)
    (hNq : N ≤ Jq) :
    (∑ r ∈ Finset.range JQ, ∑ q ∈ Finset.range Jq, f r q) -
        (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, f r q) =
      (∑ r ∈ Finset.Ico N JQ, ∑ q ∈ Finset.range Jq, f r q) +
        ∑ r ∈ Finset.range N, ∑ q ∈ Finset.Ico N Jq, f r q := by
  have hq : ∀ r, ∑ q ∈ Finset.range Jq, f r q =
      ∑ q ∈ Finset.range N, f r q + ∑ q ∈ Finset.Ico N Jq, f r q :=
    fun r => (Finset.sum_range_add_sum_Ico (f r) hNq).symm
  have hr1 : ∑ r ∈ Finset.range JQ, ∑ q ∈ Finset.range Jq, f r q =
      ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range Jq, f r q +
        ∑ r ∈ Finset.Ico N JQ, ∑ q ∈ Finset.range Jq, f r q :=
    (Finset.sum_range_add_sum_Ico (fun r => ∑ q ∈ Finset.range Jq, f r q) hNQ).symm
  have hr2 : ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range Jq, f r q =
      ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, f r q +
        ∑ r ∈ Finset.range N, ∑ q ∈ Finset.Ico N Jq, f r q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ => hq r)
  rw [hr1, hr2]
  ring

/-- For `x` with `|16 x - p| ≤ 4`: `e^{-x} ≤ 2 / binAnchor p`. -/
private lemma doubleTail_exp_neg_le {x : ℝ} {p : ℤ} (h : |16 * x - p| ≤ 4) :
    Real.exp (-x) ≤ 2 / binAnchor p := by
  have h1 : (p : ℝ) / 16 - x ≤ 1 / 2 := by
    have := (abs_le.mp h).1
    linarith
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    convert Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1 <;> norm_num
  have hkey : Real.exp (-x) = Real.exp ((p : ℝ) / 16 - x) / binAnchor p := by
    unfold binAnchor
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hkey]
  exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr h1).trans hhalf) (binAnchor_pos p).le

/-- The inverse of `1 + θ` has norm at most `32/29` when `‖θ‖ ≤ 3/32`. -/
private lemma doubleTail_norm_inv_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have h := norm_sub_le (1 + θ) θ
  rw [add_sub_cancel_right] at h
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hpos : 29 / 32 ≤ ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc (‖1 + θ‖)⁻¹ = 1 / ‖1 + θ‖ := (one_div _).symm
    _ ≤ 1 / (29 / 32) := one_div_le_one_div_of_le (by norm_num) hpos
    _ = 32 / 29 := by norm_num

/-- The first inverse clock is bounded by its denominator-power slot. -/
private lemma doubleTail_norm_invClockQ_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G y‖ ≤ 3 / 32) :
    ‖invClockQ hmodel X G y‖ ≤ 32 / 29 * ‖y.1 (slotHQ m) ^ X.denominator‖ := by
  unfold invClockQ
  rw [norm_mul]
  have h1 := doubleTail_norm_inv_one_add_le hθ
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (y.1 (slotHQ m) ^ X.denominator))
  linarith

/-- The second inverse clock is bounded by its denominator-power slot. -/
private lemma doubleTail_norm_invClockInner_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaInner G y‖ ≤ 3 / 32) :
    ‖invClockInner X G y‖ ≤ 32 / 29 * ‖y.1 (slotHq m) ^ X.denominator‖ := by
  unfold invClockInner
  rw [norm_mul]
  have h1 := doubleTail_norm_inv_one_add_le hθ
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (y.1 (slotHq m) ^ X.denominator))
  linarith

/-- The modulus of `exp(z) ^ d` is `exp (-Re(L))` when `z = -(1/d) L`. -/
private lemma doubleTail_norm_slot_pow (d : ℕ) (hd : 0 < d) (L : ℂ) :
    ‖Complex.exp (-(1 / (d : ℂ)) * L) ^ d‖ = Real.exp (-L.re) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmul : (d : ℂ) * (-(1 / (d : ℂ)) * L) = -L := by
    field_simp
  rw [← Complex.exp_nat_mul, hmul, Complex.norm_exp, Complex.neg_re]

/-- Combined estimate for the doubly binned formal tail, with all sums and constants explicit. -/
private lemma doubleTail_core {G0 Ci Cs M Qb s t : ℝ} {JQ Jq N : ℕ}
    (c : ℕ → ℕ → ℂ) (iQ iq L : ℂ)
    (hG0 : 0 < G0) (hCi : 0 ≤ Ci) (hCs : 0 ≤ Cs) (hM : 0 ≤ M)
    (hc : ∀ r q, ‖c r q‖ ≤ Cs * (G0 ^ (r + q + 1) * (r.factorial : ℝ) * (q.factorial : ℝ)))
    (hI : ∀ r, ‖∑ q ∈ Finset.range Jq, c r q * iq ^ q‖ ≤ Ci * G0 ^ (r + 1) * (r.factorial : ℝ))
    (hL : ‖L‖ ≤ M) (hQu : ‖iQ‖ ≤ Qb) (hQe : ‖iQ‖ ≤ 32 / 29 * Real.exp (-s))
    (hqe : ‖iq‖ ≤ 32 / 29 * Real.exp (-t))
    (hsQ : G0 * (JQ : ℝ) * ‖iQ‖ ≤ 1 / 2) (hsq : G0 * (Jq : ℝ) * ‖iq‖ ≤ 1 / 2)
    (hNQ : N ≤ JQ) (hNq : N ≤ Jq) :
    ‖L * (∑ r ∈ Finset.range JQ, ∑ q ∈ Finset.range Jq, c r q * iQ ^ r * iq ^ q) -
        L * (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, c r q * iQ ^ r * iq ^ q)‖ ≤
      M * (2 * Ci * G0 ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N +
        ∑ r ∈ Finset.range N, Qb ^ r * (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N *
          (N.factorial : ℝ) * (32 / 29) ^ N)) * Real.exp (-((N : ℝ) * min s t)) := by
  set E := Real.exp (-((N : ℝ) * min s t)) with hE_def
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hEs : Real.exp (-((N : ℝ) * s)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left s t) (Nat.cast_nonneg N)))
  have hEt : Real.exp (-((N : ℝ) * t)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right s t) (Nat.cast_nonneg N)))
  have hpow : ∀ (x u : ℝ), 0 ≤ x → x ≤ 32 / 29 * Real.exp (-u) →
      x ^ N ≤ (32 / 29) ^ N * Real.exp (-((N : ℝ) * u)) := by
    intro x u hx hxle
    calc x ^ N ≤ (32 / 29 * Real.exp (-u)) ^ N := pow_le_pow_left₀ hx hxle N
      _ = (32 / 29) ^ N * Real.exp (-((N : ℝ) * u)) := by
        rw [mul_pow, ← Real.exp_nat_mul, show (N : ℝ) * -u = -((N : ℝ) * u) by ring]
  have hiQN : ‖iQ‖ ^ N ≤ (32 / 29) ^ N * E :=
    (hpow _ s (norm_nonneg _) hQe).trans (mul_le_mul_of_nonneg_left hEs (by positivity))
  have hiqN : ‖iq‖ ^ N ≤ (32 / 29) ^ N * E :=
    (hpow _ t (norm_nonneg _) hqe).trans (mul_le_mul_of_nonneg_left hEt (by positivity))
  -- outer tail: the terms with `N ≤ r < J_Q`
  have hA_tail : ‖∑ r ∈ Finset.Ico N JQ, (∑ q ∈ Finset.range Jq, c r q * iq ^ q) * iQ ^ r‖ ≤
      2 * (Ci * G0) * G0 ^ N * (N.factorial : ℝ) * ‖iQ‖ ^ N :=
    doubleTail_sum_Ico_le (Kc := Ci * G0) (Hc := G0) (mul_nonneg hCi hG0.le) hG0.le
      (fun r => ∑ q ∈ Finset.range Jq, c r q * iq ^ q)
      (fun r => by
        calc ‖∑ q ∈ Finset.range Jq, c r q * iq ^ q‖
            ≤ Ci * G0 ^ (r + 1) * (r.factorial : ℝ) := hI r
          _ = Ci * G0 * G0 ^ r * (r.factorial : ℝ) := by ring)
      iQ N JQ hsQ
  have hA_bd : ‖∑ r ∈ Finset.Ico N JQ, (∑ q ∈ Finset.range Jq, c r q * iq ^ q) * iQ ^ r‖ ≤
      2 * Ci * G0 ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N * E := by
    have h0 : 0 ≤ 2 * (Ci * G0) * G0 ^ N * (N.factorial : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCi hG0.le))
        (pow_nonneg hG0.le N)) (Nat.cast_nonneg _)
    calc _ ≤ 2 * (Ci * G0) * G0 ^ N * (N.factorial : ℝ) * ‖iQ‖ ^ N := hA_tail
      _ ≤ 2 * (Ci * G0) * G0 ^ N * (N.factorial : ℝ) * ((32 / 29) ^ N * E) :=
          mul_le_mul_of_nonneg_left hiQN h0
      _ = 2 * Ci * G0 ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N * E := by ring
  -- inner tail: for each `r < N`, the terms with `N ≤ q < J_q`
  have hB_term : ∀ r ∈ Finset.range N,
      ‖(∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q) * iQ ^ r‖ ≤
        Qb ^ r * (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N *
          (N.factorial : ℝ) * (32 / 29) ^ N) * E := by
    intro r _
    have hK0 : 0 ≤ Cs * G0 ^ (r + 1) * (r.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hCs (pow_nonneg hG0.le _)) (Nat.cast_nonneg _)
    have hbnn : 0 ≤ 2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N * (N.factorial : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg hG0.le N))
        (Nat.cast_nonneg _)
    have hT : ‖∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q‖ ≤
        2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N * (N.factorial : ℝ) * ‖iq‖ ^ N :=
      doubleTail_sum_Ico_le (Kc := Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) (Hc := G0) hK0
        hG0.le (fun q => c r q) (fun q => by
          calc ‖c r q‖ ≤ Cs * (G0 ^ (r + q + 1) * (r.factorial : ℝ) * (q.factorial : ℝ)) :=
                hc r q
            _ = Cs * G0 ^ (r + 1) * (r.factorial : ℝ) * G0 ^ q * (q.factorial : ℝ) := by ring)
        iq N Jq hsq
    have hT2 : ‖∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q‖ ≤
        2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N * (N.factorial : ℝ) *
          ((32 / 29) ^ N * E) :=
      hT.trans (mul_le_mul_of_nonneg_left hiqN hbnn)
    have hpowQ : ‖iQ‖ ^ r ≤ Qb ^ r := pow_le_pow_left₀ (norm_nonneg _) hQu r
    rw [norm_mul, norm_pow]
    calc ‖∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q‖ * ‖iQ‖ ^ r
        ≤ (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N * (N.factorial : ℝ) *
            ((32 / 29) ^ N * E)) * Qb ^ r :=
          mul_le_mul hT2 hpowQ (pow_nonneg (norm_nonneg _) r)
            (mul_nonneg hbnn (mul_nonneg (by positivity) hE0))
      _ = Qb ^ r * (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N *
            (N.factorial : ℝ) * (32 / 29) ^ N) * E := by ring
  have hB_bd : ‖∑ r ∈ Finset.range N, (∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q) * iQ ^ r‖ ≤
      (∑ r ∈ Finset.range N, Qb ^ r * (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N *
        (N.factorial : ℝ) * (32 / 29) ^ N)) * E := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hB_term)
  -- rewrite the difference into the two tails
  have hsplit : (∑ r ∈ Finset.range JQ, ∑ q ∈ Finset.range Jq, c r q * iQ ^ r * iq ^ q) -
        (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, c r q * iQ ^ r * iq ^ q) =
      (∑ r ∈ Finset.Ico N JQ, ∑ q ∈ Finset.range Jq, c r q * iQ ^ r * iq ^ q) +
        ∑ r ∈ Finset.range N, ∑ q ∈ Finset.Ico N Jq, c r q * iQ ^ r * iq ^ q :=
    doubleTail_sum_split (fun r q => c r q * iQ ^ r * iq ^ q) hNQ hNq
  have hA_eq : ∑ r ∈ Finset.Ico N JQ, ∑ q ∈ Finset.range Jq, c r q * iQ ^ r * iq ^ q =
      ∑ r ∈ Finset.Ico N JQ, (∑ q ∈ Finset.range Jq, c r q * iq ^ q) * iQ ^ r :=
    Finset.sum_congr rfl (fun r _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun q _ => by ring))
  have hB_eq : ∑ r ∈ Finset.range N, ∑ q ∈ Finset.Ico N Jq, c r q * iQ ^ r * iq ^ q =
      ∑ r ∈ Finset.range N, (∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q) * iQ ^ r :=
    Finset.sum_congr rfl (fun r _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun q _ => by ring))
  rw [← mul_sub, hsplit, hA_eq, hB_eq, norm_mul]
  set A := ∑ r ∈ Finset.Ico N JQ, (∑ q ∈ Finset.range Jq, c r q * iq ^ q) * iQ ^ r with hAdef
  set B := ∑ r ∈ Finset.range N, (∑ q ∈ Finset.Ico N Jq, c r q * iq ^ q) * iQ ^ r with hBdef
  set αc := 2 * Ci * G0 ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N with hαdef
  set βc := ∑ r ∈ Finset.range N, Qb ^ r * (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N *
    (N.factorial : ℝ) * (32 / 29) ^ N) with hβdef
  have h1 : ‖L‖ * ‖A + B‖ ≤ M * ‖A + B‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have h2 : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
  have h3 : M * ‖A + B‖ ≤ M * (‖A‖ + ‖B‖) := mul_le_mul_of_nonneg_left h2 hM
  have h4 : ‖A‖ + ‖B‖ ≤ (αc + βc) * E := by
    calc ‖A‖ + ‖B‖ ≤ αc * E + βc * E := add_le_add hA_bd hB_bd
      _ = (αc + βc) * E := by ring
  have h5 : M * (‖A‖ + ‖B‖) ≤ M * ((αc + βc) * E) := mul_le_mul_of_nonneg_left h4 hM
  calc ‖L‖ * ‖A + B‖ ≤ M * ‖A + B‖ := h1
    _ ≤ M * (‖A‖ + ‖B‖) := h3
    _ ≤ M * ((αc + βc) * E) := h5
    _ = M * (αc + βc) * E := by ring

/-- The difference between the doubly binned formal kernel of bins `p, p'` and the formal kernel of common order `N`
is at most `C e^{-N min (Re outerLeadLog y) (Re innerLeadLog y)}` on the points of the middle room of norm at most `Y`
whose inverse slots `h_Q, h_q` are the actual arguments at an input `y` with both windows of `4`, when
`N ≤ binOrderOuter p` and `N ≤ binOrderInner p'`.

Proof sketch: the difference is `largePrefactorUnit · (Σ_{N ≤ jQ < J_Q} Σ_{jq < J_q} + Σ_{jQ < N} Σ_{N ≤ jq < J_q})` of
`chargeSeries (formal jQ jq) ζ · invQ^jQ · invq^jq` (`additivePrefix_doubleFormalKernel`,
`Pending/PrefixWeightedScale.lean:1346`; `additiveFormalInner`, `PrefixBallDefs.lean:76`; split
`range J_Q ×ˢ range J_q` minus `range N ×ˢ range N`). With `y'_{hQ} = exp (-(1/d) outerLeadLog y)` and `y'_{hq} = exp (-(1/d) innerLeadLog y)`
(`additiveGeom_argument_formulas`, `Pending/PrefixLeadJets/GeomArguments.lean:118`) and `‖(1 + Θ)⁻¹‖ ≤ 32/29` on the
middle room, `‖invQ‖ ≤ (32/29) e^{-Re outerLeadLog y} ≤ 4 / binAnchor p` and `‖invq‖ ≤ (32/29) e^{-Re innerLeadLog y}
≤ 4 / binAnchor p'` (windows of `4`); also `‖invQ‖, ‖invq‖ ≤ (32/29) Y^d`. By `X.formal_bound` (`ChargeData.lean:236`)
the coefficients are `≤ Cs G^{jQ+jq+1} jQ! jq!`; the caps `G propOuter ≤ 1/8` (as `PrefixWeightedScale.lean:2449–2476`)
and `G propInner ≤ 1/8` (as `FrozenInnerFormalBound.lean:44`) give `G J_Q ‖invQ‖ ≤ 1/2`, `G J_q ‖invq‖ ≤ 1/2`.
The optimal inner sum at fixed `jQ` is `≤ C G^{jQ+1} jQ!` (`exists_frozenInnerFormalSum_bound`,
`PrefixColumnStructure/FrozenInnerFormalBound.lean:24`); a tail from `N` of an optimal sum with ratio `≤ 1/2` is at most
twice its first term (as `norm_sum_Ico_gevrey_le`, `Pending/PrefixLeadJets/GevreyTail.lean:48`). The first part is at most
`2 C G^{N+1} N! ‖invQ‖^N`, the second at most `Σ_{jQ<N} 2 Cs G^{jQ+N+1} jQ! N! ((32/29) Y^d)^{jQ} ‖invq‖^N`; with the
two exponential bounds of `‖invQ‖`, `‖invq‖` and `exists_largePrefactorUnit_bound`
(`PrefixColumnStructure/LargePrefactorUnitBound.lean:23`). Source: `06-additive.tex:1400–1434`. -/
theorem additivePrefix_doubleFormalTail_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp : ℕ) (Y : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ComplexSpace (n + k)) (p p' : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
      |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 → |16 * (innerLeadLog G r₀ y).re - p'| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y →
      y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y →
      N ≤ binOrderOuter X G word sign n' p → N ≤ binOrderInner X word sign n' p' →
      ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p' (y'.1, (0, y'.2)) -
          additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp N (y'.1, (0, y'.2))‖ ≤
        C * Real.exp (-((N : ℝ) * min (outerLeadLog hmodel G y).re (innerLeadLog G r₀ y).re)) := by
  classical
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Ci, hCi, hinner⟩ := exists_frozenInnerFormalSum_bound X word sign n' π hπ
  obtain ⟨Cs, hCs, hcs⟩ := exists_chargeSeries_norm_bound 5
  have hspec := (X.formal_bound word sign n' π).choose_spec
  set G0 := (X.formal_bound word sign n' π).choose with hG0def
  have hG0 : 0 < G0 := hspec.1
  have hG0bound := hspec.2
  have hMpos : 0 < max 1 G0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hGM : G0 ≤ max 1 G0 := le_max_right _ _
  have hCi0 : 0 ≤ Ci := by linarith
  have hCs0 : 0 ≤ Cs := by linarith
  -- the caps `G0 * propOuter ≤ 1/8` and `G0 * propInner ≤ 1/8` follow from `π ∈ prefactors`
  have hpropO_le : propOuter X G word sign n' ≤ 1 / (8 * max 1 G0) := by
    unfold propOuter
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem : 1 / (8 * max 1 G0) ∈ (X.prefactors word sign n').image
        (fun π' => 1 / (8 * max 1 (X.formal_bound word sign n' π').choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
  have hcapO : G0 * propOuter X G word sign n' ≤ 1 / 8 := by
    calc G0 * propOuter X G word sign n' ≤ G0 * (1 / (8 * max 1 G0)) :=
          mul_le_mul_of_nonneg_left hpropO_le hG0.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
          linarith
  have hpropI_le : propInner X word sign n' ≤ 1 / (8 * max 1 G0) := by
    unfold propInner
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem : min (X.inner_formal word sign n' π).choose_spec.choose (1 / (8 * max 1 G0)) ∈
        (X.prefactors word sign n').image fun π' =>
          min (X.inner_formal word sign n' π').choose_spec.choose
            (1 / (8 * max 1 (X.formal_bound word sign n' π').choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact ((Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)).trans (min_le_right _ _)
  have hpropI_nonneg : 0 ≤ propInner X word sign n' := by
    unfold propInner
    dsimp only
    refine le_min (by norm_num) ?_
    rw [Finset.le_fold_min]
    refine ⟨by norm_num, ?_⟩
    intro t ht
    obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp ht
    have hprop₀ : 0 ≤ (X.inner_formal word sign n' π').choose_spec.choose :=
      (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1.le
    have hden : 0 ≤ 8 * max (1 : ℝ) (X.formal_bound word sign n' π').choose :=
      (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))).le
    exact le_min hprop₀ (div_nonneg (by norm_num) hden)
  have hcapI : G0 * propInner X word sign n' ≤ 1 / 8 := by
    calc G0 * propInner X word sign n' ≤ G0 * (1 / (8 * max 1 G0)) :=
          mul_le_mul_of_nonneg_left hpropI_le hG0.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
          linarith
  have hJQ_le : ∀ p : ℤ, (binOrderOuter X G word sign n' p : ℝ) ≤
      3 / 4 * propOuter X G word sign n' * binAnchor p := by
    intro p
    unfold binOrderOuter
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le)
      (binAnchor_pos p).le)
  have hJq_le : ∀ p : ℤ, (binOrderInner X word sign n' p : ℝ) ≤
      3 / 4 * propInner X word sign n' * binAnchor p := by
    intro p
    unfold binOrderInner
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hpropI_nonneg) (binAnchor_pos p).le)
  have hwin : ∀ (x : ℝ) (p : ℤ), |16 * x - p| ≤ 4 →
      32 / 29 * Real.exp (-x) ≤ 4 / binAnchor p := by
    intro x p hx
    have hbA := binAnchor_pos p
    calc 32 / 29 * Real.exp (-x) ≤ 32 / 29 * (2 / binAnchor p) :=
          mul_le_mul_of_nonneg_left (doubleTail_exp_neg_le hx) (by norm_num)
      _ = 64 / 29 / binAnchor p := by ring
      _ ≤ 4 / binAnchor p := div_le_div_of_nonneg_right (by norm_num) hbA.le
  have hQb0 : 0 ≤ 32 / 29 * (1 + |Y|) ^ X.denominator := by positivity
  have hC0 : 0 ≤ M * (2 * Ci * G0 ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N +
      ∑ r ∈ Finset.range N, (32 / 29 * (1 + |Y|) ^ X.denominator) ^ r *
        (2 * (Cs * G0 ^ (r + 1) * (r.factorial : ℝ)) * G0 ^ N * (N.factorial : ℝ) *
          (32 / 29) ^ N)) := by
    refine mul_nonneg hM (add_nonneg ?_ (Finset.sum_nonneg fun r _ => ?_))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCi0)
        (pow_nonneg hG0.le _)) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
    · exact mul_nonneg (pow_nonneg hQb0 r)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg hCs0 (pow_nonneg hG0.le _)) (Nat.cast_nonneg _)))
          (pow_nonneg hG0.le _)) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _))
  refine ⟨_, hC0, ?_⟩
  intro y p p' y' hwO hwI hmid hYn hargQ hargq hNQ hNq
  have hmid' : y'.2 ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
      ‖additiveThetaQ hmodel G (y'.1, y'.2)‖ ≤ 3 / 32 ∧
      ‖additiveThetaInner G (y'.1, y'.2)‖ ≤ 3 / 32 ∧
      ‖additiveSmallArgs hmodel X G (y'.1, y'.2)‖ ≤ 3 / 4 * X.radius := hmid
  have hζn : ‖additiveSmallArgs hmodel X G (y'.1, y'.2)‖ ≤ X.radius := by
    linarith [hmid'.2.2.2, X.radius_positive]
  have hζi : ∀ i, ‖additiveSmallArgs hmodel X G (y'.1, y'.2) i‖ ≤ X.radius :=
    fun i => (norm_le_pi_norm _ i).trans hζn
  have hw : chartBoundedOrd G y'.2 ∈ X.room := by
    have hball : y'.2 ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid'.1
    exact (additiveGeomOrdDomain_subset_target X G hball).1.2
  -- the inverse slots are the arguments at `y`
  have hargQ' : y'.1 (slotHQ m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) :=
    hargQ.trans (additiveGeom_argument_formulas hmodel X G y).1
  have hargq' : y'.1 (slotHq m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) :=
    hargq.trans (((additiveGeom_argument_formulas hmodel X G y).2.2.2.2) r₀ hc).1
  have hiQ_pow : ‖y'.1 (slotHQ m) ^ X.denominator‖ = Real.exp (-(outerLeadLog hmodel G y).re) := by
    rw [hargQ']
    exact doubleTail_norm_slot_pow X.denominator X.denominator_pos _
  have hiq_pow : ‖y'.1 (slotHq m) ^ X.denominator‖ = Real.exp (-(innerLeadLog G r₀ y).re) := by
    rw [hargq']
    exact doubleTail_norm_slot_pow X.denominator X.denominator_pos _
  have hiQ_bd : ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤
      32 / 29 * Real.exp (-(outerLeadLog hmodel G y).re) := by
    have h : ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 32 / 29 * ‖y'.1 (slotHQ m) ^ X.denominator‖ :=
      doubleTail_norm_invClockQ_le hmodel X G (y'.1, y'.2) hmid'.2.1
    rw [hiQ_pow] at h
    exact h
  have hiq_bd : ‖invClockInner X G (y'.1, y'.2)‖ ≤
      32 / 29 * Real.exp (-(innerLeadLog G r₀ y).re) := by
    have h : ‖invClockInner X G (y'.1, y'.2)‖ ≤ 32 / 29 * ‖y'.1 (slotHq m) ^ X.denominator‖ :=
      doubleTail_norm_invClockInner_le X G (y'.1, y'.2) hmid'.2.2.1
    rw [hiq_pow] at h
    exact h
  have hiQ_uni : ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 32 / 29 * (1 + |Y|) ^ X.denominator := by
    have h : ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 32 / 29 * ‖y'.1 (slotHQ m) ^ X.denominator‖ :=
      doubleTail_norm_invClockQ_le hmodel X G (y'.1, y'.2) hmid'.2.1
    have hs : ‖y'.1 (slotHQ m)‖ ≤ 1 + |Y| := by
      have := norm_le_pi_norm y'.1 (slotHQ m)
      linarith [le_abs_self Y]
    rw [norm_pow] at h
    calc ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 32 / 29 * ‖y'.1 (slotHQ m)‖ ^ X.denominator := h
      _ ≤ 32 / 29 * (1 + |Y|) ^ X.denominator :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs _) (by norm_num)
  have hiQ_win : ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 4 / binAnchor p :=
    hiQ_bd.trans (hwin _ p hwO)
  have hiq_win : ‖invClockInner X G (y'.1, y'.2)‖ ≤ 4 / binAnchor p' :=
    hiq_bd.trans (hwin _ p' hwI)
  have hsQ_small : G0 * (binOrderOuter X G word sign n' p : ℝ) *
      ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 1 / 2 := by
    have hmul : ‖invClockQ hmodel X G (y'.1, y'.2)‖ * binAnchor p ≤ 4 :=
      (le_div_iff₀ (binAnchor_pos p)).mp hiQ_win
    calc G0 * (binOrderOuter X G word sign n' p : ℝ) * ‖invClockQ hmodel X G (y'.1, y'.2)‖
        ≤ G0 * (3 / 4 * propOuter X G word sign n' * binAnchor p) *
            ‖invClockQ hmodel X G (y'.1, y'.2)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJQ_le p) hG0.le) (norm_nonneg _)
      _ = 3 / 4 * (G0 * propOuter X G word sign n') *
            (‖invClockQ hmodel X G (y'.1, y'.2)‖ * binAnchor p) := by ring
      _ ≤ 3 / 4 * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcapO (by norm_num)) hmul
            (mul_nonneg (norm_nonneg _) (binAnchor_pos p).le) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hsq_small : G0 * (binOrderInner X word sign n' p' : ℝ) *
      ‖invClockInner X G (y'.1, y'.2)‖ ≤ 1 / 2 := by
    have hmul : ‖invClockInner X G (y'.1, y'.2)‖ * binAnchor p' ≤ 4 :=
      (le_div_iff₀ (binAnchor_pos p')).mp hiq_win
    calc G0 * (binOrderInner X word sign n' p' : ℝ) * ‖invClockInner X G (y'.1, y'.2)‖
        ≤ G0 * (3 / 4 * propInner X word sign n' * binAnchor p') *
            ‖invClockInner X G (y'.1, y'.2)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJq_le p') hG0.le) (norm_nonneg _)
      _ = 3 / 4 * (G0 * propInner X word sign n') *
            (‖invClockInner X G (y'.1, y'.2)‖ * binAnchor p') := by ring
      _ ≤ 3 / 4 * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcapI (by norm_num)) hmul
            (mul_nonneg (norm_nonneg _) (binAnchor_pos p').le) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  -- the chargeSeries coefficients and the inner sums
  have hc_bd : ∀ r q : ℕ,
      ‖chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
        (additiveSmallArgs hmodel X G (y'.1, y'.2))‖ ≤
        Cs * (G0 ^ (r + q + 1) * (r.factorial : ℝ) * (q.factorial : ℝ)) := by
    intro r q
    exact hcs X.radius (G0 ^ (r + q + 1) * (r.factorial : ℝ) * (q.factorial : ℝ))
      (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
      (additiveSmallArgs hmodel X G (y'.1, y'.2)) X.radius_positive
      (mul_nonneg (mul_nonneg (pow_nonneg hG0.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (fun κ => hG0bound r q κ _ hw) hζi
  have hI_bd : ∀ r : ℕ, ‖∑ q ∈ Finset.range (binOrderInner X word sign n' p'),
      chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
        (additiveSmallArgs hmodel X G (y'.1, y'.2)) * invClockInner X G (y'.1, y'.2) ^ q‖ ≤
      Ci * G0 ^ (r + 1) * (r.factorial : ℝ) :=
    fun r => hinner r p' _ _ _ hζn hw hiq_win
  have hL_bd : ‖largePrefactorUnit hmodel X G r₀ π uExp vExp (y'.1, y'.2)‖ ≤ M :=
    hU (y'.1, y'.2) hmid
  have hcore := doubleTail_core (G0 := G0) (Ci := Ci) (Cs := Cs) (M := M)
    (Qb := 32 / 29 * (1 + |Y|) ^ X.denominator) (s := (outerLeadLog hmodel G y).re)
    (t := (innerLeadLog G r₀ y).re) (JQ := binOrderOuter X G word sign n' p)
    (Jq := binOrderInner X word sign n' p') (N := N)
    (fun r q => chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
      (additiveSmallArgs hmodel X G (y'.1, y'.2)))
    (invClockQ hmodel X G (y'.1, y'.2)) (invClockInner X G (y'.1, y'.2))
    (largePrefactorUnit hmodel X G r₀ π uExp vExp (y'.1, y'.2))
    hG0 hCi0 hCs0 hM hc_bd hI_bd hL_bd hiQ_uni hiQ_bd hiq_bd hsQ_small hsq_small hNQ hNq
  unfold additivePrefix_doubleFormalKernel additiveFormalInner
  exact hcore

end Hilbert16.AdditiveA
