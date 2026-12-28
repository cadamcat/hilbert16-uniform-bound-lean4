import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # Products of atomic quantities -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveWideClockRoom chargeArguments chargePower
  chargePrefactor norm_chargePower_eq norm_complex_log_le SlowChargeInnerLink)
open scoped BigOperators

/-- `exp(-c x) ≤ 1` for `c, x ≥ 0`. -/
private theorem atomSpanMul_exp_le_one {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    Real.exp (-(c * x)) ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- For `c > 0` the quantity `C exp(-c x)` is eventually at most any positive `ε`. -/
private theorem atomSpanMul_exp_small {c C ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x : ℝ, T ≤ x → C * Real.exp (-(c * x)) ≤ ε := by
  by_cases h : C ≤ ε
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have hexp : Real.exp (-(c * x)) ≤ 1 := atomSpanMul_exp_le_one hc.le hx
    have hmul : C * Real.exp (-(c * x)) ≤ C := mul_le_of_le_one_right hC hexp
    linarith
  · have hlt : ε < C := lt_of_not_ge h
    have hC0 : 0 < C := lt_trans hε hlt
    have hratio : 1 ≤ C / ε := (one_le_div hε).mpr hlt.le
    refine ⟨Real.log (C / ε) / c, div_nonneg (Real.log_nonneg hratio) hc.le, fun x hx => ?_⟩
    have hclog : Real.log (C / ε) ≤ c * x := by
      have hmul : Real.log (C / ε) ≤ x * c := (div_le_iff₀ hc).mp hx
      linarith
    have hexple : Real.exp (-(c * x)) ≤ ε / C := by
      rw [Real.exp_neg]
      calc (Real.exp (c * x))⁻¹ ≤ (Real.exp (Real.log (C / ε)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hclog)
        _ = (C / ε)⁻¹ := by rw [Real.exp_log (div_pos hC0 hε)]
        _ = ε / C := by rw [inv_div]
    calc C * Real.exp (-(c * x)) ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hexple hC0.le
      _ = ε := by field_simp [hC0.ne']

/-- `(1 + x) exp(-b x) ≤ (1 + 2/b) exp(-(b/2) x)` for `b > 0` and `x ≥ 0`. -/
private theorem atomSpanMul_one_add_mul_exp_le {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-(b * x)) ≤ (1 + 2 / b) * Real.exp (-((b / 2) * x)) := by
  have hexp : 1 + b * x / 2 ≤ Real.exp (b * x / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (b * x / 2)
  have hcancel : b * x / 2 * (2 / b) = x := by field_simp [hb.ne']
  have hxlin : 1 + x ≤ (1 + b * x / 2) * (1 + 2 / b) := by
    set u : ℝ := b * x / 2
    set v : ℝ := 2 / b
    have hmul : (1 + u) * (1 + v) = 1 + u + v + u * v := by ring
    rw [hmul, show u * v = x from hcancel]
    linarith [show 0 ≤ u by positivity, show 0 ≤ v by positivity]
  have hsplit : Real.exp (-(b * x)) = Real.exp (-(b * x / 2)) * Real.exp (-(b * x / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmain : (1 + x) * Real.exp (-(b * x / 2)) ≤ 1 + 2 / b := by
    have hstep : (1 + b * x / 2) * Real.exp (-(b * x / 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hexp
    calc (1 + x) * Real.exp (-(b * x / 2))
        ≤ ((1 + b * x / 2) * (1 + 2 / b)) * Real.exp (-(b * x / 2)) :=
          mul_le_mul_of_nonneg_right hxlin (Real.exp_pos _).le
      _ = (1 + 2 / b) * ((1 + b * x / 2) * Real.exp (-(b * x / 2))) := by ring
      _ ≤ (1 + 2 / b) * 1 := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 1 + 2 / b := by ring
  calc (1 + x) * Real.exp (-(b * x))
      = (1 + x) * (Real.exp (-(b * x / 2)) * Real.exp (-(b * x / 2))) := by rw [hsplit]
    _ = ((1 + x) * Real.exp (-(b * x / 2))) * Real.exp (-(b * x / 2)) := by ring
    _ ≤ (1 + 2 / b) * Real.exp (-(b * x / 2)) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ = (1 + 2 / b) * Real.exp (-((b / 2) * x)) := by
        congr 1
        congr 1
        ring

/-- A polynomial factor is absorbed by halving the exponential decay, once for each degree. -/
private theorem atomSpanMul_pow_mul_exp_le {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ M * Real.exp (-(b * x)) ≤ K * Real.exp (-((b / 2 ^ M) * x)) := by
  induction M with
  | zero =>
      refine ⟨1, one_pos, fun x _ => ?_⟩
      simp
  | succ M ih =>
      obtain ⟨K, hK, hKe⟩ := ih
      have hbM : 0 < b / 2 ^ M := by positivity
      refine ⟨K * (1 + 2 / (b / 2 ^ M)), by positivity, fun x hx => ?_⟩
      have hrec := hKe x hx
      have hone := atomSpanMul_one_add_mul_exp_le hbM hx
      have hexp_eq : (b / 2 ^ M) / 2 = b / 2 ^ (M + 1) := by rw [div_div, pow_succ']; ring
      calc (1 + x) ^ (M + 1) * Real.exp (-(b * x))
          = (1 + x) * ((1 + x) ^ M * Real.exp (-(b * x))) := by ring
        _ ≤ (1 + x) * (K * Real.exp (-((b / 2 ^ M) * x))) :=
            mul_le_mul_of_nonneg_left hrec (by linarith)
        _ = K * ((1 + x) * Real.exp (-((b / 2 ^ M) * x))) := by ring
        _ ≤ K * ((1 + 2 / (b / 2 ^ M)) * Real.exp (-(((b / 2 ^ M) / 2) * x))) :=
            mul_le_mul_of_nonneg_left hone hK.le
        _ = (K * (1 + 2 / (b / 2 ^ M))) * Real.exp (-((b / 2 ^ (M + 1)) * x)) := by
            rw [hexp_eq]; ring

/-- `‖z^{j/d}‖ ≤ (1 + ‖z‖)^{|j|}` for `‖z‖ ≥ 1`. -/
private theorem atomSpanMul_norm_chargePower_le (d : ℕ) (hd : 0 < d) (j : ℤ) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖chargePower d j z‖ ≤ (1 + ‖z‖) ^ j.natAbs := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
  rw [norm_chargePower_eq d j hz0]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd
  have hexp : (j : ℝ) / (d : ℝ) ≤ (j.natAbs : ℝ) := by
    by_cases hj : 0 ≤ j
    · have hz' : (j.natAbs : ℤ) = j := by
        rw [Int.natCast_natAbs, abs_of_nonneg hj]
      have hje : (j : ℝ) = (j.natAbs : ℝ) := by
        rw [← hz']
        simp
      rw [hje]
      exact div_le_self (Nat.cast_nonneg _) hd1
    · have hjlt : j < 0 := lt_of_not_ge hj
      have hjneg : (j : ℝ) < 0 := by exact_mod_cast hjlt
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      exact (div_neg_of_neg_of_pos hjneg hdpos).le.trans (Nat.cast_nonneg _)
  have h1 := Real.rpow_le_rpow_of_exponent_le hz hexp
  rw [Real.rpow_natCast] at h1
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)

/-- `‖log z‖ ≤ (1 + π) (1 + ‖z‖)` for `‖z‖ ≥ 1`. -/
private theorem atomSpanMul_norm_log_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ (1 + Real.pi) * (1 + ‖z‖) := by
  have hlog := norm_complex_log_le (z := z)
  have hln : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz
  rw [abs_of_nonneg hln] at hlog
  have hlog_le : Real.log ‖z‖ ≤ ‖z‖ := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hz)]
  calc ‖Complex.log z‖ ≤ Real.log ‖z‖ + Real.pi := hlog
    _ ≤ ‖z‖ + Real.pi := by linarith
    _ ≤ (1 + ‖z‖) + Real.pi * (1 + ‖z‖) := by nlinarith [norm_nonneg z, Real.pi_pos]
    _ = (1 + Real.pi) * (1 + ‖z‖) := by ring

/-- The explicit prefactor is at most a constant times a power of `1 + ‖Q‖` when `1 ≤ ‖q‖ ≤ ‖Q‖`. -/
private theorem atomSpanMul_prefactor_poly (d : ℕ) (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q Q : ℂ, 1 ≤ ‖q‖ → ‖q‖ ≤ ‖Q‖ →
      ‖chargePrefactor d π q Q‖ ≤
        C * (1 + ‖Q‖) ^ (π.1.natAbs + π.2.1.natAbs + π.2.2.1 + π.2.2.2) := by
  set e : ℕ := π.2.2.1
  set f : ℕ := π.2.2.2
  refine ⟨(1 + Real.pi) ^ (e + f), pow_nonneg (by linarith [Real.pi_pos]) _, fun q Q hq hqQ => ?_⟩
  have hcpq := atomSpanMul_norm_chargePower_le d hd π.1 hq
  have hcpQ := atomSpanMul_norm_chargePower_le d hd π.2.1 (le_trans hq hqQ)
  have hlq := atomSpanMul_norm_log_le hq
  have hlQ := atomSpanMul_norm_log_le (le_trans hq hqQ)
  have hq1 : 1 + ‖q‖ ≤ 1 + ‖Q‖ := by linarith
  have hbase : 0 ≤ 1 + ‖q‖ := by linarith
  have hbaseQ : 0 ≤ 1 + ‖Q‖ := by linarith
  have hπ : 0 ≤ 1 + Real.pi := by linarith [Real.pi_pos]
  have h1 : ‖chargePower d π.1 q‖ ≤ (1 + ‖Q‖) ^ π.1.natAbs :=
    hcpq.trans (pow_le_pow_left₀ hbase hq1 _)
  have h2 : ‖chargePower d π.2.1 Q‖ ≤ (1 + ‖Q‖) ^ π.2.1.natAbs := hcpQ
  have h3 : ‖Complex.log q‖ ^ e ≤ (1 + Real.pi) ^ e * (1 + ‖Q‖) ^ e := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hlq e
    rw [mul_pow] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hq1 e) (pow_nonneg hπ _))
  have h4 : ‖Complex.log Q‖ ^ f ≤ (1 + Real.pi) ^ f * (1 + ‖Q‖) ^ f := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hlQ f
    rwa [mul_pow] at hpow
  have hpowQ : (1 + ‖Q‖) ^ π.1.natAbs * (1 + ‖Q‖) ^ π.2.1.natAbs * (1 + ‖Q‖) ^ e *
      (1 + ‖Q‖) ^ f = (1 + ‖Q‖) ^ (π.1.natAbs + π.2.1.natAbs + e + f) := by
    simp only [← pow_add]
  unfold chargePrefactor
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖chargePower d π.1 q‖ * ‖chargePower d π.2.1 Q‖ * ‖Complex.log q‖ ^ e * ‖Complex.log Q‖ ^ f
      ≤ (1 + ‖Q‖) ^ π.1.natAbs * (1 + ‖Q‖) ^ π.2.1.natAbs *
          ((1 + Real.pi) ^ e * (1 + ‖Q‖) ^ e) * ((1 + Real.pi) ^ f * (1 + ‖Q‖) ^ f) := by
        gcongr
    _ = (1 + Real.pi) ^ (e + f) * (1 + ‖Q‖) ^ (π.1.natAbs + π.2.1.natAbs + e + f) := by
        calc (1 + ‖Q‖) ^ π.1.natAbs * (1 + ‖Q‖) ^ π.2.1.natAbs *
              ((1 + Real.pi) ^ e * (1 + ‖Q‖) ^ e) * ((1 + Real.pi) ^ f * (1 + ‖Q‖) ^ f)
            = (1 + Real.pi) ^ e * (1 + Real.pi) ^ f *
                ((1 + ‖Q‖) ^ π.1.natAbs * (1 + ‖Q‖) ^ π.2.1.natAbs *
                  (1 + ‖Q‖) ^ e * (1 + ‖Q‖) ^ f) := by ring
          _ = (1 + Real.pi) ^ (e + f) *
                ((1 + ‖Q‖) ^ π.1.natAbs * (1 + ‖Q‖) ^ π.2.1.natAbs *
                  (1 + ‖Q‖) ^ e * (1 + ‖Q‖) ^ f) := by rw [← pow_add]
          _ = (1 + Real.pi) ^ (e + f) * (1 + ‖Q‖) ^ (π.1.natAbs + π.2.1.natAbs + e + f) := by
              rw [hpowQ]

/-- `g^{j+1} (‖Q‖ / (2g))^j / ‖Q‖^j = g / 2^j`. -/
private theorem atomSpanMul_coeff_id {g qn : ℝ} (hg : g ≠ 0) (hq : qn ≠ 0) (j : ℕ) :
    g ^ (j + 1) * (qn / (2 * g)) ^ j * (qn ^ j)⁻¹ = g * ((1 : ℝ) / 2) ^ j := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  calc g ^ (j + 1) * (qn / (2 * g)) ^ j * (qn ^ j)⁻¹
      = g ^ (j + 1) * (qn ^ j / (2 * g) ^ j) * (qn ^ j)⁻¹ := by rw [div_pow]
    _ = g ^ (j + 1) * (qn ^ j * ((2 * g) ^ j)⁻¹) * (qn ^ j)⁻¹ := by rw [div_eq_mul_inv]
    _ = g ^ (j + 1) * ((2 * g) ^ j)⁻¹ * (qn ^ j * (qn ^ j)⁻¹) := by ring
    _ = g ^ (j + 1) * ((2 * g) ^ j)⁻¹ := by rw [mul_inv_cancel₀ (pow_ne_zero j hq), mul_one]
    _ = g ^ (j + 1) * ((2 : ℝ) ^ j * g ^ j)⁻¹ := by rw [mul_pow]
    _ = g ^ (j + 1) * (((2 : ℝ) ^ j)⁻¹ * (g ^ j)⁻¹) := by rw [mul_inv]
    _ = g ^ (j + 1) * (g ^ j)⁻¹ * ((2 : ℝ) ^ j)⁻¹ := by ring
    _ = g * ((2 : ℝ) ^ j)⁻¹ := by
        calc g ^ (j + 1) * (g ^ j)⁻¹ * ((2 : ℝ) ^ j)⁻¹
            = (g * g ^ j) * ((g ^ j)⁻¹ * ((2 : ℝ) ^ j)⁻¹) := by
                rw [pow_succ']; ring
          _ = g * (g ^ j * (g ^ j)⁻¹) * ((2 : ℝ) ^ j)⁻¹ := by ring
          _ = g * ((2 : ℝ) ^ j)⁻¹ := by
              rw [mul_inv_cancel₀ (pow_ne_zero j hg)]; ring
    _ = g * ((1 : ℝ) / 2) ^ j := by rw [← inv_pow, inv_eq_one_div]

/-- A truncated outer series of order `J ≤ ‖Q‖ / (2 g)` is at most `2 g`. -/
private theorem atomSpanMul_trunc_le {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (u : ComplexSpace m) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r)) (hw : w ∈ room)
    (hu : u ∈ Metric.ball O.center O.radius) (J : ℕ) {Q : ℂ}
    (hJ : (J : ℝ) ≤ ‖Q‖ / (2 * O.gevrey)) :
    ‖∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j‖ ≤ 2 * O.gevrey := by
  have hg : 1 ≤ O.gevrey := O.one_le_gevrey
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  · have hden : 0 < 2 * O.gevrey := by positivity
    have hQpos : 0 < ‖Q‖ := by
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hJpos
      have hdiv : (1 : ℝ) ≤ ‖Q‖ / (2 * O.gevrey) := le_trans hJ1 hJ
      rw [le_div_iff₀ hden] at hdiv
      linarith
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range J,
        ‖O.outer j q ζ w u * Q⁻¹ ^ j‖ ≤ O.gevrey * ((1 : ℝ) / 2) ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [norm_mul, norm_pow, norm_inv, inv_pow]
      have houter := O.outer_bound j q ζ w u hq hζ hw hu
      have hfact : (j.factorial : ℝ) ≤ (‖Q‖ / (2 * O.gevrey)) ^ j := by
        have hjJ : j ≤ J := Nat.le_of_lt hj
        have hnat : j.factorial ≤ J ^ j :=
          (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hjJ j)
        have hreal : (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by exact_mod_cast hnat
        exact hreal.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ j)
      calc ‖O.outer j q ζ w u‖ * (‖Q‖ ^ j)⁻¹
          ≤ (O.gevrey ^ (j + 1) * (j.factorial : ℝ)) * (‖Q‖ ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right houter (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
        _ ≤ (O.gevrey ^ (j + 1) * (‖Q‖ / (2 * O.gevrey)) ^ j) * (‖Q‖ ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfact (pow_nonneg (by linarith) _))
              (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
        _ = O.gevrey * ((1 : ℝ) / 2) ^ j :=
            atomSpanMul_coeff_id (by linarith) hQpos.ne' j
    calc ∑ j ∈ Finset.range J, ‖O.outer j q ζ w u * Q⁻¹ ^ j‖
        ≤ ∑ j ∈ Finset.range J, O.gevrey * ((1 : ℝ) / 2) ^ j := Finset.sum_le_sum hterm
      _ = O.gevrey * ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j := by rw [Finset.mul_sum]
      _ ≤ O.gevrey * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by linarith)
      _ = 2 * O.gevrey := by ring

/-- The interval `(z/2, z]` contains an integer once `z > 2`. -/
private theorem atomSpanMul_exists_trunc {z : ℝ} (hz : 2 < z) :
    ∃ J : ℕ, z ≤ 2 * (J : ℝ) ∧ (J : ℝ) ≤ z := by
  have hz0 : 0 ≤ z := by linarith
  refine ⟨Nat.floor z, ?_, Nat.floor_le hz0⟩
  have hfloor : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z
  have hlt : z - 1 < (Nat.floor z : ℝ) := by linarith
  have hhalf : z / 2 < z - 1 := by linarith
  have hJ : z / 2 < (Nat.floor z : ℝ) := lt_trans hhalf hlt
  have hmul : z < 2 * (Nat.floor z : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hJ
  exact le_of_lt hmul

/-- On the wide clock room both clocks are nonzero, `1 ≤ ‖q‖ ≤ ‖Q‖`, and the charge arguments lie in
`ball 0 (2 r)` with the anchor cap. -/
private theorem atomSpanMul_wide {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) {upper : Bool} {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper) {R : ℝ} (hR : R ≤ 4 * 2 * ‖Q‖) :
    q ≠ 0 ∧ Q ≠ 0 ∧ 1 ≤ ‖q‖ ∧ ‖q‖ ≤ ‖Q‖ ∧ 0 < ‖Q‖ ∧ q ∈ additiveInnerRoom θ₀ α₀ upper ∧
      chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) ∧
      ‖chargeArguments d q Q 0‖ < 2 * r ∧ ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖ := by
  have hwide := Hilbert16.AdditiveA.chargeArguments_wide hd hθ₀ upper hqQ hR
  have hqre : θ₀ < q.re := hqQ.1
  have hq1 : 1 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ₀ hqre) (Complex.re_le_norm q)
  have hQ1 : 0 < ‖Q‖ := by linarith [hqQ.2.1, norm_nonneg q]
  have hqne : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq1)
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQ1
  have hsub : Metric.ball (0 : Fin 5 → ℂ) (2 * Hilbert16.AdditiveA.additiveAChargeRadius d) ⊆
      Metric.ball 0 (2 * r) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hr zero_le_two)
  have hζ : chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := hsub hwide.1
  have hζn : ‖chargeArguments d q Q‖ < 2 * r := by
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact hζ
  have hqle : ‖q‖ ≤ ‖Q‖ := by
    have h3 : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
    linarith [norm_nonneg q]
  refine ⟨hqne, hQne, hq1.le, hqle, hQ1, ⟨hqQ.1, hqQ.2.2.2.1⟩, hζ,
    lt_of_le_of_lt (norm_le_pi_norm _ 0) hζn, hwide.2⟩

/-- An atom value is eventually bounded by a constant times a power of `1 + ‖Q‖`. -/
private theorem atomSpanMul_value_poly {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀)
    (A : SlowChargeAtom d r θ₀ s₀ α₀ room upper) :
    ∃ T C : ℝ, ∃ N : ℕ, 0 ≤ T ∧ 0 ≤ C ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖A.value R q Q w‖ ≤ C * (1 + ‖Q‖) ^ N := by
  obtain ⟨Cpre, hCpre, hpre⟩ := atomSpanMul_prefactor_poly d hd A.term.prefactor
  set N : ℕ := A.term.prefactor.1.natAbs + A.term.prefactor.2.1.natAbs +
    A.term.prefactor.2.2.1 + A.term.prefactor.2.2.2
  obtain ⟨p₀, hp₀, hOL⟩ := A.outer_link
  set O := A.term.outer
  set g : ℝ := O.gevrey
  set ρ : ℝ := O.radius
  have hg : 1 ≤ g := O.one_le_gevrey
  have hρ : 0 < ρ := O.radius_pos
  set p : ℝ := min p₀ (1 / (2 * g))
  have hp : 0 < p := lt_min hp₀ (by positivity)
  obtain ⟨TO, dO, CO, hdO, hCO, hOb⟩ := hOL p hp (min_le_left _ _)
  set C : ℝ := Cpre * (2 * g + CO)
  have hC : 0 ≤ C := by positivity
  have hbase : ∃ T : ℝ, 0 ≤ T ∧ max TO (2 / p) ≤ T ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          (fun i => A.innerActual i R q Q w) ∈ Metric.ball O.center ρ := by
    rcases isEmpty_or_nonempty (Fin A.term.slots) with hempty | hne
    · refine ⟨max (max TO (2 / p)) 0, le_max_right _ _, le_max_left _ _,
        fun q Q hqQ hTQ w hw R hRQ hQR hqR => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have h0 : ‖(fun i => A.innerActual i R q Q w) - O.center‖ ≤ 0 := by
        rw [pi_norm_le_iff_of_nonneg le_rfl]
        intro i
        exact hempty.elim i
      have hzero : ‖(fun i => A.innerActual i R q Q w) - O.center‖ = 0 :=
        le_antisymm h0 (norm_nonneg _)
      rw [hzero]
      exact hρ
    · have hlink : ∀ i : Fin A.term.slots, ∃ TI decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
          ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → TI < ‖Q‖ →
            ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
              ‖A.innerActual i R q Q w -
                  (A.term.inner i).inner R q (chargeArguments d q Q 0) w‖ ≤
                constant * Real.exp (-(decay * ‖Q‖)) := by
        intro i
        simpa [SlowChargeInnerLink] using A.inner_link i
      choose TI dI CI hdI hCI hIb using hlink
      obtain ⟨iT, hiT⟩ := Finite.exists_max TI
      obtain ⟨id, hid⟩ := Finite.exists_min dI
      obtain ⟨iC, hiC⟩ := Finite.exists_max CI
      obtain ⟨Tball, hTball0, hTball⟩ :=
        atomSpanMul_exp_small (hdI id) (hCI iC).le (div_pos hρ (by norm_num : (0 : ℝ) < 4))
      set T := max (max TO (2 / p)) (max (TI iT) Tball)
      refine ⟨T, ?_, le_max_left _ _, ?_⟩
      · exact le_trans (le_of_lt (div_pos two_pos hp))
          (le_trans (le_max_right TO _) (le_max_left _ _))
      · intro q Q hqQ hTQ w hw R hRQ hQR hqR
        obtain ⟨_, _, _, _, _, hqin, _, hζ0, hcap⟩ := atomSpanMul_wide hd hr hθ₀ hqQ hQR
        set ζ : Fin 5 → ℂ := chargeArguments d q Q
        set u : ComplexSpace A.term.slots := fun i => (A.term.inner i).inner R q (ζ 0) w
        set hvec : ComplexSpace A.term.slots := fun i => A.innerActual i R q Q w
        have hTI : TI iT < ‖Q‖ :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hTQ
        have hTball_le : Tball ≤ ‖Q‖ :=
          le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hTQ)
        have hdist : ‖hvec - u‖ ≤ CI iC * Real.exp (-(dI id * ‖Q‖)) := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hCI iC).le (Real.exp_pos _).le)]
          intro i
          simp only [Pi.sub_apply, hvec, u, ζ]
          have huse := hIb i q Q hqQ (lt_of_le_of_lt (hiT i) hTI) w hw R hRQ hQR hqR
          have hexp : Real.exp (-(dI i * ‖Q‖)) ≤ Real.exp (-(dI id * ‖Q‖)) :=
            Real.exp_le_exp.mpr
              (by nlinarith [mul_le_mul_of_nonneg_right (hid i) (norm_nonneg Q)])
          exact huse.trans (mul_le_mul (hiC i) hexp (Real.exp_pos _).le (hCI iC).le)
        have hsmall : ‖hvec - u‖ ≤ ρ / 4 := hdist.trans (hTball ‖Q‖ hTball_le)
        have hu : u ∈ Metric.closedBall O.center (ρ / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm,
            pi_norm_le_iff_of_nonneg (div_nonneg hρ.le zero_le_two)]
          intro i
          simpa [u, ζ] using A.term.inner_mem i R q (ζ 0) w hqin hqR hζ0 hw hcap
        have hh : hvec ∈ Metric.closedBall O.center (3 * ρ / 4) := by
          rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by nlinarith)]
          intro i
          have hui : ‖u i - O.center i‖ ≤ ρ / 2 := by
            have hu' := hu
            rw [Metric.mem_closedBall, dist_eq_norm] at hu'
            exact le_trans (norm_le_pi_norm (u - O.center) i) hu'
          have hsplit : hvec i - O.center i = (hvec i - u i) + (u i - O.center i) := by ring
          simp only [Pi.sub_apply]
          rw [hsplit]
          calc ‖(hvec i - u i) + (u i - O.center i)‖
              ≤ ‖hvec i - u i‖ + ‖u i - O.center i‖ := norm_add_le _ _
            _ ≤ ‖hvec - u‖ + ρ / 2 := by
                exact add_le_add (norm_le_pi_norm (hvec - u) i) hui
            _ ≤ ρ / 4 + ρ / 2 := by linarith
            _ = 3 * ρ / 4 := by ring
        exact Metric.closedBall_subset_ball (by nlinarith) hh
  obtain ⟨T, hT0, hTge, hslot⟩ := hbase
  refine ⟨T, C, N, hT0, hC, ?_⟩
  intro q Q hqQ hTQ w hw R hRQ hQR hqR
  obtain ⟨_, _, hq1, hqle, _, hqin, hζball, _, _⟩ := atomSpanMul_wide hd hr hθ₀ hqQ hQR
  have hTO : TO < ‖Q‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) hTge) hTQ
  have h2 : 2 / p < ‖Q‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) hTge) hTQ
  have hpx : 2 < p * ‖Q‖ := by
    have hmul := (div_lt_iff₀ hp).mp h2
    linarith
  obtain ⟨J, hJ1, hJ2⟩ := atomSpanMul_exists_trunc hpx
  have hJg : (J : ℝ) ≤ ‖Q‖ / (2 * g) := by
    calc (J : ℝ) ≤ p * ‖Q‖ := hJ2
      _ ≤ (1 / (2 * g)) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = ‖Q‖ / (2 * g) := by ring
  set hvec : ComplexSpace A.term.slots := fun i => A.innerActual i R q Q w
  have hball := hslot q Q hqQ hTQ w hw R hRQ hQR hqR
  set S : ℂ := ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w hvec * Q⁻¹ ^ j
  have houter := hOb q Q hqQ hTO w hw R hRQ hQR hqR hvec hball J hJ1 hJ2
  have htrunc := atomSpanMul_trunc_le O q (chargeArguments d q Q) w hvec hqin hζball hw hball J hJg
  have hexp1 : Real.exp (-(dO * ‖Q‖)) ≤ 1 := atomSpanMul_exp_le_one hdO.le (norm_nonneg _)
  have hOA : ‖A.outerActual R q Q w hvec‖ ≤ 2 * g + CO := by
    have hsplit : A.outerActual R q Q w hvec = (A.outerActual R q Q w hvec - S) + S := by ring
    rw [hsplit]
    calc ‖(A.outerActual R q Q w hvec - S) + S‖
        ≤ ‖A.outerActual R q Q w hvec - S‖ + ‖S‖ := norm_add_le _ _
      _ ≤ CO * Real.exp (-(dO * ‖Q‖)) + 2 * g := by
          have hS : ‖S‖ ≤ 2 * g := by simpa [S] using htrunc
          exact add_le_add houter hS
      _ ≤ CO + 2 * g := by
          have hCO1 : CO * Real.exp (-(dO * ‖Q‖)) ≤ CO := mul_le_of_le_one_right hCO.le hexp1
          linarith
      _ = 2 * g + CO := by ring
  rw [SlowChargeAtom.value, norm_mul]
  have hpreb := hpre q Q hq1 hqle
  calc ‖chargePrefactor d A.term.prefactor q Q‖ * ‖A.outerActual R q Q w hvec‖
      ≤ (Cpre * (1 + ‖Q‖) ^ N) * (2 * g + CO) :=
        mul_le_mul hpreb hOA (norm_nonneg _) (mul_nonneg hCpre (pow_nonneg (by linarith) _))
    _ = C * (1 + ‖Q‖) ^ N := by ring

/-- A finite sum of atom values is eventually bounded by a constant times a power of `1 + ‖Q‖`. -/
private theorem atomSpanMul_family_poly {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) {count : ℕ}
    (At : Fin count → SlowChargeAtom d r θ₀ s₀ α₀ room upper) :
    ∃ T C : ℝ, ∃ N : ℕ, 0 ≤ T ∧ 0 ≤ C ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖∑ k : Fin count, (At k).value R q Q w‖ ≤ C * (1 + ‖Q‖) ^ N := by
  rcases isEmpty_or_nonempty (Fin count) with hempty | hne
  · refine ⟨0, 0, 0, le_rfl, le_rfl, fun q Q hqQ hTQ w hw R h1 h2 h3 => ?_⟩
    have hsum : ∑ k : Fin count, (At k).value R q Q w = 0 := Fintype.sum_empty _
    rw [hsum, norm_zero]
    simp
  · have hpoly : ∀ k : Fin count, ∃ T C : ℝ, ∃ N : ℕ, 0 ≤ T ∧ 0 ≤ C ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
            ‖(At k).value R q Q w‖ ≤ C * (1 + ‖Q‖) ^ N :=
      fun k => atomSpanMul_value_poly hd hr hθ₀ (At k)
    choose Tk Ck Nk hTk hCk hk using hpoly
    obtain ⟨kT, hkT⟩ := Finite.exists_max Tk
    obtain ⟨kN, hkN⟩ := Finite.exists_max Nk
    refine ⟨Tk kT, ∑ k : Fin count, Ck k, Nk kN, hTk kT,
      Finset.sum_nonneg (fun k _ => hCk k), ?_⟩
    intro q Q hqQ hTQ w hw R h1 h2 h3
    have hle : ∀ k, ‖(At k).value R q Q w‖ ≤ Ck k * (1 + ‖Q‖) ^ Nk k :=
      fun k => hk k q Q hqQ (lt_of_le_of_lt (hkT k) hTQ) w hw R h1 h2 h3
    calc ‖∑ k : Fin count, (At k).value R q Q w‖
        ≤ ∑ k : Fin count, ‖(At k).value R q Q w‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin count, Ck k * (1 + ‖Q‖) ^ Nk k :=
          Finset.sum_le_sum (fun k _ => hle k)
      _ ≤ ∑ k : Fin count, Ck k * (1 + ‖Q‖) ^ Nk kN := by
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ‖Q‖) (hkN k)) (hCk k)
      _ = (∑ k : Fin count, Ck k) * (1 + ‖Q‖) ^ Nk kN := by rw [← Finset.sum_mul]

/-- The product of two atomic quantities is atomic.
Proof sketch. Let `f ≈ ∑_i A_i.value`, `g ≈ ∑_j B_j.value` with errors `C e^{-c ‖Q‖}`. (1) Every atom value is polynomially bounded on
the valid points for large `‖Q‖`: `‖chargePrefactor d π q Q‖ ≤ (2 + ‖Q‖)^{M}` (`‖q‖ < ‖Q‖` on the wide room, `‖z^{j/d}‖ = ‖z‖^{j/d}`,
`‖log z‖ ≤ log ‖z‖ + π`), the actual inner quantities are within `C e^{-c ‖Q‖}` of their inner factors (`inner_link`), hence in the slot ball
(`inner_mem`; the charge arguments lie in `ball 0 (2r)` with the cap by `AdditiveA.chargeArguments_wide` and `hr`), and the actual outer quantity at
such slots is within `C e^{-c ‖Q‖}` of a truncated outer sum bounded by `2 g` (`outer_link`, `outer_bound`, `J ≤ p ‖Q‖`, `p ≤ 1/(2g)`). So
`‖g‖ ≤ C' (2 + ‖Q‖)^{M'}`. (2) `f g - ∑_{i,j} A_i.value B_j.value = (f - ∑ A) g + (∑ A)(g - ∑ B)`: polynomial times `e^{-c ‖Q‖}`, absorbed by
halving the decay. (3) Each `A_i.value · B_j.value` is an atom value (`SlowChargeAtom.exists_mul`; `q, Q ≠ 0` on the wide room, `θ₀ ≥ 1`);
index the products by `Fin (m₁ * m₂)` (`finProdFinEquiv`, `Finset.sum_mul_sum`). -/
theorem isAtomic_mul {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀)
    {f g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ} (hf : IsAtomic d r θ₀ s₀ α₀ room upper f)
    (hg : IsAtomic d r θ₀ s₀ α₀ room upper g) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => f R q Q w * g R q Q w) := by
  obtain ⟨m1, A, TA, dA, CA, hdA, hCA, hA⟩ := hf
  obtain ⟨m2, B, TB, dB, CB, hdB, hCB, hB⟩ := hg
  have hmul : ∀ ij : Fin m1 × Fin m2,
      ∃ P : SlowChargeAtom d r θ₀ s₀ α₀ room upper, ∀ R q Q w, q ≠ 0 → Q ≠ 0 →
        P.value R q Q w = (A ij.1).value R q Q w * (B ij.2).value R q Q w :=
    fun ij => SlowChargeAtom.exists_mul hd hr hθ₀ (A ij.1) (B ij.2)
  choose Pij hPij using hmul
  let P : Fin (m1 * m2) → SlowChargeAtom d r θ₀ s₀ α₀ room upper :=
    fun k => Pij (finProdFinEquiv.symm k)
  obtain ⟨TA2, CA2, NA, hTA2, hCA2, hApoly⟩ := atomSpanMul_family_poly hd hr hθ₀ A
  obtain ⟨TB2, CB2, NB, hTB2, hCB2, hBpoly⟩ := atomSpanMul_family_poly hd hr hθ₀ B
  set Cg : ℝ := CB + CB2
  have hCg : 0 < Cg := by linarith
  set M : ℕ := max NA NB
  set b : ℝ := min dA dB
  have hb : 0 < b := lt_min hdA hdB
  obtain ⟨K, hK, hKe⟩ := atomSpanMul_pow_mul_exp_le hb M
  set δ : ℝ := b / 2 ^ M
  have hδ : 0 < δ := by positivity
  set Cfinal : ℝ := (CA * Cg + CA2 * CB) * K
  have hCfinal : 0 < Cfinal := by positivity
  set T : ℝ := max TA (max TB (max TA2 TB2))
  refine ⟨m1 * m2, P, T, δ, Cfinal, hδ, hCfinal, ?_⟩
  intro q Q hqQ hTQ w hw R hRQ hQR hqR
  obtain ⟨hq0, hQ0, _, _, _, _, _, _, _⟩ := atomSpanMul_wide hd hr hθ₀ hqQ hQR
  have hTA : TA < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hTQ
  have hTB : TB < ‖Q‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hTQ
  have hTA2 : TA2 < ‖Q‖ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hTQ
  have hTB2 : TB2 < ‖Q‖ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hTQ
  have hfA := hA q Q hqQ hTA w hw R hRQ hQR hqR
  have hfB := hB q Q hqQ hTB w hw R hRQ hQR hqR
  have hSA := hApoly q Q hqQ hTA2 w hw R hRQ hQR hqR
  have hSB := hBpoly q Q hqQ hTB2 w hw R hRQ hQR hqR
  have hone : (1 : ℝ) ≤ (1 + ‖Q‖) ^ NB := by
    calc (1 : ℝ) = (1 : ℝ) ^ NB := by simp
      _ ≤ (1 + ‖Q‖) ^ NB := pow_le_pow_left₀ zero_le_one (by linarith) _
  have hexpB : Real.exp (-(dB * ‖Q‖)) ≤ 1 := atomSpanMul_exp_le_one hdB.le (norm_nonneg _)
  have hg_le : ‖g R q Q w‖ ≤ Cg * (1 + ‖Q‖) ^ NB := by
    have hsplit : g R q Q w =
        (∑ j : Fin m2, (B j).value R q Q w) +
          (g R q Q w - ∑ j : Fin m2, (B j).value R q Q w) := by ring
    rw [hsplit]
    calc ‖(∑ j : Fin m2, (B j).value R q Q w) +
          (g R q Q w - ∑ j : Fin m2, (B j).value R q Q w)‖
        ≤ ‖∑ j : Fin m2, (B j).value R q Q w‖ +
            ‖g R q Q w - ∑ j : Fin m2, (B j).value R q Q w‖ := norm_add_le _ _
      _ ≤ CB2 * (1 + ‖Q‖) ^ NB + CB * Real.exp (-(dB * ‖Q‖)) := add_le_add hSB hfB
      _ ≤ CB2 * (1 + ‖Q‖) ^ NB + CB := by
          have hCB1 : CB * Real.exp (-(dB * ‖Q‖)) ≤ CB := mul_le_of_le_one_right hCB.le hexpB
          linarith
      _ ≤ CB2 * (1 + ‖Q‖) ^ NB + CB * (1 + ‖Q‖) ^ NB := by
          have hCB1 : CB ≤ CB * (1 + ‖Q‖) ^ NB := le_mul_of_one_le_right hCB.le hone
          linarith
      _ = Cg * (1 + ‖Q‖) ^ NB := by ring
  have hsumP : ∑ k : Fin (m1 * m2), (P k).value R q Q w =
      (∑ i : Fin m1, (A i).value R q Q w) * ∑ j : Fin m2, (B j).value R q Q w := by
    calc ∑ k : Fin (m1 * m2), (P k).value R q Q w
        = ∑ k : Fin (m1 * m2), (Pij (finProdFinEquiv.symm k)).value R q Q w := by rfl
      _ = ∑ ij : Fin m1 × Fin m2, (Pij ij).value R q Q w :=
          Equiv.sum_comp finProdFinEquiv.symm (fun ij => (Pij ij).value R q Q w)
      _ = ∑ ij : Fin m1 × Fin m2,
            (A ij.1).value R q Q w * (B ij.2).value R q Q w :=
          Finset.sum_congr rfl fun ij _ => hPij ij R q Q w hq0 hQ0
      _ = ∑ i : Fin m1, ∑ j : Fin m2, (A i).value R q Q w * (B j).value R q Q w :=
          Fintype.sum_prod_type _
      _ = (∑ i : Fin m1, (A i).value R q Q w) * ∑ j : Fin m2, (B j).value R q Q w :=
          (Fintype.sum_mul_sum _ _).symm
  have herr : f R q Q w * g R q Q w - ∑ k : Fin (m1 * m2), (P k).value R q Q w =
      (f R q Q w - ∑ i : Fin m1, (A i).value R q Q w) * g R q Q w +
        (∑ i : Fin m1, (A i).value R q Q w) *
          (g R q Q w - ∑ j : Fin m2, (B j).value R q Q w) := by
    rw [hsumP]
    ring
  have hdegA : (1 + ‖Q‖) ^ NA ≤ (1 + ‖Q‖) ^ M :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ‖Q‖) (le_max_left _ _)
  have hdegB : (1 + ‖Q‖) ^ NB ≤ (1 + ‖Q‖) ^ M :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ‖Q‖) (le_max_right _ _)
  have hexpA : Real.exp (-(dA * ‖Q‖)) ≤ Real.exp (-(b * ‖Q‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left dA dB, norm_nonneg Q])
  have hexpB' : Real.exp (-(dB * ‖Q‖)) ≤ Real.exp (-(b * ‖Q‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right dA dB, norm_nonneg Q])
  have hpolyexp := hKe ‖Q‖ (norm_nonneg _)
  have he1 : ‖(f R q Q w - ∑ i : Fin m1, (A i).value R q Q w) * g R q Q w‖ ≤
      CA * Cg * K * Real.exp (-(δ * ‖Q‖)) := by
    rw [norm_mul]
    calc ‖f R q Q w - ∑ i : Fin m1, (A i).value R q Q w‖ * ‖g R q Q w‖
        ≤ (CA * Real.exp (-(dA * ‖Q‖))) * (Cg * (1 + ‖Q‖) ^ NB) :=
          mul_le_mul hfA hg_le (norm_nonneg _) (mul_nonneg hCA.le (Real.exp_pos _).le)
      _ = CA * Cg * ((1 + ‖Q‖) ^ NB * Real.exp (-(dA * ‖Q‖))) := by ring
      _ ≤ CA * Cg * ((1 + ‖Q‖) ^ M * Real.exp (-(b * ‖Q‖))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCA.le hCg.le)
          exact mul_le_mul hdegB hexpA (Real.exp_pos _).le (pow_nonneg (by linarith) _)
      _ ≤ CA * Cg * (K * Real.exp (-(δ * ‖Q‖))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCA.le hCg.le)
          simpa [δ] using hpolyexp
      _ = CA * Cg * K * Real.exp (-(δ * ‖Q‖)) := by ring
  have he2 : ‖(∑ i : Fin m1, (A i).value R q Q w) *
        (g R q Q w - ∑ j : Fin m2, (B j).value R q Q w)‖ ≤
      CA2 * CB * K * Real.exp (-(δ * ‖Q‖)) := by
    rw [norm_mul]
    calc ‖∑ i : Fin m1, (A i).value R q Q w‖ *
          ‖g R q Q w - ∑ j : Fin m2, (B j).value R q Q w‖
        ≤ (CA2 * (1 + ‖Q‖) ^ NA) * (CB * Real.exp (-(dB * ‖Q‖))) :=
          mul_le_mul hSA hfB (norm_nonneg _) (mul_nonneg hCA2 (pow_nonneg (by linarith) _))
      _ = CA2 * CB * ((1 + ‖Q‖) ^ NA * Real.exp (-(dB * ‖Q‖))) := by ring
      _ ≤ CA2 * CB * ((1 + ‖Q‖) ^ M * Real.exp (-(b * ‖Q‖))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCA2 hCB.le)
          exact mul_le_mul hdegA hexpB' (Real.exp_pos _).le (pow_nonneg (by linarith) _)
      _ ≤ CA2 * CB * (K * Real.exp (-(δ * ‖Q‖))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCA2 hCB.le)
          simpa [δ] using hpolyexp
      _ = CA2 * CB * K * Real.exp (-(δ * ‖Q‖)) := by ring
  rw [herr]
  calc ‖(f R q Q w - ∑ i : Fin m1, (A i).value R q Q w) * g R q Q w +
        (∑ i : Fin m1, (A i).value R q Q w) *
          (g R q Q w - ∑ j : Fin m2, (B j).value R q Q w)‖
      ≤ ‖(f R q Q w - ∑ i : Fin m1, (A i).value R q Q w) * g R q Q w‖ +
          ‖(∑ i : Fin m1, (A i).value R q Q w) *
            (g R q Q w - ∑ j : Fin m2, (B j).value R q Q w)‖ := norm_add_le _ _
    _ ≤ CA * Cg * K * Real.exp (-(δ * ‖Q‖)) + CA2 * CB * K * Real.exp (-(δ * ‖Q‖)) :=
        add_le_add he1 he2
    _ = Cfinal * Real.exp (-(δ * ‖Q‖)) := by ring

end Hilbert16.AdditiveB
