import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeTerm
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # Slow expansions from atoms -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink chargeArguments chargeFringeTerm
  chargePrefactor)
open scoped BigOperators

/-- A function holomorphic on a ball of radius `ρ` and bounded by `M` there is Lipschitz on the closed ball of
radius `3ρ/4`, with constant `8 M / ρ`. -/
private theorem slow_lipschitz_three_quarter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (c : E) {ρ M : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (Metric.ball c ρ))
    (hM : ∀ x ∈ Metric.ball c ρ, ‖f x‖ ≤ M) {u u' : E}
    (hu : u ∈ Metric.closedBall c (3 * ρ / 4)) (hu' : u' ∈ Metric.closedBall c (3 * ρ / 4)) :
    ‖f u - f u'‖ ≤ 8 * M / ρ * ‖u - u'‖ := by
  by_cases hv : u - u' = 0
  · have huu : u = u' := sub_eq_zero.mp hv
    simp [huu]
  set v : E := u - u' with hv_def
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  have hδpos : 0 < ρ / (8 * ‖v‖) := by positivity
  have hδv : ρ / (8 * ‖v‖) * ‖v‖ = ρ / 8 := by field_simp
  have hsv : ∀ s : ℝ, (s : ℂ) • v = s • v := fun s =>
    (RCLike.real_smul_eq_coe_smul (K := ℂ) s v).symm
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → u' + (s : ℂ) • v ∈ Metric.closedBall c (3 * ρ / 4) := by
    intro s hs0 hs1
    have hconv := (convex_closedBall c (3 * ρ / 4)).add_smul_sub_mem hu' hu
      (⟨hs0, hs1⟩ : s ∈ Set.Icc (0 : ℝ) 1)
    rw [hsv s]
    exact hconv
  have hline : ∀ t : ℂ, u' + t • v ∈ Metric.ball c ρ →
      DifferentiableAt ℂ (fun t : ℂ => f (u' + t • v)) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℂ => u' + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add u'
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t hlin.differentiableAt
  have hnear : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ t : ℂ, ‖t - s‖ ≤ ρ / (8 * ‖v‖) →
      u' + t • v ∈ Metric.ball c ρ := by
    intro s hs0 hs1 t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hs := hseg s hs0 hs1
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have key : u' + t • v - c = (u' + (s : ℂ) • v - c) + (t - s) • v := by
      rw [sub_smul]
      abel
    rw [key]
    calc ‖(u' + (s : ℂ) • v - c) + (t - s) • v‖
        ≤ ‖u' + (s : ℂ) • v - c‖ + ‖(t - s) • v‖ := norm_add_le _ _
      _ ≤ 3 * ρ / 4 + ρ / (8 * ‖v‖) * ‖v‖ := by
          rw [norm_smul]
          exact add_le_add hs (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ < ρ := by
          rw [hδv]
          linarith
  have hcauchy : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)‖ ≤ M / (ρ / (8 * ‖v‖)) := by
    intro s hs0 hs1
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδpos
    · apply DifferentiableOn.diffContOnCl
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply hline
      apply hnear s hs0 hs1 t
      have ht' := Metric.closure_ball_subset_closedBall ht
      rw [Metric.mem_closedBall, dist_eq_norm] at ht'
      exact ht'
    · intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact hM _ (hnear s hs0 hs1 z hz.le)
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      HasDerivAt (fun y : ℝ => f (u' + (y : ℂ) • v))
        (deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)) s := by
    intro s hs0 hs1
    have hmem : u' + (s : ℂ) • v ∈ Metric.ball c ρ :=
      hnear s hs0 hs1 (s : ℂ) (by rw [sub_self, norm_zero]; exact hδpos.le)
    exact (hline (s : ℂ) hmem).hasDerivAt.comp_ofReal
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun y : ℝ => f (u' + (y : ℂ) • v)) (s := Set.Icc (0 : ℝ) 1)
    (C := M / (ρ / (8 * ‖v‖)))
    (fun x hx => (hreal x hx.1 hx.2).differentiableAt)
    (fun x hx => by
      rw [(hreal x hx.1 hx.2).deriv]
      exact hcauchy x hx.1 hx.2)
    (convex_Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have e1 : u' + ((1 : ℝ) : ℂ) • v = u := by simp [hv_def]
  have e0 : u' + ((0 : ℝ) : ℂ) • v = u' := by simp
  simp only [e1, e0, sub_zero, norm_one, mul_one] at hmv
  calc ‖f u - f u'‖ ≤ M / (ρ / (8 * ‖v‖)) := hmv
    _ = 8 * M / ρ * ‖v‖ := by field_simp

/-- On the wide clock room the inner clock lies in the inner room, both clocks are at least `1` in modulus,
and the charge arguments lie in `ball 0 (2 r)` with the anchor cap. -/
private theorem wide_anchor_facts {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) {upper : Bool} {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper) {R : ℝ} (hR : R ≤ 4 * 2 * ‖Q‖) :
    q ∈ additiveInnerRoom θ₀ α₀ upper ∧ 1 ≤ ‖q‖ ∧ ‖q‖ ≤ ‖Q‖ ∧ 0 < ‖Q‖ ∧
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r) ∧ ‖chargeArguments d q Q 0‖ < 2 * r ∧
      ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖ := by
  have hqre : θ₀ < q.re := hqQ.1
  have hQn : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hq1 : 1 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ₀ hqre) (Complex.re_le_norm q)
  have hQ1 : 1 < ‖Q‖ := by linarith [norm_nonneg q]
  have hwide := Hilbert16.AdditiveA.chargeArguments_wide hd hθ₀ upper hqQ hR
  have hsub : Metric.ball (0 : Fin 5 → ℂ) (2 * Hilbert16.AdditiveA.additiveAChargeRadius d) ⊆
      Metric.ball 0 (2 * r) := Metric.ball_subset_ball (by linarith)
  have hζ : chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := hsub hwide.1
  have hζn : ‖chargeArguments d q Q‖ < 2 * r := by
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact hζ
  refine ⟨⟨hqQ.1, hqQ.2.2.2.1⟩, hq1.le, by linarith [norm_nonneg q], by linarith, hζ,
    lt_of_le_of_lt (norm_le_pi_norm _ 0) hζn, hwide.2⟩

/-- For `c > 0` the quantity `C exp(-c x)` is eventually at most any positive `ε`. -/
private theorem exists_exp_small {c C ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x : ℝ, T ≤ x → C * Real.exp (-(c * x)) ≤ ε := by
  by_cases h : C ≤ ε
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have hnonpos : -(c * x) ≤ 0 := by
      have : 0 ≤ c * x := mul_nonneg hc.le hx
      linarith
    have hexp : Real.exp (-(c * x)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hnonpos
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
private theorem one_add_mul_exp_le {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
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
private theorem pow_mul_exp_le {b : ℝ} (hb : 0 < b) (M : ℕ) :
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
      have hone := one_add_mul_exp_le hbM hx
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
private theorem norm_chargePower_le_one_add (d : ℕ) (hd : 0 < d) (j : ℤ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Hilbert16.AdditiveA.chargePower d j z‖ ≤ (1 + ‖z‖) ^ j.natAbs := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
  rw [Hilbert16.AdditiveA.norm_chargePower_eq d j hz0]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd
  have hexp : (j : ℝ) / (d : ℝ) ≤ (j.natAbs : ℝ) := by
    by_cases hj : 0 ≤ j
    · have hz : (j.natAbs : ℤ) = j := by
        rw [Int.natCast_natAbs, abs_of_nonneg hj]
      have hje : (j : ℝ) = (j.natAbs : ℝ) := by
        rw [← hz]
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
private theorem norm_log_le_one_add {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ (1 + Real.pi) * (1 + ‖z‖) := by
  have hlog := Hilbert16.AdditiveA.norm_complex_log_le (z := z)
  have hln : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz
  rw [abs_of_nonneg hln] at hlog
  have hlog_le : Real.log ‖z‖ ≤ ‖z‖ := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hz)]
  calc ‖Complex.log z‖ ≤ Real.log ‖z‖ + Real.pi := hlog
    _ ≤ ‖z‖ + Real.pi := by linarith
    _ ≤ (1 + ‖z‖) + Real.pi * (1 + ‖z‖) := by nlinarith [norm_nonneg z, Real.pi_pos]
    _ = (1 + Real.pi) * (1 + ‖z‖) := by ring

/-- The explicit prefactor is at most a constant times a power of `1 + ‖Q‖` when `1 ≤ ‖q‖ ≤ ‖Q‖`. -/
private theorem chargePrefactor_norm_poly (d : ℕ) (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q Q : ℂ, 1 ≤ ‖q‖ → ‖q‖ ≤ ‖Q‖ →
      ‖chargePrefactor d π q Q‖ ≤
        C * (1 + ‖Q‖) ^ (π.1.natAbs + π.2.1.natAbs + π.2.2.1 + π.2.2.2) := by
  set e : ℕ := π.2.2.1
  set f : ℕ := π.2.2.2
  refine ⟨(1 + Real.pi) ^ (e + f), pow_nonneg (by linarith [Real.pi_pos]) _, fun q Q hq hqQ => ?_⟩
  have hcpq := norm_chargePower_le_one_add d hd π.1 hq
  have hcpQ := norm_chargePower_le_one_add d hd π.2.1 (le_trans hq hqQ)
  have hlq := norm_log_le_one_add hq
  have hlQ := norm_log_le_one_add (le_trans hq hqQ)
  have hq1 : 1 + ‖q‖ ≤ 1 + ‖Q‖ := by linarith
  have hbase : 0 ≤ 1 + ‖q‖ := by linarith
  have hbaseQ : 0 ≤ 1 + ‖Q‖ := by linarith
  have hπ : 0 ≤ 1 + Real.pi := by linarith [Real.pi_pos]
  have h1 : ‖Hilbert16.AdditiveA.chargePower d π.1 q‖ ≤ (1 + ‖Q‖) ^ π.1.natAbs :=
    hcpq.trans (pow_le_pow_left₀ hbase hq1 _)
  have h2 : ‖Hilbert16.AdditiveA.chargePower d π.2.1 Q‖ ≤ (1 + ‖Q‖) ^ π.2.1.natAbs := hcpQ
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
  calc ‖Hilbert16.AdditiveA.chargePower d π.1 q‖ *
        ‖Hilbert16.AdditiveA.chargePower d π.2.1 Q‖ * ‖Complex.log q‖ ^ e * ‖Complex.log Q‖ ^ f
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

/-- A positive lower bound for finitely many positive reals. -/
private theorem exists_le_all {ι : Type*} [Finite ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ i, p₀ ≤ p i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min p
    exact ⟨p i₀, hp i₀, hi₀⟩

/-- A common upper bound for finitely many reals. -/
private theorem exists_ge_all {ι : Type*} [Finite ι] (p : ι → ℝ) : ∃ p₀ : ℝ, ∀ i, p i ≤ p₀ := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max p
    exact ⟨p i₀, hi₀⟩

/-- One threshold, decay and amplitude serve every slot of a finite inner family. -/
private theorem uniform_inner_link {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} (s₀ : ℝ)
    {room : Set (ComplexSpace a)} {upper : Bool} {m : ℕ}
    (I : Fin m → SlowChargeInner d r θ₀ α₀ room upper)
    (f : Fin m → ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (h : ∀ i, SlowChargeInnerLink s₀ (I i) (f i)) :
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ i : Fin m, ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖f i R q Q w - (I i).inner R q (chargeArguments d q Q 0) w‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  rcases isEmpty_or_nonempty (Fin m) with hempty | hne
  · exact ⟨0, 1, 1, one_pos, one_pos, fun i => isEmptyElim i⟩
  · unfold SlowChargeInnerLink at h
    choose T decay constant hd hc hb using h
    obtain ⟨iT, hiT⟩ := Finite.exists_max T
    obtain ⟨id, hid⟩ := Finite.exists_min decay
    obtain ⟨iC, hiC⟩ := Finite.exists_max constant
    refine ⟨T iT, decay id, constant iC, hd id, hc iC, fun i q Q hqQ hTQ w hw R h1 h2 h3 => ?_⟩
    have huse := hb i q Q hqQ (lt_of_le_of_lt (hiT i) hTQ) w hw R h1 h2 h3
    have hexp : Real.exp (-(decay i * ‖Q‖)) ≤ Real.exp (-(decay id * ‖Q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (hid i) (norm_nonneg Q)])
    exact (huse.trans (mul_le_mul (hiC i) hexp (Real.exp_pos _).le (hc iC).le))

/-- Each outer coefficient is Lipschitz on the closed `3/4` polydisc. -/
private theorem outer_slot_lipschitz {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room) {u v : ComplexSpace m}
    (hu : u ∈ Metric.closedBall O.center (3 * O.radius / 4))
    (hv : v ∈ Metric.closedBall O.center (3 * O.radius / 4)) :
    ‖O.outer j q ζ w u - O.outer j q ζ w v‖ ≤
      8 * (O.gevrey ^ (j + 1) * (j.factorial : ℝ)) / O.radius * ‖u - v‖ := by
  have hρ : 0 < O.radius := O.radius_pos
  have hdiff : DifferentiableOn ℂ (fun x => O.outer j q ζ w x) (Metric.ball O.center O.radius) := by
    intro x hx
    have hAx := O.outer_analytic j (q, ζ, w, x) ⟨hq, hζ, hw, hx⟩
    have hmap : DifferentiableAt ℂ (fun x : ComplexSpace m => (q, ζ, w, x)) x :=
      (differentiableAt_const q).prodMk
        ((differentiableAt_const ζ).prodMk ((differentiableAt_const w).prodMk differentiableAt_id))
    exact ((hAx.differentiableAt).comp x hmap).differentiableWithinAt
  have hM : ∀ x ∈ Metric.ball O.center O.radius,
      ‖O.outer j q ζ w x‖ ≤ O.gevrey ^ (j + 1) * (j.factorial : ℝ) :=
    fun x hx => O.outer_bound j q ζ w x hq hζ hw hx
  exact slow_lipschitz_three_quarter (fun x => O.outer j q ζ w x) O.center hρ hdiff hM hu hv

/-- The truncated outer series, at an order `J ≤ ‖Q‖ / (2 g)`, is Lipschitz in the slot with a constant
independent of `J` and `Q`. -/
private theorem trunc_slot_dist {a m : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    {u v : ComplexSpace m} (hu : u ∈ Metric.closedBall O.center (3 * O.radius / 4))
    (hv : v ∈ Metric.closedBall O.center (3 * O.radius / 4)) (J : ℕ) (Q : ℂ) (hQ : 0 < ‖Q‖)
    (hJ : (J : ℝ) ≤ ‖Q‖ / (2 * O.gevrey)) :
    ‖∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j -
        ∑ j ∈ Finset.range J, O.outer j q ζ w v * Q⁻¹ ^ j‖ ≤
      (16 * O.gevrey / O.radius) * ‖u - v‖ := by
  have hg : 1 ≤ O.gevrey := O.one_le_gevrey
  have hρ : 0 < O.radius := O.radius_pos
  have hratio : O.gevrey * (J : ℝ) / ‖Q‖ ≤ 1 / 2 := by
    have hJmul : (J : ℝ) * (2 * O.gevrey) ≤ ‖Q‖ := (le_div_iff₀ (by positivity)).mp hJ
    rw [div_le_iff₀ hQ]
    nlinarith
  have hweight : ∑ j ∈ Finset.range J,
      O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹ ≤ 2 * O.gevrey := by
    have hterm : ∀ j ∈ Finset.range J,
        O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹ ≤ O.gevrey * (1 / 2) ^ j := by
      intro j hj
      have hjJ : j < J := Finset.mem_range.mp hj
      have hfact : (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by
        have hnat : j.factorial ≤ J ^ j :=
          (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left (le_of_lt hjJ) j)
        exact_mod_cast hnat
      have hr0 : 0 ≤ O.gevrey * (J : ℝ) / ‖Q‖ := by positivity
      have hpow : (O.gevrey * (J : ℝ) / ‖Q‖) ^ j ≤ ((1 : ℝ) / 2) ^ j :=
        pow_le_pow_left₀ hr0 hratio j
      have hle : O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹ ≤
          O.gevrey ^ (j + 1) * (J : ℝ) ^ j * (‖Q‖ ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfact (pow_nonneg (by linarith) _))
          (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
      have halg : O.gevrey ^ (j + 1) * (J : ℝ) ^ j * (‖Q‖ ^ j)⁻¹ =
          O.gevrey * (O.gevrey * (J : ℝ) / ‖Q‖) ^ j := by
        rw [pow_succ', ← inv_pow, div_eq_mul_inv, mul_pow, mul_pow]
        ring
      exact hle.trans (halg.symm ▸ mul_le_mul_of_nonneg_left hpow (by linarith))
    have hgeo : ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have hden : (1 : ℝ) / 2 - 1 = -(1 / 2) := by ring
      rw [hden]
      have hid : (((1 : ℝ) / 2) ^ J - 1) / -(1 / 2) = 2 * (1 - ((1 : ℝ) / 2) ^ J) := by ring
      rw [hid]
      have hnn : 0 ≤ ((1 : ℝ) / 2) ^ J := by positivity
      nlinarith
    calc ∑ j ∈ Finset.range J, O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹
        ≤ ∑ j ∈ Finset.range J, O.gevrey * ((1 : ℝ) / 2) ^ j := Finset.sum_le_sum hterm
      _ = O.gevrey * ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j := by rw [Finset.mul_sum]
      _ ≤ O.gevrey * 2 := mul_le_mul_of_nonneg_left hgeo (by linarith)
      _ = 2 * O.gevrey := by ring
  have hsub : (∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j) -
      (∑ j ∈ Finset.range J, O.outer j q ζ w v * Q⁻¹ ^ j) =
      ∑ j ∈ Finset.range J, (O.outer j q ζ w u - O.outer j q ζ w v) * Q⁻¹ ^ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  have hQpow : ∀ j : ℕ, ‖Q⁻¹ ^ j‖ = (‖Q‖ ^ j)⁻¹ := fun j => by rw [norm_pow, norm_inv, inv_pow]
  have hfac : ∀ j : ℕ,
      (8 * (O.gevrey ^ (j + 1) * (j.factorial : ℝ)) / O.radius * ‖u - v‖) * (‖Q‖ ^ j)⁻¹ =
        ‖u - v‖ * (8 / O.radius) *
          (O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹) := fun j => by ring
  calc ∑ j ∈ Finset.range J, ‖(O.outer j q ζ w u - O.outer j q ζ w v) * Q⁻¹ ^ j‖
      = ∑ j ∈ Finset.range J, ‖O.outer j q ζ w u - O.outer j q ζ w v‖ * ‖Q⁻¹ ^ j‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ ∑ j ∈ Finset.range J,
          (8 * (O.gevrey ^ (j + 1) * (j.factorial : ℝ)) / O.radius * ‖u - v‖) * (‖Q‖ ^ j)⁻¹ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [hQpow]
          exact mul_le_mul_of_nonneg_right (outer_slot_lipschitz O j q ζ w hq hζ hw hu hv)
            (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    _ = ∑ j ∈ Finset.range J, ‖u - v‖ * (8 / O.radius) *
          (O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹) := by
          refine Finset.sum_congr rfl fun j _ => hfac j
    _ = ‖u - v‖ * (8 / O.radius) * ∑ j ∈ Finset.range J,
          O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖ ^ j)⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ ‖u - v‖ * (8 / O.radius) * (2 * O.gevrey) :=
          mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = (16 * O.gevrey / O.radius) * ‖u - v‖ := by ring

/-- One atom value differs from its fringe contribution by an exponentially small amount. -/
private theorem value_near_fringe {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀)
    (A : SlowChargeAtom d r θ₀ s₀ α₀ room upper) {proportion TO dO CO TI dI CI : ℝ}
    (_hproportion : 0 < proportion) (hpropG : proportion ≤ 1 / (2 * A.term.outer.gevrey))
    (hdO : 0 < dO) (hCO : 0 < CO) (hdI : 0 < dI) (hCI : 0 < CI)
    (hO : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → TO < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      ∀ v ∈ Metric.ball A.term.outer.center A.term.outer.radius,
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖A.outerActual R q Q w v - ∑ j ∈ Finset.range J,
          A.term.outer.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
          CO * Real.exp (-(dO * ‖Q‖)))
    (hI : ∀ i : Fin A.term.slots, ∀ q Q : ℂ,
      (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → TI < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖A.innerActual i R q Q w - (A.term.inner i).inner R q (chargeArguments d q Q 0) w‖ ≤
          CI * Real.exp (-(dI * ‖Q‖))) :
    ∃ T K δ : ℝ, 0 ≤ T ∧ 0 ≤ K ∧ 0 < δ ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖A.value R q Q w - chargePrefactor d A.term.prefactor q Q *
            ∑ j ∈ Finset.range J, A.term.fringeCoeff j R q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
            K * Real.exp (-(δ * ‖Q‖)) := by
  obtain ⟨Cpre, hCpre, hpre⟩ := chargePrefactor_norm_poly d hd A.term.prefactor
  set N : ℕ := A.term.prefactor.1.natAbs + A.term.prefactor.2.1.natAbs +
    A.term.prefactor.2.2.1 + A.term.prefactor.2.2.2
  set δmin : ℝ := min dO dI
  have hδmin : 0 < δmin := lt_min hdO hdI
  obtain ⟨K0, hK0, hK0le⟩ := pow_mul_exp_le hδmin N
  set ρ : ℝ := A.term.outer.radius
  set g : ℝ := A.term.outer.gevrey
  have hρ : 0 < ρ := A.term.outer.radius_pos
  have hg : 1 ≤ g := A.term.outer.one_le_gevrey
  set B : ℝ := CO + (16 * g / ρ) * CI
  have hB : 0 < B := by positivity
  set K : ℝ := Cpre * B * K0
  have hK : 0 ≤ K := by positivity
  set δ : ℝ := δmin / 2 ^ N
  have hδ : 0 < δ := by positivity
  obtain ⟨Tball, hTball0, hTball⟩ :=
    exists_exp_small hdI hCI.le (div_pos hρ (by norm_num : (0 : ℝ) < 4))
  set T : ℝ := max 0 (max TO (max TI Tball))
  have hT0 : 0 ≤ T := le_max_left _ _
  refine ⟨T, K, δ, hT0, hK, hδ, ?_⟩
  intro q Q hqQ hTQ w hw R hRQ hQR hqR J hJ1 hJ2
  have hfacts := wide_anchor_facts hd hr hθ₀ hqQ hQR
  rcases hfacts with ⟨hqin, hq1, hqle, hQpos, hζball, hζ0, hcap⟩
  set ζ : Fin 5 → ℂ := chargeArguments d q Q
  set O := A.term.outer
  set u : ComplexSpace A.term.slots := A.term.args R q (ζ 0) w
  set hvec : ComplexSpace A.term.slots := fun i => A.innerActual i R q Q w
  have hTO : TO < ‖Q‖ := lt_of_le_of_lt (le_trans (le_max_left TO _) (le_max_right 0 _)) hTQ
  have hTI : TI < ‖Q‖ :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left TI _) (le_max_right TO _)) (le_max_right 0 _)) hTQ
  have hTball_le : Tball ≤ ‖Q‖ :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_right TI _) (le_trans (le_max_right TO _)
      (le_max_right 0 _))) hTQ)
  have hdist : ‖hvec - u‖ ≤ CI * Real.exp (-(dI * ‖Q‖)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simpa [hvec, u, SlowChargeTerm.args, ζ] using hI i q Q hqQ hTI w hw R hRQ hQR hqR
  have hsmall : ‖hvec - u‖ ≤ ρ / 4 := hdist.trans (hTball ‖Q‖ hTball_le)
  have hu : u ∈ Metric.closedBall O.center (ρ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (div_nonneg hρ.le (by norm_num))]
    intro i
    simp only [u, O, ρ, ζ]
    exact A.term.inner_mem i R q (ζ 0) w hqin hqR hζ0 hw hcap
  have hu34 : u ∈ Metric.closedBall O.center (3 * ρ / 4) :=
    Metric.closedBall_subset_closedBall (by nlinarith) hu
  have hh34 : hvec ∈ Metric.closedBall O.center (3 * ρ / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by nlinarith)]
    intro i
    have hui : ‖u i - O.center i‖ ≤ ρ / 2 := by
      have hu' := hu
      rw [Metric.mem_closedBall, dist_eq_norm] at hu'
      exact le_trans (norm_le_pi_norm (u - O.center) i) hu'
    calc ‖hvec i - O.center i‖ ≤ ‖hvec i - u i‖ + ‖u i - O.center i‖ := by
          simpa [sub_add_sub_cancel] using (norm_add_le (hvec i - u i) (u i - O.center i))
      _ ≤ ‖hvec - u‖ + ρ / 2 := by
          gcongr
          exact norm_le_pi_norm (hvec - u) i
      _ ≤ ρ / 4 + ρ / 2 := by linarith
      _ = 3 * ρ / 4 := by ring
  have hopen : hvec ∈ Metric.ball O.center O.radius :=
    Metric.closedBall_subset_ball (by nlinarith) hh34
  have hJg : (J : ℝ) ≤ ‖Q‖ / (2 * g) := by
    calc (J : ℝ) ≤ proportion * ‖Q‖ := hJ2
      _ ≤ (1 / (2 * g)) * ‖Q‖ := mul_le_mul_of_nonneg_right hpropG (norm_nonneg _)
      _ = ‖Q‖ / (2 * g) := by ring
  have hseries := trunc_slot_dist O q ζ w hqin hζball hw hh34 hu34 J Q hQpos hJg
  have houter := hO q Q hqQ hTO w hw R hRQ hQR hqR hvec hopen J hJ1 hJ2
  have hpreb := hpre q Q hq1 hqle
  have habs := hK0le ‖Q‖ (norm_nonneg _)
  have hδO : Real.exp (-(dO * ‖Q‖)) ≤ Real.exp (-(δmin * ‖Q‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left dO dI, norm_nonneg Q])
  have hδI : Real.exp (-(dI * ‖Q‖)) ≤ Real.exp (-(δmin * ‖Q‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right dO dI, norm_nonneg Q])
  have hsplit : A.outerActual R q Q w hvec -
      ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j =
      (A.outerActual R q Q w hvec - ∑ j ∈ Finset.range J, O.outer j q ζ w hvec * Q⁻¹ ^ j) +
        (∑ j ∈ Finset.range J, O.outer j q ζ w hvec * Q⁻¹ ^ j -
          ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j) := by ring
  have hgap : ‖A.outerActual R q Q w hvec -
      ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j‖ ≤ B * Real.exp (-(δmin * ‖Q‖)) := by
    rw [hsplit]
    have hB1 : ‖A.outerActual R q Q w hvec -
        ∑ j ∈ Finset.range J, O.outer j q ζ w hvec * Q⁻¹ ^ j‖ ≤ CO * Real.exp (-(δmin * ‖Q‖)) :=
      houter.trans (mul_le_mul_of_nonneg_left hδO hCO.le)
    have hB2 : ‖∑ j ∈ Finset.range J, O.outer j q ζ w hvec * Q⁻¹ ^ j -
        ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j‖ ≤
        (16 * g / ρ) * CI * Real.exp (-(δmin * ‖Q‖)) := by
      refine hseries.trans ?_
      have hLip : 0 ≤ 16 * g / ρ := by positivity
      calc (16 * g / ρ) * ‖hvec - u‖
          ≤ (16 * g / ρ) * (CI * Real.exp (-(dI * ‖Q‖))) :=
            mul_le_mul_of_nonneg_left hdist hLip
        _ ≤ (16 * g / ρ) * (CI * Real.exp (-(δmin * ‖Q‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδI hCI.le) hLip
        _ = (16 * g / ρ) * CI * Real.exp (-(δmin * ‖Q‖)) := by ring
    calc ‖_ + _‖ ≤ ‖A.outerActual R q Q w hvec -
          ∑ j ∈ Finset.range J, O.outer j q ζ w hvec * Q⁻¹ ^ j‖ +
          ‖∑ j ∈ Finset.range J, O.outer j q ζ w hvec * Q⁻¹ ^ j -
            ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j‖ := norm_add_le _ _
      _ ≤ CO * Real.exp (-(δmin * ‖Q‖)) + (16 * g / ρ) * CI * Real.exp (-(δmin * ‖Q‖)) := by
          linarith
      _ = B * Real.exp (-(δmin * ‖Q‖)) := by ring
  have hval : A.value R q Q w - chargePrefactor d A.term.prefactor q Q *
      ∑ j ∈ Finset.range J, A.term.fringeCoeff j R q ζ w * Q⁻¹ ^ j =
      chargePrefactor d A.term.prefactor q Q * (A.outerActual R q Q w hvec -
        ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j) := by
    unfold SlowChargeAtom.value SlowChargeTerm.fringeCoeff
    simp only [u, hvec, O, ζ]
    ring
  rw [hval, norm_mul]
  have hpreN : ‖chargePrefactor d A.term.prefactor q Q‖ ≤ Cpre * (1 + ‖Q‖) ^ N := hpreb
  calc ‖chargePrefactor d A.term.prefactor q Q‖ * ‖A.outerActual R q Q w hvec -
        ∑ j ∈ Finset.range J, O.outer j q ζ w u * Q⁻¹ ^ j‖
      ≤ (Cpre * (1 + ‖Q‖) ^ N) * (B * Real.exp (-(δmin * ‖Q‖))) := by
          gcongr
      _ = Cpre * B * ((1 + ‖Q‖) ^ N * Real.exp (-(δmin * ‖Q‖))) := by ring
      _ ≤ Cpre * B * (K0 * Real.exp (-((δmin / 2 ^ N) * ‖Q‖))) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = K * Real.exp (-(δ * ‖Q‖)) := by ring

/-- A quantity approximated, up to `e^{-c ‖Q‖}`, by a finite sum of atom values has the slow expansion formed by the atoms' terms.
Proof sketch: `E := ⟨count, fun k => (A k).term⟩`; `chargeFringeTerm_eq` (FringeTerm.lean) writes the fringe term as
`∑_k chargePrefactor π_k · ∑_{j<J} outer_k j q ζ w (inner_k (R, q, ζ 0, w)) Q⁻¹^j` with `ζ = chargeArguments d q Q`. For each atom:
(1) `h_i := innerActual i` is within `C e^{-c ‖Q‖}` of `inner_i R q (ζ 0) w` (`inner_link`; `ζ ∈ ball 0 (2r)` and the cap at `R` hold on the wide
room with `R ≤ 8 ‖Q‖`: `AdditiveA.chargeArguments_wide` gives `ζ ∈ ball 0 (2 additiveAChargeRadius d) ⊆ ball 0 (2r)` by `hr`), which is within `radius/2` of the center (`inner_mem`), so `h ∈ ball center
(3 radius/4)` once `‖Q‖ ≥ T`; (2) `outer_link` at `v = h`; (3) the truncated outer sum is Lipschitz in `v` on the `3/4` ball with constant
`∑_{j<J} (4/radius) g^{j+1} j! ‖Q‖^{-j} ≤ 8 g/radius` (Cauchy estimate for each `outer j` on `ball v (radius/4)`, `outer_bound`; `j! ≤ J^j`,
`J ≤ p ‖Q‖`, `p ≤ 1/(2g)`), so replacing `h` by the inner factors costs `C' e^{-c ‖Q‖}`; (4) `‖chargePrefactor d π q Q‖ ≤ (1 + ‖Q‖)^{M}`
for `‖q‖ ≤ ‖Q‖` (`chargePower`: `‖z^{j/d}‖ = ‖z‖^{j/d}`, `‖log z‖ ≤ log ‖z‖ + π`), absorbed by halving the decay. Sum over `k` and add
`hf`. `proportion₀ := min_k` of the atoms' and `1/(2 g_k)`. Source: `06-additive.tex:1162–1196`. -/
theorem expansion_of_atoms {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) {count : ℕ} (A : Fin count → SlowChargeAtom d r θ₀ s₀ α₀ room upper)
    {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hf : ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖f R q Q w - ∑ k : Fin count, (A k).value R q Q w‖ ≤ constant * Real.exp (-(decay * ‖Q‖))) :
    SlowExpansionLink d s₀ ⟨count, fun k => (A k).term⟩ f := by
  obtain ⟨Tf, df, Cf, hdf, hCf, hf⟩ := hf
  have hp₀ : ∀ k : Fin count, ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ p₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
            ∀ v ∈ Metric.ball (A k).term.outer.center (A k).term.outer.radius,
              ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
                ‖(A k).outerActual R q Q w v - ∑ j ∈ Finset.range J,
                  (A k).term.outer.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
                  constant * Real.exp (-(decay * ‖Q‖)) := fun k => (A k).outer_link
  choose p₀ hp₀ hOL using hp₀
  have hinner : ∀ k : Fin count, ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ i : Fin (A k).term.slots, ∀ q Q : ℂ,
        (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
            ‖(A k).innerActual i R q Q w - ((A k).term.inner i).inner R q
              (chargeArguments d q Q 0) w‖ ≤ constant * Real.exp (-(decay * ‖Q‖)) :=
    fun k => uniform_inner_link s₀ (A k).term.inner (A k).innerActual (A k).inner_link
  choose TI dI CI hdI hCI hI using hinner
  have hpos : ∀ k : Fin count, 0 < min (p₀ k) (1 / (2 * (A k).term.outer.gevrey)) := by
    intro k
    exact lt_min (hp₀ k) (div_pos one_pos (by linarith [(A k).term.outer.one_le_gevrey]))
  obtain ⟨proportion₀, hproportion₀, hle⟩ := exists_le_all
    (fun k : Fin count => min (p₀ k) (1 / (2 * (A k).term.outer.gevrey))) hpos
  refine ⟨proportion₀, hproportion₀, ?_⟩
  intro proportion hproportion hple
  have hO : ∀ k : Fin count, ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ v ∈ Metric.ball (A k).term.outer.center (A k).term.outer.radius,
            ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
              ‖(A k).outerActual R q Q w v - ∑ j ∈ Finset.range J,
                (A k).term.outer.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
                constant * Real.exp (-(decay * ‖Q‖)) := fun k =>
    hOL k proportion hproportion (le_trans hple (le_trans (hle k) (min_le_left _ _)))
  choose TO dO CO hdO hCO hO using hO
  have hpropG : ∀ k, proportion ≤ 1 / (2 * (A k).term.outer.gevrey) := fun k =>
    le_trans hple (le_trans (hle k) (min_le_right _ _))
  have hnear : ∀ k : Fin count, ∃ T K δ : ℝ, 0 ≤ T ∧ 0 ≤ K ∧ 0 < δ ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖(A k).value R q Q w - chargePrefactor d (A k).term.prefactor q Q *
              ∑ j ∈ Finset.range J, (A k).term.fringeCoeff j R q (chargeArguments d q Q) w *
                Q⁻¹ ^ j‖ ≤ K * Real.exp (-(δ * ‖Q‖)) := fun k =>
    value_near_fringe hd hr hθ₀ (A k) hproportion (hpropG k) (hdO k) (hCO k) (hdI k) (hCI k)
      (hO k) (hI k)
  choose Tg Kg δg hTg hKg hδg hnear using hnear
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_le_all (fun k : Fin count => min (δg k) df)
    (fun k => lt_min (hδg k) hdf)
  set δ : ℝ := min δ₀ df
  have hδ : 0 < δ := lt_min hδ₀ hdf
  obtain ⟨T₀, hT₀⟩ := exists_ge_all Tg
  set T : ℝ := max Tf (max T₀ 0)
  set amplitude : ℝ := Cf + Finset.univ.sum Kg + 1
  have hamp : 0 < amplitude := by
    have hsumK : 0 ≤ Finset.univ.sum Kg := Finset.sum_nonneg fun k _ => hKg k
    linarith
  refine ⟨T, δ, amplitude, hδ, hamp, ?_⟩
  intro q Q hqQ hTQ w hw R hRQ hQR hqR J hJ1 hJ2
  have hTf : Tf < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hTQ
  have hf0 := hf q Q hqQ hTf w hw R hRQ hQR hqR
  let E : SlowChargeExpansion d r θ₀ α₀ room upper := ⟨count, fun k => (A k).term⟩
  have hfr := SlowChargeExpansion.chargeFringeTerm_eq E J R q Q w
  set contrib : Fin count → ℂ := fun k => chargePrefactor d (A k).term.prefactor q Q *
    ∑ j ∈ Finset.range J, (A k).term.fringeCoeff j R q (chargeArguments d q Q) w * Q⁻¹ ^ j
  have hsum : f R q Q w - ∑ k : Fin count, contrib k =
      (f R q Q w - ∑ k : Fin count, (A k).value R q Q w) +
        ∑ k : Fin count, ((A k).value R q Q w - contrib k) := by
    rw [Finset.sum_sub_distrib]
    ring
  have hfr' : chargeFringeTerm d E.prefactors E.fringe J R q Q w = ∑ k : Fin count, contrib k := by
    simpa [contrib] using hfr
  rw [hfr', hsum]
  have hdecf : Real.exp (-(df * ‖Q‖)) ≤ Real.exp (-(δ * ‖Q‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right δ₀ df, norm_nonneg Q])
  have hpiece : ∀ k, ‖(A k).value R q Q w - contrib k‖ ≤ Kg k * Real.exp (-(δ * ‖Q‖)) := by
    intro k
    have hTk : Tg k < ‖Q‖ :=
      lt_of_le_of_lt ((hT₀ k).trans ((le_max_left T₀ 0).trans (le_max_right Tf _))) hTQ
    have hbound := hnear k q Q hqQ hTk w hw R hRQ hQR hqR J hJ1 hJ2
    have hdec : δ ≤ δg k := (min_le_left δ₀ df).trans ((hδ₀le k).trans (min_le_left _ _))
    have hexp : Real.exp (-(δg k * ‖Q‖)) ≤ Real.exp (-(δ * ‖Q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [hdec, norm_nonneg Q])
    exact hbound.trans (mul_le_mul_of_nonneg_left hexp (hKg k))
  calc ‖(f R q Q w - ∑ k : Fin count, (A k).value R q Q w) +
        ∑ k : Fin count, ((A k).value R q Q w - contrib k)‖
      ≤ ‖f R q Q w - ∑ k : Fin count, (A k).value R q Q w‖ +
          ‖∑ k : Fin count, ((A k).value R q Q w - contrib k)‖ := norm_add_le _ _
    _ ≤ ‖f R q Q w - ∑ k : Fin count, (A k).value R q Q w‖ +
          ∑ k : Fin count, ‖(A k).value R q Q w - contrib k‖ :=
        add_le_add (le_refl _) (norm_sum_le _ _)
    _ ≤ Cf * Real.exp (-(df * ‖Q‖)) + ∑ k : Fin count, ‖(A k).value R q Q w - contrib k‖ :=
        add_le_add hf0 (le_refl _)
    _ ≤ Cf * Real.exp (-(δ * ‖Q‖)) + ∑ k : Fin count, Kg k * Real.exp (-(δ * ‖Q‖)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hdecf hCf.le) ?_
        exact Finset.sum_le_sum fun k _ => hpiece k
    _ = (Cf + ∑ k : Fin count, Kg k) * Real.exp (-(δ * ‖Q‖)) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ amplitude * Real.exp (-(δ * ‖Q‖)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hsumK : 0 ≤ ∑ k : Fin count, Kg k := Finset.sum_nonneg fun k _ => hKg k
        unfold amplitude
        linarith

end Hilbert16.AdditiveB
