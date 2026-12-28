import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivTail
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # The Euler operators of a capped kernel piece in the profile ratios

The operator `c ζ_b ∂_{ζ_b}` (`b = 0, 1`) on a capped kernel piece. The Cauchy discs are
multiplicative, of radius `2 κ ‖ζ_b‖`: they stay in the ball of the larger radius, the factor `ζ_b`
cancels the radius (`‖ζ_b ∂ f‖ ≤ M / κ`), the infinite-anchor error keeps its form
`C (‖ζ‖^N + R^{-N})`, and the ratio argument moves by at most the factor `1 + 2κ`, so the cap
falls from `cap` to any `cap' < cap` once `(1 + 2κ)^d cap' ≤ cap`. At `ζ_b = 0` the operator vanishes.
Source: `06-additive.tex:780–786,1077–1078,1197–1208,1524–1526`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- The factor of the multiplicative Cauchy discs of the Euler operators: the disc of radius
`2 κ ‖ζ_b‖` stays in the ball of radius `radius` about points of the ball of radius `radius'`,
and `(1 + 2κ)^d cap' ≤ cap`. -/
def eulerKappa (d : ℕ) (radius radius' cap cap' : ℝ) : ℝ :=
  min (1 / 4) (min ((radius - radius') / (8 * radius'))
    (((cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹) - 1) / 4))

lemma eulerKappa_pos {d : ℕ} {radius radius' cap cap' : ℝ} (hr' : 0 < radius')
    (hr_lt : radius' < radius) (hcap' : 0 < cap') (hcap_lt : cap' < cap) :
    0 < eulerKappa d radius radius' cap cap' := by
  have h1 : 1 < cap / cap' := (one_lt_div hcap').mpr hcap_lt
  have h2 : 1 < (cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹) :=
    Real.one_lt_rpow h1 (by positivity)
  unfold eulerKappa
  exact lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity)) (by linarith))

lemma eulerKappa_le_quarter (d : ℕ) (radius radius' cap cap' : ℝ) :
    eulerKappa d radius radius' cap cap' ≤ 1 / 4 := by
  unfold eulerKappa
  exact min_le_left _ _

lemma eulerKappa_le_rad (d : ℕ) (radius radius' cap cap' : ℝ) :
    eulerKappa d radius radius' cap cap' ≤ (radius - radius') / (8 * radius') := by
  unfold eulerKappa
  exact (min_le_right _ _).trans (min_le_left _ _)

lemma eulerKappa_le_root (d : ℕ) (radius radius' cap cap' : ℝ) :
    eulerKappa d radius radius' cap cap' ≤
      ((cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹) - 1) / 4 := by
  unfold eulerKappa
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma eulerKappa_cap {d : ℕ} {radius radius' cap cap' : ℝ} (hr' : 0 < radius')
    (hr_lt : radius' < radius) (hcap' : 0 < cap') (hcap_lt : cap' < cap) :
    (1 + 2 * eulerKappa d radius radius' cap cap') ^ d * cap' ≤ cap := by
  have hκ : 0 < eulerKappa d radius radius' cap cap' := eulerKappa_pos hr' hr_lt hcap' hcap_lt
  have hκ_le := eulerKappa_le_root d radius radius' cap cap'
  have hx : 1 ≤ cap / cap' := ((one_lt_div hcap').mpr hcap_lt).le
  have hκ₀1 : 1 ≤ (cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹) :=
    Real.one_le_rpow hx (by positivity)
  have hbase : 1 + 2 * eulerKappa d radius radius' cap cap' ≤
      (cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹) := by linarith
  have hpow : ((cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹)) ^ (d + 1) = cap / cap' :=
    Real.rpow_inv_natCast_pow (by linarith) (Nat.succ_ne_zero d)
  have h1 : (1 + 2 * eulerKappa d radius radius' cap cap') ^ d ≤
      (1 + 2 * eulerKappa d radius radius' cap cap') ^ (d + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ d)
  have h2 : (1 + 2 * eulerKappa d radius radius' cap cap') ^ (d + 1) ≤
      ((cap / cap') ^ ((((d + 1 : ℕ) : ℝ))⁻¹)) ^ (d + 1) :=
    pow_le_pow_left₀ (by linarith) hbase _
  have h3 : (1 + 2 * eulerKappa d radius radius' cap cap') ^ d ≤ cap / cap' := by
    rw [← hpow]; exact h1.trans h2
  calc (1 + 2 * eulerKappa d radius radius' cap cap') ^ d * cap' ≤ cap / cap' * cap' :=
        mul_le_mul_of_nonneg_right h3 hcap'.le
    _ = cap := by field_simp

/-- The multiplicative Cauchy disc of the Euler operator: it stays in the ball of radius
`ρ + (radius - radius') / 4` and raises the ratio argument by at most `1 + 2κ`. -/
lemma eulerShift_mem {d : ℕ} {radius radius' cap cap' ρ R : ℝ} (hr' : 0 < radius')
    (hr_lt : radius' < radius) (hcap' : 0 < cap') (hcap_lt : cap' < cap) (b : Fin 2)
    {q : ℂ} {ζ : Fin 5 → ℂ} (hρ : ρ ≤ radius') (hζ : ζ ∈ Metric.ball 0 ρ) (hR : 0 ≤ R)
    (hcq : ‖ζ 0‖ ^ d * R < cap' * ‖q‖) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) (2 * (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖))) :
    ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ) ∈
        Metric.ball 0 (ρ + (radius - radius') / 4) ∧
      ‖(ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d * R < cap * ‖q‖ := by
  have hκ : 0 < eulerKappa d radius radius' cap cap' := eulerKappa_pos hr' hr_lt hcap' hcap_lt
  have hκ_r := eulerKappa_le_rad d radius radius' cap cap'
  have hζ_lt : ‖ζ‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hζ_lt
  have hidx_lt : ‖ζ (headIdx b)‖ < ρ := (norm_le_pi_norm ζ _).trans_lt hζ_lt
  have ht_lt : ‖t‖ < 2 * (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖) := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have ht_rad : ‖t‖ < (radius - radius') / 4 := by
    have h1 : eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖ ≤
        (radius - radius') / (8 * radius') * radius' :=
      mul_le_mul hκ_r (hidx_lt.le.trans hρ) (norm_nonneg _)
        (div_nonneg (by linarith) (by positivity))
    have h2 : (radius - radius') / (8 * radius') * radius' = (radius - radius') / 8 := by
      field_simp
    linarith
  constructor
  · rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff (by linarith)).mpr fun l => ?_
    rw [pi_add_smul_single_eq_update]
    by_cases hli : l = headIdx b
    · rw [hli, Function.update_self]
      calc ‖ζ (headIdx b) + t‖ ≤ ‖ζ (headIdx b)‖ + ‖t‖ := norm_add_le _ _
        _ < ρ + (radius - radius') / 4 := add_lt_add hidx_lt ht_rad
    · simp only [Function.update_of_ne hli]
      exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans_le (by linarith)
  · have hle : ‖(ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ)) 0‖ ≤
        (1 + 2 * eulerKappa d radius radius' cap cap') * ‖ζ 0‖ := by
      rw [pi_add_smul_single_eq_update, Function.update_apply]
      split_ifs with h
      · rw [← h] at ht_lt ⊢
        calc ‖ζ 0 + t‖ ≤ ‖ζ 0‖ + ‖t‖ := norm_add_le _ _
          _ ≤ (1 + 2 * eulerKappa d radius radius' cap cap') * ‖ζ 0‖ := by nlinarith
      · nlinarith [norm_nonneg (ζ 0)]
    have hpow : ‖(ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d ≤
        (1 + 2 * eulerKappa d radius radius' cap cap') ^ d * ‖ζ 0‖ ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle d
    have hcap_k := eulerKappa_cap (d := d) hr' hr_lt hcap' hcap_lt
    have hpos : 0 < (1 + 2 * eulerKappa d radius radius' cap cap') ^ d := by positivity
    calc ‖(ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d * R
        ≤ (1 + 2 * eulerKappa d radius radius' cap cap') ^ d * (‖ζ 0‖ ^ d * R) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow hR
      _ < (1 + 2 * eulerKappa d radius radius' cap cap') ^ d * (cap' * ‖q‖) :=
          mul_lt_mul_of_pos_left hcq hpos
      _ = ((1 + 2 * eulerKappa d radius radius' cap cap') ^ d * cap') * ‖q‖ := by ring
      _ ≤ cap * ‖q‖ := mul_le_mul_of_nonneg_right hcap_k (norm_nonneg _)

/-- Cauchy on the multiplicative disc: `‖ζ_b‖ ‖∂_{ζ_b} f‖ ≤ B / κ`. -/
lemma capNorm_fderiv_fringe_euler_le {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (P : CapPiece a d radius inner room spread cap) (b : Fin 2)
    {B : ℝ} (j : ℕ) (R : ℝ) {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner) (hqR : ‖q‖ < spread * R) (hζ : ζ ∈ Metric.ball 0 radius') (hw : w ∈ room)
    (hcap : ‖ζ 0‖ ^ d * R < cap' * ‖q‖)
    (hb : ∀ ζ' ∈ Metric.ball (0 : Fin 5 → ℂ) radius, ‖ζ' 0‖ ^ d * R < cap * ‖q‖ →
      ‖P.fringe j R q ζ' w‖ ≤ B) :
    ‖ζ (headIdx b)‖ *
        ‖fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single (headIdx b) 1, 0)‖ ≤
      B / eulerKappa d radius radius' cap cap' := by
  have hκ : 0 < eulerKappa d radius radius' cap cap' := eulerKappa_pos hr' hr_lt hcap' hcap_lt
  have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb ζ (Metric.ball_subset_ball hr_lt.le hζ)
    (hcap.trans_le (mul_le_mul_of_nonneg_right hcap_lt.le (norm_nonneg _))))
  by_cases h0 : ζ (headIdx b) = 0
  · rw [h0, norm_zero, zero_mul]; positivity
  · have hpos : 0 < ‖ζ (headIdx b)‖ := norm_pos_iff.mpr h0
    have hη : 0 < eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖ := mul_pos hκ hpos
    have hshift : ∀ t ∈ Metric.ball (0 : ℂ)
        (2 * (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖)),
        ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ) ∈ Metric.ball 0 radius ∧
          ‖(ζ + t • (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d * R < cap * ‖q‖ := by
      intro t ht
      obtain ⟨h1, h2⟩ := eulerShift_mem hr' hr_lt hcap' hcap_lt b le_rfl hζ hR.le hcap ht
      exact ⟨Metric.ball_subset_ball (by linarith) h1, h2⟩
    have hfd := norm_fderiv_apply_le_of_ball
      (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (p := (q, ζ, w)) (v := ((0 : ℂ), (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ),
        (0 : ComplexSpace a))) hη
      (fun t ht => (P.fringe_analytic j R
        ((q, ζ, w) + t • ((0 : ℂ), (Pi.single (headIdx b) (1 : ℂ) : Fin 5 → ℂ),
          (0 : ComplexSpace a)))
        ⟨by simpa using hq, by simpa using hqR, by simpa using (hshift t ht).1, by simpa using hw,
          by simpa using (hshift t ht).2⟩).differentiableAt)
      (fun t ht => by simpa using hb _ (hshift t ht).1 (hshift t ht).2)
    calc ‖ζ (headIdx b)‖ * ‖_‖
        ≤ ‖ζ (headIdx b)‖ * (B / (eulerKappa d radius radius' cap cap' * ‖ζ (headIdx b)‖)) :=
          mul_le_mul_of_nonneg_left hfd (norm_nonneg _)
      _ = B / eulerKappa d radius radius' cap cap' := by
          field_simp

def CapPiece.profileEuler {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap cap' : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (hcap' : 0 < cap') (hcap_lt : cap' < cap)
    (b : Fin 2) (c : ℂ) (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius' inner room spread cap' where
  fringe j R q ζ w :=
    c * ζ (headIdx b) *
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single (headIdx b) 1, 0)
  formal jQ jq κ w := c * ((κ (headIdx b) : ℕ) : ℂ) * P.formal jQ jq κ w
  infinite jQ α q ζ' w := c * ((α b : ℕ) : ℂ) * P.infinite jQ α q ζ' w
  fringe_analytic j R := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => c * p.2.1 (headIdx b))
        {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room ∧
          ‖p.2.1 0‖ ^ d * R < cap' * ‖p.1‖} :=
      analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord (headIdx b) _)
    exact hlin_an.mul ((capAnalyticOnNhd_fderiv_fringe_zeta hr_lt P (headIdx b) j R).mono
      fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
        hp.2.2.2.2.trans_le (mul_le_mul_of_nonneg_right hcap_lt.le (norm_nonneg _))⟩)
  fringe_gevrey := by
    have hκ : 0 < eulerKappa d radius radius' cap cap' := eulerKappa_pos hr' hr_lt hcap' hcap_lt
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let K : ℝ := max 1 ((‖c‖ + 1) / eulerKappa d radius radius' cap cap')
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hfd := capNorm_fderiv_fringe_euler_le hr' hr_lt hsp hcap' hcap_lt P b j R hq hqR hζ hw
      hcap (fun ζ' hζ' hc' => hb j R q ζ' w hq hqR hζ' hw hc')
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖ζ (headIdx b)‖ * ‖_‖
        = ‖c‖ * (‖ζ (headIdx b)‖ * ‖fderiv ℂ
            (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
            (q, ζ, w) (0, Pi.single (headIdx b) 1, 0)‖) := by ring
      _ ≤ (‖c‖ + 1) * (G ^ (j + 1) * (j.factorial : ℝ) / eulerKappa d radius radius' cap cap') :=
          mul_le_mul (by linarith) hfd (by positivity) (by positivity)
      _ = ((‖c‖ + 1) / eulerKappa d radius radius' cap cap') * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 _).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ := analyticOnNhd_const.mul (P.formal_analytic jQ jq κ)
  formal_bound := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := headIdx b
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K_rad : ℝ := 1 / (1 - radius' / radius)
    have hK_rad_pos : 0 < K_rad :=
      div_pos one_pos (sub_pos.mpr ((div_lt_one hr).mpr hr_lt))
    let M_f : ℝ := (‖c‖ + 1) * K_rad
    let K : ℝ := max 1 M_f
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    let E : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
    have hk_le : κ idx ≤ (∑ l, κ l) + 1 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)).trans (Nat.le_succ _)
    have hrad := nat_succ_div_two_radius_pow_le hr' hr_lt hk_le
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc ‖c‖ * (κ idx : ℝ) * ‖P.formal jQ jq κ w‖
        ≤ ‖c‖ * (κ idx : ℝ) * (E / (2 * radius) ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left (hb jQ jq κ w hw) (by positivity)
      _ = (‖c‖ * E) * ((κ idx : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
      _ ≤ (‖c‖ * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left hrad (by dsimp [E]; positivity)
      _ = (‖c‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
      _ ≤ M_f * (E / (2 * radius') ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_right (by dsimp [M_f]; nlinarith [hK_rad_pos])
            (by dsimp [E]; positivity)
      _ ≤ K ^ (jQ + jq + 1) * (E / (2 * radius') ^ (∑ l, κ l)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp [E]; positivity)
          exact (le_max_right 1 M_f).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
      _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius') ^ (∑ l, κ l) := by dsimp [E]; rw [mul_pow]; ring
  inner_formal := by
    let idx : Fin 5 := headIdx b
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hκ : 0 < eulerKappa d radius radius' cap cap' := eulerKappa_pos hr' hr_lt hcap' hcap_lt
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨dec, C, hdec, hC, hb⟩ := hif p hp hp_le
    refine ⟨dec, (‖c‖ + 1) * C / eulerKappa d radius radius' cap cap', hdec, by positivity,
      fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) (Metric.ball 0 (4 * η)) ∧
        (c * ζ idx) *
          deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) 0 =
          chargeSeries (fun κ => c * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ := by
      intro jq
      obtain ⟨han, hder⟩ := chargeSeries_linear_deriv_coord idx 0 c hr' hr_lt
        (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
        hζ (fun κ => hfb jQ jq κ w hw)
      refine ⟨han, ?_⟩
      simpa using hder
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    by_cases h0 : ζ idx = 0
    · have hterm : ∀ jq : ℕ,
          chargeSeries (fun κ => c * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ = 0 := by
        intro jq
        rw [← (hser jq).2, h0]
        ring
      have hzero : c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => c * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq =
            0 := by
        simp only [hterm, zero_mul, Finset.sum_const_zero, h0, mul_zero, sub_zero]
      change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
      rw [hzero, norm_zero]
      positivity
    have hpos : 0 < ‖ζ idx‖ := norm_pos_iff.mpr h0
    let η_a : ℝ := eulerKappa d radius radius' cap cap' * ‖ζ idx‖
    have hη_a : 0 < η_a := mul_pos hκ hpos
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hη_le : η_a ≤ η := by
      have h1 : eulerKappa d radius radius' cap cap' * ‖ζ idx‖ ≤
          (radius - radius') / (8 * radius') * radius' :=
        mul_le_mul (eulerKappa_le_rad d radius radius' cap cap')
          ((norm_le_pi_norm ζ idx).trans hζ_lt.le) (norm_nonneg _)
          (div_nonneg (by linarith) (by positivity))
      have h2 : (radius - radius') / (8 * radius') * radius' = (radius - radius') / 8 := by
        field_simp
      dsimp only [η_a, η]
      linarith
    have hsub : Metric.ball (0 : ℂ) (2 * η_a) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    have hshift : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
        ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) ∈ Metric.ball 0 radius ∧
          ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d * R < cap * ‖q‖ := by
      intro t ht
      obtain ⟨h1, h2⟩ := eulerShift_mem hr' hr_lt hcap' hcap_lt b le_rfl hζ hR.le hcap ht
      exact ⟨Metric.ball_subset_ball (by linarith) h1, h2⟩
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + t • Pi.single idx 1) * q⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
          ⟨hq, hqR, (hshift t ht).1, hw, (hshift t ht).2⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
          (0, Pi.single idx 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + u • Pi.single idx 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η_a)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t (hsub ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η_a) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c * ζ idx) * deriv g 0 =
        c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => c * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (ζ + u • Pi.single idx 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (Function.update ζ idx (ζ idx + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
    have hcauchy := norm_deriv_le_of_doubled_ball hη_a hg_diff
      (fun t ht => hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR (hshift t ht).1 hw (hshift t ht).2
        J hJ1 hJ2)
      (Metric.mem_ball_self hη_a)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul, norm_mul]
    calc ‖c‖ * ‖ζ idx‖ * ‖deriv g 0‖
        ≤ (‖c‖ + 1) * ‖ζ idx‖ *
            ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) / η_a) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hpos.le) hcauchy (norm_nonneg _)
            (by positivity)
      _ = ((‖c‖ + 1) * C / eulerKappa d radius radius' cap cap') * G ^ (jQ + 1) *
            (jQ.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) := by
          dsimp only [η_a]
          field_simp
  infinite_analytic jQ α :=
    analyticOnNhd_const.mul ((P.infinite_analytic jQ α).mono
      (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.ball_subset_ball hr_lt.le) Subset.rfl)))
  infinite_anchor := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := headIdx b
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let κ_r : ℝ := eulerKappa d radius radius' cap cap'
    have hκ_r : 0 < κ_r := eulerKappa_pos hr' hr_lt hcap' hcap_lt
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    let C' : ℝ := (‖c‖ + 1) * (2 : ℝ) ^ N / κ_r * C
    have hC' : 0 < C' := by dsimp [C']; positivity
    refine ⟨C', hC', fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hmax_nn : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    by_cases hζ0 : ζ idx = 0
    · obtain ⟨d_val, _, _, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_euler b c N (P.infinite jQ) q ζ w
      have hzero : c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          chargeProfileSum N (fun α q' ζ' w' => c * ((α b : ℕ) : ℂ) * P.infinite jQ α q' ζ' w')
            q ζ w = 0 := by
        rw [← hprof_id, hζ0]; ring
      change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
      rw [hzero, norm_zero]
      positivity
    · have hnorm_pos : 0 < ‖ζ idx‖ := norm_pos_iff.mpr hζ0
      have hζ_lt : ‖ζ‖ < radius' / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hidx_lt : ‖ζ idx‖ < radius' / 2 := (norm_le_pi_norm ζ idx).trans_lt hζ_lt
      have hidx_le_max : ‖ζ idx‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := by
        fin_cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      let η_a : ℝ := κ_r * ‖ζ idx‖
      have hη_a : 0 < η_a := mul_pos hκ_r hnorm_pos
      have h2η_le_norm : 2 * η_a ≤ ‖ζ idx‖ := by
        have : κ_r ≤ 1 / 2 := (eulerKappa_le_quarter d radius radius' cap cap').trans (by norm_num)
        dsimp [η_a]; nlinarith
      have h2η_lt_rad : 2 * η_a < (radius - radius') / 2 := by
        have h1 : κ_r ≤ (radius - radius') / (4 * radius') :=
          (eulerKappa_le_rad d radius radius' cap cap').trans
            (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
        calc 2 * η_a = 2 * κ_r * ‖ζ idx‖ := by dsimp [η_a]; ring
          _ ≤ 2 * ((radius - radius') / (4 * radius')) * (radius' / 2) := by
              have := mul_le_mul h1 hidx_lt.le hnorm_pos.le
                (div_nonneg (sub_nonneg.mpr hr_lt.le) (by positivity))
              linarith
          _ = (radius - radius') / 4 := by field_simp [hr'.ne']
          _ < (radius - radius') / 2 := by linarith
      have hζ_half : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ζ + t • Pi.single idx (1 : ℂ) ∈ Metric.ball 0 (radius / 2) := by
        intro t ht
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        refine (pi_norm_lt_iff (half_pos hr)).mpr fun l => ?_
        rw [pi_add_smul_single_eq_update]
        by_cases hli : l = idx
        · rw [hli, Function.update_self]
          calc ‖ζ idx + t‖ ≤ ‖ζ idx‖ + ‖t‖ := norm_add_le _ _
            _ < radius' / 2 + 2 * η_a := add_lt_add hidx_lt ht
            _ < radius / 2 := by linarith
        · simp only [Function.update_of_ne hli]
          exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans (by linarith)
      obtain ⟨d_val, hprof_an, hprof_hd0, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_euler b c N (P.infinite jQ) q ζ w
      let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
        chargeProfileSum N (P.infinite jQ) q (ζ + t • Pi.single idx 1) w
      have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
            (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
        intro t ht
        have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
          (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
            ⟨hq, hqR, Metric.ball_subset_ball (half_le_self hr.le) (hζ_half t ht),
              hw, (eulerShift_mem hr' hr_lt hcap' hcap_lt b (half_le_self hr'.le) hζ hR.le hcap
                ht).2⟩).differentiableAt
        have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
            (0, Pi.single idx 1, 0) t :=
          hasDerivAt_prodMk (hasDerivAt_const t q)
            (hasDerivAt_prodMk
              (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
              (hasDerivAt_const t w))
        exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η_a)) := fun t ht =>
        ((hfr_hd t ht).differentiableAt.sub
          (hprof_an t).differentiableAt).differentiableWithinAt
      have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ‖g t‖ ≤ C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) := by
        intro t ht
        have ht_lt : ‖t‖ < 2 * η_a := by simpa [Metric.mem_ball, dist_zero_right] using ht
        have ht_max : ‖t‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := ht_lt.le.trans (h2η_le_norm.trans hidx_le_max)
        have hmax_t :
            max ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1‖ ≤
              2 * max ‖ζ 0‖ ‖ζ 1‖ := by
          refine max_le ?_ ?_
          · calc ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ≤ ‖ζ 0‖ + ‖t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 0‖ := by
                  simpa using norm_add_le (ζ 0) (t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 0)
              _ ≤ max ‖ζ 0‖ ‖ζ 1‖ + ‖t‖ := by
                  refine add_le_add (le_max_left _ _) ?_
                  rw [norm_mul]
                  have : ‖(Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 0‖ ≤ 1 := by
                    by_cases h0 : (0 : Fin 5) = idx <;> simp [h0]
                  exact mul_le_of_le_one_right (norm_nonneg t) this
              _ ≤ 2 * max ‖ζ 0‖ ‖ζ 1‖ := by linarith
          · calc ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1‖
                ≤ ‖ζ 1‖ + ‖t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 1‖ := by
                  simpa using norm_add_le (ζ 1) (t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 1)
              _ ≤ max ‖ζ 0‖ ‖ζ 1‖ + ‖t‖ := by
                  refine add_le_add (le_max_right _ _) ?_
                  rw [norm_mul]
                  have : ‖(Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 1‖ ≤ 1 := by
                    by_cases h1 : (1 : Fin 5) = idx <;> simp [h1]
                  exact mul_le_of_le_one_right (norm_nonneg t) this
              _ ≤ 2 * max ‖ζ 0‖ ‖ζ 1‖ := by linarith
        have hb_t := hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR (hζ_half t ht) hw
          (eulerShift_mem hr' hr_lt hcap' hcap_lt b (half_le_self hr'.le) hζ hR.le hcap ht).2
        refine hb_t.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hpow1 :
            max ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1‖ ^ N ≤
              (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by
          calc _ ≤ (2 * max ‖ζ 0‖ ‖ζ 1‖) ^ N := pow_le_pow_left₀ (by positivity) hmax_t N
            _ = (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := mul_pow _ _ _
        have hpow2 : R⁻¹ ^ N ≤ (2 : ℝ) ^ N * R⁻¹ ^ N := by
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
          simpa using mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ R⁻¹ ^ N)
        linarith
      have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η_a) := Metric.mem_ball_self (by positivity)
      have h1_0 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have htarget : c * ζ idx * deriv g 0 =
          c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
            chargeProfileSum N
              (fun α q' ζ' w' => c * ((α b : ℕ) : ℂ) * P.infinite jQ α q' ζ' w') q ζ w := by
        have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - d_val :=
          (h1_0.sub hprof_hd0).deriv
        rw [hd0, mul_sub, hprof_id]
      have hcauchy := norm_deriv_le_of_doubled_ball hη_a hg_diff hg_bound
        (Metric.mem_ball_self hη_a)
      have hnorm_eq := congrArg norm htarget.symm
      change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
      rw [hnorm_eq, norm_mul, norm_mul]
      calc ‖c‖ * ‖ζ idx‖ * ‖deriv g 0‖
          ≤ (‖c‖ + 1) * ‖ζ idx‖ *
              ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N))) / (κ_r * ‖ζ idx‖)) := by
            refine mul_le_mul ?_ hcauchy (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
        _ = C' * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
              (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
            dsimp [C']
            field_simp [hκ_r.ne', hnorm_pos.ne']
  infinite_formal α := by
    let idx : Fin 5 := headIdx b
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    let M_α : ℝ := ‖c‖ * (α b : ℝ) + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_α * C, hd, by dsimp [M_α]; positivity,
      fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hidx_eq : ∀ κ' : Fin 3 → ℕ,
        (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx = α b := by
      intro κ'; fin_cases b <;> rfl
    have hfactor : c * ((α b : ℕ) : ℂ) * P.infinite jQ α q ζ' w -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              c * (((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx : ℕ) : ℂ) *
                P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
        (c * ((α b : ℕ) : ℂ)) * (P.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
              ζ' * q⁻¹ ^ jq) := by
      simp_rw [hidx_eq, ← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hmc : ‖c * ((α b : ℕ) : ℂ)‖ ≤ M_α := by
      rw [norm_mul, Complex.norm_natCast]
      dsimp [M_α]; linarith
    calc ‖c * ((α b : ℕ) : ℂ)‖ * ‖_‖
        ≤ M_α * (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
          mul_le_mul hmc
            (hb jQ q ζ' w hq (Metric.ball_subset_ball hr_lt.le hζ') hw J hJ1 hJ2)
            (norm_nonneg _) (by positivity)
      _ = (M_α * C) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring


end WordJets

end Hilbert16.AdditiveB
