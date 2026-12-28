import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # The derivative of a capped kernel piece in the inner clock

Cauchy in the inner clock on discs of a fixed radius `δ`: for `‖q‖ > 1` and `|q' - q| < δ`,
`‖q'‖ > (1 - δ) ‖q‖`, so a cap `cap'` with `cap' / cap ≤ 1 - δ` at `q` gives the cap `cap` at `q'`.
Source: `06-additive.tex:1077–1078,1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- A cap ratio below `1 - δ` with `δ > 0` lowers the cap. -/
lemma capLe_of_shift {δ_in cap cap' : ℝ} (hcap_pos : 0 < cap) (hδ_in : 0 < δ_in)
    (hδ_cap : δ_in ≤ 1 - cap' / cap) : cap' ≤ cap := by
  have h1 : cap' / cap ≤ 1 := by linarith
  exact (div_le_one hcap_pos).mp h1

/-- The cap at a point of the inner-clock Cauchy disc. -/
lemma capShift_inner {d : ℕ} {spread spread' δ_in cap cap' : ℝ} (hcap_pos : 0 < cap)
    (hδ_in : 0 < δ_in) (hδ_cap : δ_in ≤ 1 - cap' / cap) {inner' : Set ℂ}
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖) (v_q : ℂ) {q : ℂ} (hq : q ∈ inner') {R : ℝ}
    {ζ : Fin 5 → ℂ} (hcq : ‖ζ 0‖ ^ d * R < cap' * ‖q‖) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) (2 * derivInnerEta spread spread' δ_in v_q)) :
    ‖ζ 0‖ ^ d * R < cap * ‖q + t * v_q‖ := by
  have htv := derivInner_tv_lt (spread := spread) (spread' := spread') (δ_in := δ_in) v_q ht
  have hmin : min δ_in ((spread - spread') / (2 * spread')) ≤ δ_in := min_le_left _ _
  have h1 : ‖t * v_q‖ < δ_in := by
    have := lt_of_lt_of_le htv (min_le_left _ _)
    linarith
  have hq1 := hin_gt q hq
  have hlow : ‖q‖ ≤ ‖q + t * v_q‖ + ‖t * v_q‖ := by
    simpa using norm_sub_le (q + t * v_q) (t * v_q)
  have hc' : cap' ≤ cap - cap * δ_in := by
    have h2 : cap' / cap ≤ 1 - δ_in := by linarith
    have h3 := (div_le_iff₀ hcap_pos).mp h2
    linarith
  have hkey : cap' * ‖q‖ < cap * ‖q + t * v_q‖ := by
    have h4 : cap * (‖q‖ - δ_in) < cap * ‖q + t * v_q‖ :=
      mul_lt_mul_of_pos_left (by linarith) hcap_pos
    have h5 : cap' * ‖q‖ ≤ cap * (‖q‖ - δ_in) := by
      have h6 : 0 ≤ (cap - cap') * (‖q‖ - 1) :=
        mul_nonneg (by nlinarith) (by linarith)
      nlinarith
    linarith
  exact hcq.trans hkey

def CapPiece.derivInner {a d : ℕ} {radius : ℝ} {inner inner' : Set ℂ}
    {room : Set (ComplexSpace a)} {spread spread' δ_in cap cap' : ℝ}
    (hr : 0 < radius) (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖) (hcap_pos : 0 < cap) (hδ_cap : δ_in ≤ 1 - cap' / cap)
    (v_q : ℂ) (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius inner' room spread' cap' where
  fringe j R q ζ w :=
    fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) (v_q, 0, 0)
  formal jQ jq κ w :=
    if jq = 0 then 0 else -((jq - 1 : ℕ) : ℂ) * v_q * P.formal jQ (jq - 1) κ w
  infinite jQ α q ζ' w :=
    fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
      (q, ζ', w) (v_q, 0, 0)
  fringe_analytic j R :=
    ((ContinuousLinearMap.apply ℂ ℂ (v_q, (0 : Fin 5 → ℂ), (0 : ComplexSpace a))).comp_analyticOnNhd
      (P.fringe_analytic j R).fderiv).mono fun p hp => by
      have hR : 0 < R := pos_of_norm_lt_mul hsp' hp.2.1
      exact ⟨hin_ball p.1 hp.1 (Metric.mem_ball_self hδ_in),
        hp.2.1.trans (mul_lt_mul_of_pos_right hsp_lt hR), hp.2.2.1, hp.2.2.2.1,
        hp.2.2.2.2.trans_le (mul_le_mul_of_nonneg_right (capLe_of_shift hcap_pos hδ_in hδ_cap)
          (norm_nonneg _))⟩
  fringe_gevrey := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hqR_mem : ∀ q ∈ inner', ∀ R : ℝ, ‖q‖ < spread' * R →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖q + t * v_q‖ < spread * R :=
      fun _ hq _ hqR _ ht => derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let K : ℝ := max 1 (1 / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hfd := norm_fderiv_apply_le_of_ball
      (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (p := (q, ζ, w)) (v := (v_q, 0, 0)) hη
      (fun t ht => (P.fringe_analytic j R ((q, ζ, w) + t • (v_q, (0 : Fin 5 → ℂ), (0 : ComplexSpace a)))
        ⟨by simpa using (hq_mem q hq t ht).1, by simpa using hqR_mem q hq R hqR t ht,
          by simpa using hζ, by simpa using hw, by simpa using (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht)⟩).differentiableAt)
      (fun t ht => hb j R _ _ _ (by simpa using (hq_mem q hq t ht).1)
        (by simpa using hqR_mem q hq R hqR t ht) (by simpa using hζ) (by simpa using hw)
        (by simpa using (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht)))
    calc ‖_‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) / η := hfd
      _ = (1 / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (1 / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ := by
    rcases jq with _ | m
    · simp only [ite_true]; exact analyticOnNhd_const
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      exact analyticOnNhd_const.mul (P.formal_analytic jQ m κ)
  formal_bound := by
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K : ℝ := max 1 (‖v_q‖ + 1)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * max 1 G, by positivity, fun jQ jq κ w hw => ?_⟩
    rcases jq with _ | m
    · simp only [ite_true, norm_zero]; positivity
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast]
      let G₁ : ℝ := max 1 G
      have hG₁1 : 1 ≤ G₁ := le_max_left _ _
      have hm_fac : (m : ℝ) * (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        have hnat : m * m.factorial ≤ (m + 1).factorial := by
          rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (Nat.le_succ m)
        exact_mod_cast hnat
      have hpow_le : ‖v_q‖ * G ^ (jQ + m + 1) ≤ (K * G₁) ^ (jQ + (m + 1) + 1) := by
        have hvK : ‖v_q‖ ≤ K ^ (jQ + (m + 1) + 1) :=
          (by linarith [le_max_right 1 (‖v_q‖ + 1)] : ‖v_q‖ ≤ K).trans
            (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
        have hGG₁ : G ^ (jQ + m + 1) ≤ G₁ ^ (jQ + (m + 1) + 1) :=
          (pow_le_pow_left₀ hG.le (le_max_right 1 G) _).trans
            (pow_le_pow_right₀ hG₁1 (by omega))
        calc ‖v_q‖ * G ^ (jQ + m + 1)
            ≤ K ^ (jQ + (m + 1) + 1) * G₁ ^ (jQ + (m + 1) + 1) :=
              mul_le_mul hvK hGG₁ (by positivity) (by positivity)
          _ = (K * G₁) ^ (jQ + (m + 1) + 1) := (mul_pow _ _ _).symm
      calc (m : ℝ) * ‖v_q‖ * ‖P.formal jQ m κ w‖
          ≤ (m : ℝ) * ‖v_q‖ *
              (G ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ) /
                (2 * radius) ^ (∑ i, κ i)) :=
            mul_le_mul_of_nonneg_left (hb jQ m κ w hw) (by positivity)
        _ = (‖v_q‖ * G ^ (jQ + m + 1)) * (jQ.factorial : ℝ) * ((m : ℝ) * (m.factorial : ℝ)) /
              (2 * radius) ^ (∑ i, κ i) := by ring
        _ ≤ (K * G₁) ^ (jQ + (m + 1) + 1) * (jQ.factorial : ℝ) * ((m + 1).factorial : ℝ) /
              (2 * radius) ^ (∑ i, κ i) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ hm_fac (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
  inner_formal := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hqR_mem : ∀ q ∈ inner', ∀ R : ℝ, ‖q‖ < spread' * R →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖q + t * v_q‖ < spread * R :=
      fun _ hq _ hqR _ ht => derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G_if, p₀, hG_if, hp₀, hif⟩ := P.inner_formal
    let G_max : ℝ := max 1 (max G_f G_if)
    have hG_max1 : 1 ≤ G_max := le_max_left _ _
    have hG_max_pos : 0 < G_max := by positivity
    let p₀' : ℝ := min ((5 / 6) * p₀) (1 / (2 * G_max))
    have hp₀' : 0 < p₀' := lt_min (by positivity) (by positivity)
    refine ⟨G_max, p₀', hG_max_pos, hp₀', fun p hp hp_le => ?_⟩
    have hp_56 : p ≤ (5 / 6) * p₀ := hp_le.trans (min_le_left _ _)
    have hp_G : p ≤ 1 / (2 * G_max) := hp_le.trans (min_le_right _ _)
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif ((4 / 5) * p) (by positivity) (by linarith)
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif ((6 / 5) * p) (by positivity) (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let d' : ℝ := min ((19 / 20) * min d₁ d₂) (Real.log 2 / 2 * p)
    have hd' : 0 < d' := lt_min (mul_pos (by norm_num) (lt_min hd₁ hd₂)) (by positivity)
    let C' : ℝ := max C₁ C₂ / η + 32 * (‖v_q‖ + 1)
    have hC' : 0 < C' := add_pos (div_pos (lt_max_of_lt_left hC₁) hη) (by positivity)
    refine ⟨d', C', hd', hC', fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    let S : ℕ → ℂ := fun jq => chargeSeries (fun κ => P.formal jQ jq κ w) ζ
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R (q + t * v_q) ζ w -
      ∑ jq ∈ Finset.range J, S jq * (q + t * v_q)⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q + t * v_q, ζ, w) (v_q, 0, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q + t * v_q, ζ, w) :=
        (P.fringe_analytic jQ R (q + t * v_q, ζ, w)
          ⟨(hq_mem q hq t ht).1, hqR_mem q hq R hqR t ht, hζ, hw,
            (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht)⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ, w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t ζ) (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J, S jq * (q + u * v_q)⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => analyticAt_const.mul ?_
      exact ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).inv
        (hq_mem q hq t ht).2.2.2).pow jq
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t ht).differentiableAt).differentiableWithinAt
    have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖g t‖ ≤ max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
      intro t ht
      obtain ⟨hq_in, hlo, hhi, _⟩ := hq_mem q hq t ht
      have hqR_t := hqR_mem q hq R hqR t ht
      have hG_le : G_if ^ (jQ + 1) ≤ G_max ^ (jQ + 1) :=
        pow_le_pow_left₀ hG_if.le ((le_max_right G_f G_if).trans (le_max_right 1 _)) _
      rcases admissible_two_proportions hp hlo hhi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
      · have hb_t := hb₁ jQ R (q + t * v_q) ζ w hq_in hqR_t hζ hw (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht) J ha1 ha2
        have hexp : Real.exp (-(d₁ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₁ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_left d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₁ * ((19 / 20) * ‖q‖) ≤ d₁ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₁.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
      · have hb_t := hb₂ jQ R (q + t * v_q) ζ w hq_in hqR_t hζ hw (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht)
          J hb1_J hb2_J
        have hexp : Real.exp (-(d₂ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₂ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_right d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₂ * ((19 / 20) * ‖q‖) ≤ d₂ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₂.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have hq_ne : q ≠ 0 := by simpa using (hq_mem q hq 0 h0_2).2.2.2
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have hg_deriv0 : deriv g 0 =
        fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) -
          ∑ jq ∈ Finset.range J, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => S jq * (q + u * v_q)⁻¹ ^ jq)
        (fun jq => S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) 0
        (fun jq _ => (hasDerivAt_inv_pow_slice hq_ne v_q jq).const_mul (S jq))
      exact (h1.sub h2).deriv
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
    let S' : ℕ → ℂ := fun jq' => chargeSeries
      (fun κ => if jq' = 0 then 0 else -((jq' - 1 : ℕ) : ℂ) * v_q * P.formal jQ (jq' - 1) κ w) ζ
    have hS'0 : S' 0 = 0 := by simp [S', chargeSeries]
    have hS'_succ : ∀ jq : ℕ, S' (jq + 1) = -(jq : ℂ) * v_q * S jq := by
      intro jq
      dsimp [S', S]
      rw [← chargeSeries_const_mul]
    change ‖fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) - ∑ jq' ∈ Finset.range J, S' jq' * q⁻¹ ^ jq'‖ ≤ _
    rcases J with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hg_deriv0 ⊢
      rw [← hg_deriv0]
      calc ‖deriv g 0‖
          ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖))) / η := hcauchy
        _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖)) := by ring
        _ ≤ C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _))
              (Real.exp_nonneg _)
            dsimp [C']; linarith [norm_nonneg v_q]
    · have hsum_S' : (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          ∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
        rw [Finset.sum_range_succ', hS'0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun jq _ => ?_
        rw [hS'_succ]; ring
      have hsum_split : (∑ jq ∈ Finset.range (m + 1), S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) =
          (∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) +
            S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := Finset.sum_range_succ _ m
      have htarget : fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) -
            (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          deriv g 0 + S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := by
        rw [hg_deriv0, hsum_S', hsum_split]; ring
      have hSm_bound : ‖S m‖ ≤ 32 * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) := by
        have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
        rw [← h32]
        refine norm_chargeSeries_of_half_ball hr (by positivity) hζ fun κ => ?_
        have hGf_le : G_f ^ (jQ + m + 1) ≤ G_max ^ (jQ + m + 1) :=
          pow_le_pow_left₀ hG_f.le ((le_max_left G_f G_if).trans (le_max_right 1 _)) _
        refine (hfb jQ m κ w hw).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGf_le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hbnd_exp := gevrey_boundary_exp_bound m hq_pos hG_max1 hp hp_G hJ1 hJ2
      have hexp_d' : Real.exp (-((Real.log 2 / 2 * p) * ‖q‖)) ≤ Real.exp (-(d' * ‖q‖)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le))
      have hbterm : ‖S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1))‖ ≤
          (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv]
        have hv_le : ‖v_q‖ ≤ ‖v_q‖ + 1 := by linarith
        calc ‖S m‖ * ((m : ℝ) * ‖v_q‖ * ‖q‖⁻¹ ^ (m + 1))
            ≤ (32 * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ))) *
                ((m : ℝ) * (‖v_q‖ + 1) * ‖q‖⁻¹ ^ (m + 1)) := by
              refine mul_le_mul hSm_bound ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg m)) (by positivity)
          _ = (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (G_max ^ m * (m : ℝ) * (m.factorial : ℝ) * ‖q‖⁻¹ ^ (m + 1)) := by
              have hpow_add : G_max ^ (jQ + m + 1) = G_max ^ (jQ + 1) * G_max ^ m := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_add]; ring
          _ ≤ (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) :=
              mul_le_mul_of_nonneg_left (hbnd_exp.trans hexp_d') (by positivity)
      rw [htarget]
      calc ‖deriv g 0 + _‖ ≤ ‖deriv g 0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) +
              (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) := by
            refine add_le_add ?_ hbterm
            calc ‖deriv g 0‖
                ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖))) / η := hcauchy
              _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖)) := by ring
        _ = C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            dsimp [C']; ring
  infinite_analytic jQ α :=
    ((ContinuousLinearMap.apply ℂ ℂ (v_q, (0 : Fin 3 → ℂ), (0 : ComplexSpace a))).comp_analyticOnNhd
      (P.infinite_analytic jQ α).fderiv).mono
      (Set.prod_mono (fun q hq => hin_ball q hq (Metric.mem_ball_self hδ_in))
        (Set.prod_mono Subset.rfl Subset.rfl))
  infinite_anchor := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hqR_mem : ∀ q ∈ inner', ∀ R : ℝ, ‖q‖ < spread' * R →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖q + t * v_q‖ < spread * R :=
      fun _ hq _ hqR _ ht => derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨C / η, div_pos hC hη, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hζ_r : ζ ∈ Metric.ball 0 radius :=
      Metric.ball_subset_ball (half_le_self hr.le) hζ
    have htail_r : chargeTail ζ ∈ Metric.ball 0 radius := by
      rw [Metric.mem_ball, dist_zero_right] at hζ_r ⊢
      refine (pi_norm_lt_iff hr).mpr fun m => ?_
      fin_cases m <;> exact (norm_le_pi_norm ζ _).trans_lt hζ_r
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let G_inf : (Fin 2 → ℕ) → ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun α pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R (q + t * v_q) ζ w -
      chargeProfileSum N (P.infinite jQ) (q + t * v_q) ζ w
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q + t * v_q, ζ, w) (v_q, 0, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q + t * v_q, ζ, w) :=
        (P.fringe_analytic jQ R (q + t * v_q, ζ, w)
          ⟨(hq_mem q hq t ht).1, hqR_mem q hq R hqR t ht, hζ_r, hw,
            (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht)⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ, w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t ζ) (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hinf_hd : ∀ α : Fin 2 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.infinite jQ α (q + u * v_q) (chargeTail ζ) w)
          (fderiv ℂ (G_inf α) (q + t * v_q, chargeTail ζ, w) (v_q, 0, 0)) t := by
      intro α t ht
      have hd_inf : DifferentiableAt ℂ (G_inf α) (q + t * v_q, chargeTail ζ, w) :=
        (P.infinite_analytic jQ α (q + t * v_q, chargeTail ζ, w)
          ⟨(hq_mem q hq t ht).1, htail_r, hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, chargeTail ζ, w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t (chargeTail ζ)) (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
    have hprof_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) (q + u * v_q) ζ w)
          (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q + t * v_q, chargeTail ζ, w) (v_q, 0, 0) *
              ζ 0 ^ a₀ * ζ 1 ^ a₁) t := by
      intro t ht
      unfold chargeProfileSum
      refine hasDerivAt_finset_sum _ _ _ t fun a₀ _ => ?_
      refine hasDerivAt_finset_sum _ _ _ t fun a₁ _ => ?_
      exact ((hinf_hd ![a₀, a₁] t ht).mul_const (ζ 0 ^ a₀)).mul_const (ζ 1 ^ a₁)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
      fun t ht => ((hfr_hd t ht).sub (hprof_hd t ht)).differentiableAt.differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have hg_deriv0 : deriv g 0 =
        fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) -
          chargeProfileSum N (fun α q' ζ' w' =>
            fderiv ℂ (G_inf α) (q', ζ', w') (v_q, 0, 0)) q ζ w := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 : HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) (q + u * v_q) ζ w)
          (chargeProfileSum N (fun α q' ζ' w' =>
            fderiv ℂ (G_inf α) (q', ζ', w') (v_q, 0, 0)) q ζ w) 0 := by
        simpa [chargeProfileSum] using hprof_hd 0 h0_2
      exact (h1.sub h2).deriv
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R (q + t * v_q) ζ w (hq_mem q hq t ht).1 (hqR_mem q hq R hqR t ht) hζ hw
        (capShift_inner hcap_pos hδ_in hδ_cap hin_gt v_q hq hcap ht))
      (Metric.mem_ball_self hη)
    rw [hg_deriv0] at hcauchy
    calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
          (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) / η := hcauchy
      _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
          (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring
  infinite_formal α := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G_if, p₀, hG_if, hp₀, hif⟩ := P.infinite_formal α
    let G_max : ℝ := max 1 (max G_f G_if)
    have hG_max1 : 1 ≤ G_max := le_max_left _ _
    have hG_max_pos : 0 < G_max := by positivity
    let p₀' : ℝ := min ((5 / 6) * p₀) (1 / (2 * G_max))
    have hp₀' : 0 < p₀' := lt_min (by positivity) (by positivity)
    refine ⟨G_max, p₀', hG_max_pos, hp₀', fun p hp hp_le => ?_⟩
    have hp_56 : p ≤ (5 / 6) * p₀ := hp_le.trans (min_le_left _ _)
    have hp_G : p ≤ 1 / (2 * G_max) := hp_le.trans (min_le_right _ _)
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif ((4 / 5) * p) (by positivity) (by linarith)
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif ((6 / 5) * p) (by positivity) (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let d' : ℝ := min ((19 / 20) * min d₁ d₂) (Real.log 2 / 2 * p)
    have hd' : 0 < d' := lt_min (mul_pos (by norm_num) (lt_min hd₁ hd₂)) (by positivity)
    let K_α : ℝ := 8 / (2 * radius) ^ (α 0 + α 1)
    have hK_α : 0 < K_α := by dsimp [K_α]; positivity
    let C' : ℝ := max C₁ C₂ / η + K_α * (‖v_q‖ + 1)
    have hC' : 0 < C' := add_pos (div_pos (lt_max_of_lt_left hC₁) hη) (by positivity)
    refine ⟨d', C', hd', hC', fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    let S : ℕ → ℂ := fun jq =>
      chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ'
    let G_inf : ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.infinite jQ α (q + t * v_q) ζ' w -
      ∑ jq ∈ Finset.range J, S jq * (q + t * v_q)⁻¹ ^ jq
    have hinf_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.infinite jQ α (q + u * v_q) ζ' w)
          (fderiv ℂ G_inf (q + t * v_q, ζ', w) (v_q, 0, 0)) t := by
      intro t ht
      have hd_inf : DifferentiableAt ℂ G_inf (q + t * v_q, ζ', w) :=
        (P.infinite_analytic jQ α (q + t * v_q, ζ', w)
          ⟨(hq_mem q hq t ht).1, hζ', hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ', w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t ζ') (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J, S jq * (q + u * v_q)⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => analyticAt_const.mul ?_
      exact ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).inv
        (hq_mem q hq t ht).2.2.2).pow jq
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hinf_hd t ht).differentiableAt.sub
        (hsum_an t ht).differentiableAt).differentiableWithinAt
    have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖g t‖ ≤ max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
      intro t ht
      obtain ⟨hq_in, hlo, hhi, _⟩ := hq_mem q hq t ht
      have hG_le : G_if ^ (jQ + 1) ≤ G_max ^ (jQ + 1) :=
        pow_le_pow_left₀ hG_if.le ((le_max_right G_f G_if).trans (le_max_right 1 _)) _
      rcases admissible_two_proportions hp hlo hhi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
      · have hb_t := hb₁ jQ (q + t * v_q) ζ' w hq_in hζ' hw J ha1 ha2
        have hexp : Real.exp (-(d₁ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₁ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_left d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₁ * ((19 / 20) * ‖q‖) ≤ d₁ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₁.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
      · have hb_t := hb₂ jQ (q + t * v_q) ζ' w hq_in hζ' hw J hb1_J hb2_J
        have hexp : Real.exp (-(d₂ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₂ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_right d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₂ * ((19 / 20) * ‖q‖) ≤ d₂ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₂.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have hq_ne : q ≠ 0 := by simpa using (hq_mem q hq 0 h0_2).2.2.2
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have hg_deriv0 : deriv g 0 =
        fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0) -
          ∑ jq ∈ Finset.range J, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
      have h1 : HasDerivAt (fun u : ℂ => P.infinite jQ α (q + u * v_q) ζ' w)
          (fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0)) 0 := by
        simpa using hinf_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => S jq * (q + u * v_q)⁻¹ ^ jq)
        (fun jq => S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) 0
        (fun jq _ => (hasDerivAt_inv_pow_slice hq_ne v_q jq).const_mul (S jq))
      exact (h1.sub h2).deriv
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
    let S' : ℕ → ℂ := fun jq' => chargeSeries
      (fun κ' => if jq' = 0 then 0
        else -((jq' - 1 : ℕ) : ℂ) * v_q *
          P.formal jQ (jq' - 1) ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ'
    have hS'0 : S' 0 = 0 := by simp [S', chargeSeries]
    have hS'_succ : ∀ jq : ℕ, S' (jq + 1) = -(jq : ℂ) * v_q * S jq := by
      intro jq
      dsimp [S', S]
      rw [← chargeSeries_const_mul]
    change ‖fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0) - ∑ jq' ∈ Finset.range J, S' jq' * q⁻¹ ^ jq'‖ ≤ _
    rcases J with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hg_deriv0 ⊢
      rw [← hg_deriv0]
      calc ‖deriv g 0‖
          ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖))) / η := hcauchy
        _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖)) := by ring
        _ ≤ C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _))
              (Real.exp_nonneg _)
            dsimp [C']; linarith [mul_pos hK_α (by positivity : 0 < ‖v_q‖ + 1)]
    · have hsum_S' : (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          ∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
        rw [Finset.sum_range_succ', hS'0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun jq _ => ?_
        rw [hS'_succ]; ring
      have hsum_split : (∑ jq ∈ Finset.range (m + 1), S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) =
          (∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) +
            S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := Finset.sum_range_succ _ m
      have htarget : fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0) -
            (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          deriv g 0 + S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := by
        rw [hg_deriv0, hsum_S', hsum_split]; ring
      have hSm_bound : ‖S m‖ ≤ K_α * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) := by
        have h8 : (2 : ℝ) ^ 3 * ((G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) /
            (2 * radius) ^ (α 0 + α 1)) =
          K_α * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) := by
          dsimp [K_α]; norm_num; ring
        rw [← h8]
        refine norm_chargeSeries_of_half_ball hr (by positivity) hζ' fun κ' => ?_
        have hGf_le : G_f ^ (jQ + m + 1) ≤ G_max ^ (jQ + m + 1) :=
          pow_le_pow_left₀ hG_f.le ((le_max_left G_f G_if).trans (le_max_right 1 _)) _
        have hb_κ := hfb jQ m ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
        rw [sum_embedTail, pow_add (2 * radius), ← div_div] at hb_κ
        refine hb_κ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGf_le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hbnd_exp := gevrey_boundary_exp_bound m hq_pos hG_max1 hp hp_G hJ1 hJ2
      have hexp_d' : Real.exp (-((Real.log 2 / 2 * p) * ‖q‖)) ≤ Real.exp (-(d' * ‖q‖)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le))
      have hbterm : ‖S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1))‖ ≤
          (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv]
        have hv_le : ‖v_q‖ ≤ ‖v_q‖ + 1 := by linarith
        calc ‖S m‖ * ((m : ℝ) * ‖v_q‖ * ‖q‖⁻¹ ^ (m + 1))
            ≤ (K_α * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ))) *
                ((m : ℝ) * (‖v_q‖ + 1) * ‖q‖⁻¹ ^ (m + 1)) := by
              refine mul_le_mul hSm_bound ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg m)) (by positivity)
          _ = (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (G_max ^ m * (m : ℝ) * (m.factorial : ℝ) * ‖q‖⁻¹ ^ (m + 1)) := by
              have hpow_add : G_max ^ (jQ + m + 1) = G_max ^ (jQ + 1) * G_max ^ m := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_add]; ring
          _ ≤ (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) :=
              mul_le_mul_of_nonneg_left (hbnd_exp.trans hexp_d') (by positivity)
      rw [htarget]
      calc ‖deriv g 0 + _‖ ≤ ‖deriv g 0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) +
              (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) := by
            refine add_le_add ?_ hbterm
            calc ‖deriv g 0‖
                ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖))) / η := hcauchy
              _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖)) := by ring
        _ = C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            dsimp [C']; ring


end WordJets

end Hilbert16.AdditiveB
