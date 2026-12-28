import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapDerivTail
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # The shear of a capped kernel piece in the profile ratios

The operator `c ζ_0 ∂_{ζ_1}` on a capped kernel piece: its Cauchy discs move `ζ 1` only, so the
cap passes through. Source: `06-additive.tex:1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

lemma fin5_one_ne_zero : (1 : Fin 5) ≠ 0 := by decide

def CapPiece.profileShear {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (c : ℂ) (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius' inner room spread cap where
  fringe j R q ζ w :=
    c * ζ 0 *
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single 1 1, 0)
  formal jQ jq κ w :=
    if κ 0 = 0 then 0
    else c * ((κ 1 + 1 : ℕ) : ℂ) *
      P.formal jQ jq (Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)) w
  infinite jQ α q ζ' w :=
    if α 0 = 0 then 0
    else c * ((α 1 + 1 : ℕ) : ℂ) * P.infinite jQ ![α 0 - 1, α 1 + 1] q ζ' w
  fringe_analytic j R := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => c * p.2.1 0)
        {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room ∧
          ‖p.2.1 0‖ ^ d * R < cap * ‖p.1‖} :=
      analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord 0 _)
    exact hlin_an.mul (capAnalyticOnNhd_fderiv_fringe_zeta hr_lt P 1 j R)
  fringe_gevrey := by
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M_c : ℝ := ‖c‖ * radius' + 1
    let K : ℝ := max 1 (M_c / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c‖ * ‖ζ 0‖ ≤ M_c := by
      have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ 0).trans hζ_lt.le) (norm_nonneg c)
      dsimp [M_c]; linarith
    have hfd := capNorm_fderiv_fringe_zeta_le hr' hr_lt P 1 fin5_one_ne_zero j R hq hqR hζ hw
      hcap (fun ζ' hζ' hc' => hb j R q ζ' w hq hqR hζ' hw hc')
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖ζ 0‖ * ‖_‖
        ≤ M_c * (G ^ (j + 1) * (j.factorial : ℝ) / η) :=
          mul_le_mul hmc hfd (norm_nonneg _) (by positivity)
      _ = (M_c / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (M_c / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ := by
    split_ifs
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const.mul (P.formal_analytic jQ jq _)
  formal_bound := by
    have hr : 0 < radius := hr'.trans hr_lt
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K_rad : ℝ := 1 / (1 - radius' / radius)
    have hK_rad_pos : 0 < K_rad :=
      div_pos one_pos (sub_pos.mpr ((div_lt_one hr).mpr hr_lt))
    let M_f : ℝ := (‖c‖ + 1) * K_rad
    let K : ℝ := max 1 M_f
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    split_ifs with hκ0
    · simp only [norm_zero]; positivity
    · let E : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
      let κ' : Fin 5 → ℕ := Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)
      have hsum_eq : (∑ l, κ' l) = ∑ l, κ l := by
        dsimp [κ']
        simp [Fin.sum_univ_five]
        omega
      have hk_le : κ 1 + 1 ≤ (∑ l, κ l) + 1 :=
        Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)) 1
      have hrad := nat_succ_div_two_radius_pow_le hr' hr_lt hk_le
      have hb' := hb jQ jq κ' w hw
      rw [hsum_eq] at hb'
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖c‖ * ((κ 1 + 1 : ℕ) : ℝ) * ‖P.formal jQ jq κ' w‖
          ≤ ‖c‖ * ((κ 1 + 1 : ℕ) : ℝ) * (E / (2 * radius) ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = (‖c‖ * E) * (((κ 1 + 1 : ℕ) : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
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
    have hr : 0 < radius := hr'.trans hr_lt
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M_c : ℝ := ‖c‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c * ζ 0‖ ≤ M_c := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ 0).trans hζ_lt.le) (norm_nonneg c)
      dsimp [M_c]; linarith
    have hmargin : radius' + 4 * η < 2 * radius := by dsimp [η]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ 1 (ζ 1 + t))) (Metric.ball 0 (4 * η)) ∧
        (c * ζ 0) *
          deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ 1 (ζ 1 + t))) 0 =
          chargeSeries (fun κ =>
            if κ 0 = 0 then 0
            else c * ((κ 1 + 1 : ℕ) : ℂ) *
              P.formal jQ jq (Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)) w)
            ζ := by
      intro jq
      obtain ⟨han, hder⟩ := chargeSeries_slice_zeta (1 : Fin 5) hη
        (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
        (by positivity : 0 < 2 * radius) hζ hmargin (fun κ => hfb jQ jq κ w hw)
      refine ⟨han, ?_⟩
      rw [hder, mul_assoc, chargeSeries_mul_coord, chargeSeries_const_mul]
      unfold chargeSeries
      refine tsum_congr fun κ => ?_
      congr 1
      by_cases hκ0 : κ 0 = 0
      · simp [hκ0]
      · simp only [hκ0, ite_false]
        have h10 : Function.update κ 0 (κ 0 - 1) 1 = κ 1 :=
          Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0) _ _
        rw [h10, mul_assoc]
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single 1 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + t • Pi.single 1 1) * q⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single 1 1, w) (0, Pi.single 1 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single 1 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single 1 1, w)
          ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt 1 hζ (hsub_2_4 ht), hw,
            (capShift_zeta fin5_one_ne_zero t hcap)⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single 1 1, w))
          (0, Pi.single 1 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single (1 : Fin 5) (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + u • Pi.single 1 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c * ζ 0) * deriv g 0 =
        c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ =>
              if κ 0 = 0 then 0
              else c * ((κ 1 + 1 : ℕ) : ℂ) *
                P.formal jQ jq (Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)) w)
              ζ * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (ζ + u • Pi.single 1 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (Function.update ζ 1 (ζ 1 + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ 1 (ζ 1 + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R q (ζ + t • Pi.single 1 1) w hq hqR
        (zeta_shift_mem_ball hr' hr_lt 1 hζ (hsub_2_4 ht)) hw (capShift_zeta fin5_one_ne_zero t hcap) J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c * ζ 0‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
  infinite_analytic jQ α := by
    split_ifs
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const.mul ((P.infinite_analytic jQ _).mono
        (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.ball_subset_ball hr_lt.le) Subset.rfl)))
  infinite_anchor := by
    have hr : 0 < radius := hr'.trans hr_lt
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let κ_r : ℝ := min (1 / 2) ((radius - radius') / (4 * radius'))
    have hκ_r : 0 < κ_r := lt_min (by norm_num) (div_pos (sub_pos.mpr hr_lt) (by positivity))
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    let C' : ℝ := (‖c‖ + 1) * (2 : ℝ) ^ N / κ_r * C
    have hC' : 0 < C' := by dsimp [C']; positivity
    refine ⟨C', hC', fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hmax_nn : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    by_cases hζ0 : ζ 0 = 0
    · obtain ⟨d_val, _, _, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_shear c N (P.infinite jQ) q ζ w
      have hzero : c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
          chargeProfileSum N (fun α q' ζ' w' =>
            if α 0 = 0 then 0
            else c * ((α 1 + 1 : ℕ) : ℂ) *
              P.infinite jQ ![α 0 - 1, α 1 + 1] q' ζ' w') q ζ w = 0 := by
        rw [← hprof_id, hζ0]; ring
      change ‖c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - _‖ ≤ _
      rw [hzero, norm_zero]
      positivity
    · have hnorm_pos : 0 < ‖ζ 0‖ := norm_pos_iff.mpr hζ0
      have hζ_lt : ‖ζ‖ < radius' / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have h0_lt : ‖ζ 0‖ < radius' / 2 := (norm_le_pi_norm ζ 0).trans_lt hζ_lt
      have h0_le_max : ‖ζ 0‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_left _ _
      let η_a : ℝ := κ_r * ‖ζ 0‖
      have hη_a : 0 < η_a := mul_pos hκ_r hnorm_pos
      have h2η_le_norm : 2 * η_a ≤ ‖ζ 0‖ := by
        have : κ_r ≤ 1 / 2 := min_le_left _ _
        dsimp [η_a]; nlinarith
      have h2η_lt_rad : 2 * η_a < (radius - radius') / 2 := by
        have h1 : κ_r ≤ (radius - radius') / (4 * radius') := min_le_right _ _
        calc 2 * η_a = 2 * κ_r * ‖ζ 0‖ := by dsimp [η_a]; ring
          _ ≤ 2 * ((radius - radius') / (4 * radius')) * (radius' / 2) := by
              have := mul_le_mul h1 h0_lt.le hnorm_pos.le
                (div_nonneg (sub_nonneg.mpr hr_lt.le) (by positivity))
              linarith
          _ = (radius - radius') / 4 := by field_simp [hr'.ne']
          _ < (radius - radius') / 2 := by linarith
      have hζ_half : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ζ + t • Pi.single (1 : Fin 5) (1 : ℂ) ∈ Metric.ball 0 (radius / 2) := by
        intro t ht
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        refine (pi_norm_lt_iff (half_pos hr)).mpr fun l => ?_
        rw [pi_add_smul_single_eq_update]
        by_cases hli : l = 1
        · rw [hli, Function.update_self]
          calc ‖ζ 1 + t‖ ≤ ‖ζ 1‖ + ‖t‖ := norm_add_le _ _
            _ < radius' / 2 + 2 * η_a := add_lt_add ((norm_le_pi_norm ζ 1).trans_lt hζ_lt) ht
            _ < radius / 2 := by linarith
        · simp only [Function.update_of_ne hli]
          exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans (by linarith)
      obtain ⟨d_val, hprof_an, hprof_hd0, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_shear c N (P.infinite jQ) q ζ w
      let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single 1 1) w -
        chargeProfileSum N (P.infinite jQ) q (ζ + t • Pi.single 1 1) w
      have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
            (fderiv ℂ G_fr (q, ζ + t • Pi.single 1 1, w) (0, Pi.single 1 1, 0)) t := by
        intro t ht
        have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single 1 1, w) :=
          (P.fringe_analytic jQ R (q, ζ + t • Pi.single 1 1, w)
            ⟨hq, hqR, Metric.ball_subset_ball (half_le_self hr.le) (hζ_half t ht),
              hw, (capShift_zeta fin5_one_ne_zero t hcap)⟩).differentiableAt
        have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single 1 1, w))
            (0, Pi.single 1 1, 0) t :=
          hasDerivAt_prodMk (hasDerivAt_const t q)
            (hasDerivAt_prodMk
              (by simpa using ((hasDerivAt_id t).smul_const (Pi.single (1 : Fin 5) (1 : ℂ))).const_add ζ)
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
        have ht_max : ‖t‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := ht_lt.le.trans (h2η_le_norm.trans h0_le_max)
        have hmax_t :
            max ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1‖ ≤
              2 * max ‖ζ 0‖ ‖ζ 1‖ := by
          refine max_le ?_ ?_
          · have h0_eq : (ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by simp
            rw [h0_eq]
            linarith [le_max_left ‖ζ 0‖ ‖ζ 1‖, norm_nonneg (ζ 0)]
          · have h1_eq : (ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 + t := by
              simp
            rw [h1_eq]
            calc ‖ζ 1 + t‖ ≤ ‖ζ 1‖ + ‖t‖ := norm_add_le _ _
              _ ≤ max ‖ζ 0‖ ‖ζ 1‖ + max ‖ζ 0‖ ‖ζ 1‖ := add_le_add (le_max_right _ _) ht_max
              _ = 2 * max ‖ζ 0‖ ‖ζ 1‖ := by ring
        have hb_t := hb jQ R q (ζ + t • Pi.single 1 1) w hq hqR (hζ_half t ht) hw (capShift_zeta fin5_one_ne_zero t hcap)
        refine hb_t.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hpow1 :
            max ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1‖ ^ N ≤
              (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by
          calc _ ≤ (2 * max ‖ζ 0‖ ‖ζ 1‖) ^ N := pow_le_pow_left₀ (by positivity) hmax_t N
            _ = (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := mul_pow _ _ _
        have hpow2 : R⁻¹ ^ N ≤ (2 : ℝ) ^ N * R⁻¹ ^ N := by
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
          simpa using mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ R⁻¹ ^ N)
        linarith
      have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η_a) := Metric.mem_ball_self (by positivity)
      have h1_0 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have htarget : c * ζ 0 * deriv g 0 =
          c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
            chargeProfileSum N (fun α q' ζ' w' =>
              if α 0 = 0 then 0
              else c * ((α 1 + 1 : ℕ) : ℂ) *
                P.infinite jQ ![α 0 - 1, α 1 + 1] q' ζ' w') q ζ w := by
        have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - d_val :=
          (h1_0.sub hprof_hd0).deriv
        rw [hd0, mul_sub, hprof_id]
      have hcauchy := norm_deriv_le_of_doubled_ball hη_a hg_diff hg_bound
        (Metric.mem_ball_self hη_a)
      have hnorm_eq := congrArg norm htarget.symm
      change ‖c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - _‖ ≤ _
      rw [hnorm_eq, norm_mul, norm_mul]
      calc ‖c‖ * ‖ζ 0‖ * ‖deriv g 0‖
          ≤ (‖c‖ + 1) * ‖ζ 0‖ *
              ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N))) / (κ_r * ‖ζ 0‖)) := by
            refine mul_le_mul ?_ hcauchy (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
        _ = C' * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
              (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
            dsimp [C']
            field_simp [hκ_r.ne', hnorm_pos.ne']
  infinite_formal α := by
    by_cases hα0 : α 0 = 0
    · refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨1, 1, one_pos, one_pos,
        fun jQ q ζ' w _ _ _ J _ _ => ?_⟩⟩
      simp only [Matrix.cons_val_zero, hα0, ite_true, chargeSeries, zero_mul, tsum_zero,
        Finset.sum_const_zero, sub_self, norm_zero]
      positivity
    · obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal ![α 0 - 1, α 1 + 1]
      let M_α : ℝ := ‖c‖ * ((α 1 + 1 : ℕ) : ℝ) + 1
      refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
      obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
      refine ⟨d, M_α * C, hd, by dsimp [M_α]; positivity,
        fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
      have hupd_emb : ∀ κ' : Fin 3 → ℕ,
          Function.update (Function.update (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ)
            0 (α 0 - 1)) 1 (α 1 + 1) =
            ![α 0 - 1, α 1 + 1, κ' 0, κ' 1, κ' 2] := by
        intro κ'; funext l; fin_cases l <;> rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hα0, ite_false]
      simp_rw [hupd_emb]
      have hfactor : c * ((α 1 + 1 : ℕ) : ℂ) * P.infinite jQ ![α 0 - 1, α 1 + 1] q ζ' w -
            (∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' =>
                c * ((α 1 + 1 : ℕ) : ℂ) *
                  P.formal jQ jq ![α 0 - 1, α 1 + 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
          (c * ((α 1 + 1 : ℕ) : ℂ)) * (P.infinite jQ ![α 0 - 1, α 1 + 1] q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' =>
                P.formal jQ jq ![α 0 - 1, α 1 + 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) := by
        simp_rw [← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
      rw [hfactor, norm_mul]
      have hmc : ‖c * ((α 1 + 1 : ℕ) : ℂ)‖ ≤ M_α := by
        rw [norm_mul, Complex.norm_natCast]
        dsimp [M_α]; linarith
      calc ‖c * ((α 1 + 1 : ℕ) : ℂ)‖ * ‖_‖
          ≤ M_α * (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
            mul_le_mul hmc
              (hb jQ q ζ' w hq (Metric.ball_subset_ball hr_lt.le hζ') hw J hJ1 hJ2)
              (norm_nonneg _) (by positivity)
        _ = (M_α * C) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring


end WordJets

end Hilbert16.AdditiveB
