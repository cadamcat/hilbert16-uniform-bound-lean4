import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # The derivative of a capped kernel piece in a tail argument

Cauchy in one of the small arguments `ζ 2, ζ 3, ζ 4` (and, for the shear, `ζ 1`): the discs do not
move the ratio argument `ζ 0`, so the cap passes through.
Source: `06-additive.tex:1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

lemma tailIdx_ne_zero (m : Fin 3) : tailIdx m ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [tailIdx] at this

/-- A shift of a small argument other than `ζ 0` keeps the cap. -/
lemma capShift_zeta {d : ℕ} {cap R : ℝ} {q : ℂ} {ζ : Fin 5 → ℂ} {idx : Fin 5} (hidx : idx ≠ 0)
    (t : ℂ) (h : ‖ζ 0‖ ^ d * R < cap * ‖q‖) :
    ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖ ^ d * R < cap * ‖q‖ := by
  have h0 : (ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by
    simp [Ne.symm hidx]
  rw [h0]
  exact h

lemma capAnalyticOnNhd_fderiv_fringe_zeta {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ} (hr_lt : radius' < radius)
    (P : CapPiece a d radius inner room spread cap) (idx : Fin 5) (j : ℕ) (R : ℝ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        fderiv ℂ (fun qζw : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R qζw.1 qζw.2.1 qζw.2.2)
          p (0, Pi.single idx 1, 0))
      {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room ∧
          ‖p.2.1 0‖ ^ d * R < cap * ‖p.1‖} := by
  let L : ((ℂ × (Fin 5 → ℂ) × ComplexSpace a) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single idx (1 : ℂ), (0 : ComplexSpace a))
  have hbase : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        fderiv ℂ (fun qζw : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R qζw.1 qζw.2.1 qζw.2.2)
          p (0, Pi.single idx 1, 0))
      {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room ∧
          ‖p.2.1 0‖ ^ d * R < cap * ‖p.1‖} :=
    L.comp_analyticOnNhd (P.fringe_analytic j R).fderiv
  exact hbase.mono fun _ hp => ⟨hp.1, hp.2.1, Metric.ball_subset_ball hr_lt.le hp.2.2.1, hp.2.2.2.1,
    hp.2.2.2.2⟩

lemma capNorm_fderiv_fringe_zeta_le {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (P : CapPiece a d radius inner room spread cap) (idx : Fin 5) (hidx : idx ≠ 0)
    {B : ℝ} (j : ℕ) (R : ℝ) {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner) (hqR : ‖q‖ < spread * R) (hζ : ζ ∈ Metric.ball 0 radius') (hw : w ∈ room)
    (hcap : ‖ζ 0‖ ^ d * R < cap * ‖q‖)
    (hb : ∀ ζ' ∈ Metric.ball (0 : Fin 5 → ℂ) radius, ‖ζ' 0‖ ^ d * R < cap * ‖q‖ →
      ‖P.fringe j R q ζ' w‖ ≤ B) :
    ‖fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) (0, Pi.single idx 1, 0)‖ ≤ B / ((radius - radius') / 8) := by
  let η : ℝ := (radius - radius') / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun pt => P.fringe j R pt.1 pt.2.1 pt.2.2
  let g : ℂ → ℂ := fun t => P.fringe j R q (ζ + t • Pi.single idx 1) w
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt g (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
    intro t ht
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
      (P.fringe_analytic j R (q, ζ + t • Pi.single idx 1, w)
        ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht), hw,
          capShift_zeta hidx t hcap⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
        (0, Pi.single idx 1, 0) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk
          (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
          (hasDerivAt_const t w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => (hfr_hd t ht).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hg0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) := by
    have hd0 : HasDerivAt g (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
      simpa using hfr_hd 0 h0_2
    exact hd0.deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb (ζ + t • Pi.single idx 1) (zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht))
      (capShift_zeta hidx t hcap))
    (Metric.mem_ball_self hη)
  rwa [hg0] at hcauchy

def CapPiece.derivTailLinear {a d : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread cap : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (m : Fin 3) (c₀ c₁ : ℂ) (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius' inner room spread cap where
  fringe j R q ζ w :=
    (c₀ + c₁ * ζ (tailIdx m)) *
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single (tailIdx m) 1, 0)
  formal jQ jq κ w :=
    c₀ * ((κ (tailIdx m) + 1 : ℕ) : ℂ) *
        P.formal jQ jq (Function.update κ (tailIdx m) (κ (tailIdx m) + 1)) w +
      c₁ * ((κ (tailIdx m) : ℕ) : ℂ) * P.formal jQ jq κ w
  infinite jQ α q ζ' w :=
    (c₀ + c₁ * ζ' m) *
      fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
        (q, ζ', w) (0, Pi.single m 1, 0)
  fringe_analytic j R := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => c₀ + c₁ * p.2.1 (tailIdx m))
        {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room ∧
          ‖p.2.1 0‖ ^ d * R < cap * ‖p.1‖} :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord (tailIdx m) _))
    exact hlin_an.mul (capAnalyticOnNhd_fderiv_fringe_zeta hr_lt P (tailIdx m) j R)
  fringe_gevrey := by
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    let K : ℝ := max 1 (M_c / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c₀ + c₁ * ζ idx‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ idx).trans hζ_lt.le)
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hfd := capNorm_fderiv_fringe_zeta_le hr' hr_lt P idx (tailIdx_ne_zero m) j R hq hqR hζ hw
      hcap (fun ζ' hζ' hc' => hb j R q ζ' w hq hqR hζ' hw hc')
    rw [norm_mul]
    calc ‖c₀ + c₁ * ζ idx‖ * ‖_‖
        ≤ M_c * (G ^ (j + 1) * (j.factorial : ℝ) / η) :=
          mul_le_mul hmc hfd (norm_nonneg _) (by positivity)
      _ = (M_c / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (M_c / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ :=
    (analyticOnNhd_const.mul (P.formal_analytic jQ jq _)).add
      (analyticOnNhd_const.mul (P.formal_analytic jQ jq κ))
  formal_bound := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := tailIdx m
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K_rad : ℝ := 1 / (1 - radius' / radius)
    have hK_rad_pos : 0 < K_rad :=
      div_pos one_pos (sub_pos.mpr ((div_lt_one hr).mpr hr_lt))
    let M_f : ℝ := (‖c₀‖ / (2 * radius) + ‖c₁‖ + 1) * K_rad
    let K : ℝ := max 1 M_f
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    let E : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
    have hE_nn : 0 ≤ E := by dsimp [E]; positivity
    have hb1 := hb jQ jq (Function.update κ idx (κ idx + 1)) w hw
    rw [sum_update_succ_eq, pow_succ' (2 * radius)] at hb1
    have hk1_le : κ idx + 1 ≤ (∑ l, κ l) + 1 :=
      Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)) 1
    have hk2_le : κ idx ≤ (∑ l, κ l) + 1 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)).trans (Nat.le_succ _)
    have hrad1 := nat_succ_div_two_radius_pow_le hr' hr_lt hk1_le
    have hrad2 := nat_succ_div_two_radius_pow_le hr' hr_lt hk2_le
    have ht1 : ‖c₀ * ((κ idx + 1 : ℕ) : ℂ) *
          P.formal jQ jq (Function.update κ idx (κ idx + 1)) w‖ ≤
        (‖c₀‖ / (2 * radius) * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖c₀‖ * ((κ idx + 1 : ℕ) : ℝ) * ‖P.formal jQ jq (Function.update κ idx (κ idx + 1)) w‖
          ≤ ‖c₀‖ * ((κ idx + 1 : ℕ) : ℝ) * (E / ((2 * radius) * (2 * radius) ^ (∑ l, κ l))) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = (‖c₀‖ / (2 * radius) * E) * (((κ idx + 1 : ℕ) : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by
            ring
        _ ≤ (‖c₀‖ / (2 * radius) * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hrad1 (by positivity)
        _ = (‖c₀‖ / (2 * radius) * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
    have ht2 : ‖c₁ * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w‖ ≤
        (‖c₁‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖c₁‖ * (κ idx : ℝ) * ‖P.formal jQ jq κ w‖
          ≤ ‖c₁‖ * (κ idx : ℝ) * (E / (2 * radius) ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left (hb jQ jq κ w hw) (by positivity)
        _ = (‖c₁‖ * E) * ((κ idx : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
        _ ≤ (‖c₁‖ * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hrad2 (by positivity)
        _ = (‖c₁‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ M_f * (E / (2 * radius') ^ (∑ l, κ l)) := by
          have hadd := add_le_add ht1 ht2
          have hM : (‖c₀‖ / (2 * radius) * K_rad + ‖c₁‖ * K_rad) ≤ M_f := by
            dsimp [M_f]; nlinarith [hK_rad_pos]
          exact hadd.trans (by
            have : ‖c₀‖ / (2 * radius) * K_rad * (E / (2 * radius') ^ (∑ l, κ l)) +
                ‖c₁‖ * K_rad * (E / (2 * radius') ^ (∑ l, κ l)) =
              (‖c₀‖ / (2 * radius) * K_rad + ‖c₁‖ * K_rad) *
                (E / (2 * radius') ^ (∑ l, κ l)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hM (by positivity))
      _ ≤ K ^ (jQ + jq + 1) * (E / (2 * radius') ^ (∑ l, κ l)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 M_f).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
      _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius') ^ (∑ l, κ l) := by dsimp [E]; rw [mul_pow]; ring
  inner_formal := by
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c₀ + c₁ * ζ idx‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ idx).trans hζ_lt.le)
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) (Metric.ball 0 (4 * η)) ∧
        (c₀ + c₁ * ζ idx) *
          deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) 0 =
          chargeSeries (fun κ =>
            c₀ * ((κ idx + 1 : ℕ) : ℂ) * P.formal jQ jq (Function.update κ idx (κ idx + 1)) w +
              c₁ * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ := fun jq =>
      chargeSeries_linear_deriv_coord idx c₀ c₁ hr' hr_lt
        (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
        hζ (fun κ => hfb jQ jq κ w hw)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + t • Pi.single idx 1) * q⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
          ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht), hw,
            (capShift_zeta (tailIdx_ne_zero m) t hcap)⟩).differentiableAt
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
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c₀ + c₁ * ζ idx) * deriv g 0 =
        (c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ =>
              c₀ * ((κ idx + 1 : ℕ) : ℂ) *
                  P.formal jQ jq (Function.update κ idx (κ idx + 1)) w +
                c₁ * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq := by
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
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR
        (zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht)) hw (capShift_zeta (tailIdx_ne_zero m) t hcap) J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖(c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c₀ + c₁ * ζ idx‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
  infinite_analytic jQ α := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => c₀ + c₁ * p.2.1 m)
        (inner ×ˢ Metric.ball 0 radius' ×ˢ room) :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord m _))
    have hfd_an :=
      ((ContinuousLinearMap.apply ℂ ℂ
        ((0 : ℂ), Pi.single m (1 : ℂ), (0 : ComplexSpace a))).comp_analyticOnNhd
        (P.infinite_analytic jQ α).fderiv).mono
        (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.ball_subset_ball hr_lt.le) Subset.rfl))
    exact hlin_an.mul hfd_an
  infinite_anchor := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨M_c * C / η, by dsimp [M_c]; positivity, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c₀ + c₁ * ζ idx‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (((norm_le_pi_norm ζ idx).trans hζ_lt.le).trans (half_le_self hr'.le))
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hζ_half : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ζ + t • Pi.single idx (1 : ℂ) ∈ Metric.ball 0 (radius / 2) := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at ht ⊢
      refine (pi_norm_lt_iff (half_pos hr)).mpr fun l => ?_
      rw [pi_add_smul_single_eq_update]
      by_cases hli : l = idx
      · rw [hli, Function.update_self]
        calc ‖ζ idx + t‖ ≤ ‖ζ idx‖ + ‖t‖ := norm_add_le _ _
          _ < radius' / 2 + 2 * η :=
              add_lt_add_of_le_of_lt ((norm_le_pi_norm ζ idx).trans hζ_lt.le) ht
          _ < radius / 2 := by dsimp [η]; linarith
      · simp only [Function.update_of_ne hli]
        exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans (by linarith)
    have htail_mem : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        chargeTail ζ + t • Pi.single m (1 : ℂ) ∈ Metric.ball 0 radius := by
      intro t ht
      have h := hζ_half t ht
      rw [Metric.mem_ball, dist_zero_right] at h ⊢
      have htail_eq : chargeTail (ζ + t • Pi.single idx (1 : ℂ)) =
          chargeTail ζ + t • Pi.single m (1 : ℂ) := by
        rw [pi_add_smul_single_eq_update, pi_add_smul_single_eq_update]
        exact chargeTail_update_tail ζ m t
      rw [← htail_eq]
      refine (pi_norm_lt_iff hr).mpr fun l => ?_
      fin_cases l <;>
        exact ((norm_le_pi_norm _ _).trans_lt h).trans (half_lt_self hr)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let G_inf : (Fin 2 → ℕ) → ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun α pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
      chargeProfileSum N (P.infinite jQ) q (ζ + t • Pi.single idx 1) w
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
          ⟨hq, hqR, Metric.ball_subset_ball (half_le_self hr.le) (hζ_half t ht),
            hw, (capShift_zeta (tailIdx_ne_zero m) t hcap)⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
          (0, Pi.single idx 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hprof_eq : ∀ u : ℂ, chargeProfileSum N (P.infinite jQ) q (ζ + u • Pi.single idx 1) w =
        ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
          P.infinite jQ ![a₀, a₁] q (chargeTail ζ + u • Pi.single m 1) w *
            ζ 0 ^ a₀ * ζ 1 ^ a₁ := by
      intro u
      unfold chargeProfileSum
      have htail_u : chargeTail (ζ + u • Pi.single idx 1) =
          chargeTail ζ + u • Pi.single m 1 := by
        rw [pi_add_smul_single_eq_update, pi_add_smul_single_eq_update]
        exact chargeTail_update_tail ζ m u
      have h0_u : (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by
        have hne : (0 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      have h1_u : (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 := by
        have hne : (1 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      simp_rw [htail_u, h0_u, h1_u]
    have hprof_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q (ζ + u • Pi.single idx 1) w)
          (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ + t • Pi.single m 1, w)
              (0, Pi.single m 1, 0) * ζ 0 ^ a₀ * ζ 1 ^ a₁) t := by
      intro t ht
      simp_rw [hprof_eq]
      refine hasDerivAt_finset_sum _ _ _ t fun a₀ _ => ?_
      refine hasDerivAt_finset_sum _ _ _ t fun a₁ _ => ?_
      have hd_inf : DifferentiableAt ℂ (G_inf ![a₀, a₁])
          (q, chargeTail ζ + t • Pi.single m 1, w) :=
        (P.infinite_analytic jQ ![a₀, a₁] (q, chargeTail ζ + t • Pi.single m 1, w)
          ⟨hq, htail_mem t ht, hw⟩).differentiableAt
      have hsh : HasDerivAt (fun u : ℂ => chargeTail ζ + u • Pi.single m (1 : ℂ))
          (Pi.single m 1) t := by
        simpa using ((hasDerivAt_id t).smul_const (Pi.single m (1 : ℂ))).const_add (chargeTail ζ)
      have hlin : HasDerivAt (fun u : ℂ => (q, chargeTail ζ + u • Pi.single m 1, w))
          (0, Pi.single m 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q) (hasDerivAt_prodMk hsh (hasDerivAt_const t w))
      have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
      exact (hcomp.mul_const (ζ 0 ^ a₀)).mul_const (ζ 1 ^ a₁)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
      fun t ht => ((hfr_hd t ht).sub (hprof_hd t ht)).differentiableAt.differentiableWithinAt
    have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖g t‖ ≤ C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
      intro t ht
      have hb_t := hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR (hζ_half t ht) hw (capShift_zeta (tailIdx_ne_zero m) t hcap)
      have h0_t : (ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by
        have hne : (0 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      have h1_t : (ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 := by
        have hne : (1 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      rwa [h0_t, h1_t] at hb_t
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c₀ + c₁ * ζ idx) * deriv g 0 =
        (c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          chargeProfileSum N (fun α q' ζ' w' =>
            (c₀ + c₁ * ζ' m) * fderiv ℂ (G_inf α) (q', ζ', w') (0, Pi.single m 1, 0)) q ζ w := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 : HasDerivAt
          (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q (ζ + u • Pi.single idx 1) w)
          (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ, w)
              (0, Pi.single m 1, 0) * ζ 0 ^ a₀ * ζ 1 ^ a₁) 0 := by
        simpa using hprof_hd 0 h0_2
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ, w)
              (0, Pi.single m 1, 0) * ζ 0 ^ a₀ * ζ 1 ^ a₁ := (h1.sub h2).deriv
      have htail_m : chargeTail ζ m = ζ idx := by fin_cases m <;> rfl
      rw [hd0, mul_sub]
      congr 1
      unfold chargeProfileSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      dsimp only
      rw [htail_m]; ring
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖(c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    calc ‖c₀ + c₁ * ζ idx‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring
  infinite_formal α := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hζ'_lt : ‖ζ'‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ'
    have hmc : ‖c₀ + c₁ * ζ' m‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ' m‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ' m‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ' m).trans hζ'_lt.le)
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries
            (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (Function.update ζ' m (ζ' m + t))) (Metric.ball 0 (4 * η)) ∧
        (c₀ + c₁ * ζ' m) *
          deriv (fun t : ℂ => chargeSeries
            (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (Function.update ζ' m (ζ' m + t))) 0 =
          chargeSeries (fun κ' =>
            c₀ * ((κ' m + 1 : ℕ) : ℂ) *
                P.formal jQ jq (Function.update ![α 0, α 1, κ' 0, κ' 1, κ' 2] idx (κ' m + 1)) w +
              c₁ * ((κ' m : ℕ) : ℂ) *
                P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' := by
      intro jq
      let C_ser : ℝ := G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
        (2 * radius) ^ (α 0 + α 1)
      obtain ⟨han, hder⟩ := chargeSeries_linear_deriv_coord m c₀ c₁ hr' hr_lt
        (C := C_ser) (by dsimp [C_ser]; positivity) hζ' fun κ' => by
          have h := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
          rw [sum_embedTail, pow_add (2 * radius), ← div_div] at h
          exact h
      refine ⟨han, ?_⟩
      rw [hder]
      unfold chargeSeries
      refine tsum_congr fun κ' => ?_
      congr 1
      dsimp only
      rw [← update_embedTail_tail α κ' m (κ' m + 1)]
    let G_inf : ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.infinite jQ α q (ζ' + t • Pi.single m 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
          (ζ' + t • Pi.single m 1) * q⁻¹ ^ jq
    have hinf_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.infinite jQ α q (ζ' + u • Pi.single m 1) w)
          (fderiv ℂ G_inf (q, ζ' + t • Pi.single m 1, w) (0, Pi.single m 1, 0)) t := by
      intro t ht
      have hd_inf : DifferentiableAt ℂ G_inf (q, ζ' + t • Pi.single m 1, w) :=
        (P.infinite_analytic jQ α (q, ζ' + t • Pi.single m 1, w)
          ⟨hq, zeta_shift_mem_ball hr' hr_lt m hζ' (hsub_2_4 ht), hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ' + u • Pi.single m 1, w))
          (0, Pi.single m 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single m (1 : ℂ))).const_add ζ')
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (ζ' + u • Pi.single m 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hinf_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c₀ + c₁ * ζ' m) * deriv g 0 =
        (c₀ + c₁ * ζ' m) * fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              c₀ * (((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx + 1 : ℕ) : ℂ) *
                  P.formal jQ jq (Function.update ![α 0, α 1, κ' 0, κ' 1, κ' 2] idx
                    ((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx + 1)) w +
                c₁ * (((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx : ℕ) : ℂ) *
                  P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.infinite jQ α q (ζ' + u • Pi.single m 1) w)
          (fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0)) 0 := by
        simpa using hinf_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries
          (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
          (ζ' + u • Pi.single m 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries
          (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
          (Function.update ζ' m (ζ' m + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries
            (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (Function.update ζ' m (ζ' m + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
      congr 1
      unfold chargeSeries
      refine tsum_congr fun κ' => ?_
      congr 1
      dsimp [idx, tailIdx]
      rw [embedTail_apply_tail]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ q (ζ' + t • Pi.single m 1) w hq
        (zeta_shift_mem_ball hr' hr_lt m hζ' (hsub_2_4 ht)) hw J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖(c₀ + c₁ * ζ' m) * fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c₀ + c₁ * ζ' m‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring


end WordJets

end Hilbert16.AdditiveB
