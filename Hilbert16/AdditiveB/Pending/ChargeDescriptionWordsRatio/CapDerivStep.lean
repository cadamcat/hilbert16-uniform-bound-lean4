import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapEmit
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # One derivative step of a capped charge description

The derivative of a charge description with the ratio cap along one direction is a charge
description on slightly smaller rooms, with a smaller spread, radius and cap; and the
restriction of a description to smaller rooms. At the actual small arguments the cap of the
base reads `R < cap ‖Q‖`, which the anchor window `R ≤ 4 spread ‖Q‖` gives once `4 spread < cap`.
Source: `06-additive.tex:1077–1078,1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- The cap at the actual small arguments of a perturbed clock point. -/
lemma PerturbedClockMem.capArg {a d : ℕ} {radius κ θ s α spread cap R : ℝ}
    {room U₀ : Set (ComplexSpace a)} {V : Bool → Set (ℂ × ℂ)} {upper : Bool}
    {q Q v_q v_Q t : ℂ} {w v_w : ComplexSpace a}
    (hm : PerturbedClockMem d radius κ θ s α room U₀ spread V upper R q Q v_q v_Q w v_w t)
    (hd : 0 < d) (hcap_sp : 4 * spread < cap) :
    ‖chargeArguments d (q + t * v_q) (Q + t * v_Q) 0‖ ^ d * R < cap * ‖q + t * v_q‖ :=
  capArg_lt hd (Complex.slitPlane_ne_zero hm.q_slit) (Complex.slitPlane_ne_zero hm.Q_slit)
    (hm.R_hi.trans_lt (mul_lt_mul_of_pos_right hcap_sp
      (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hm.Q_slit))))

lemma capDerivStep_fringe_remainder {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_in δ_w : ℝ}
    (hδ_in : 0 < δ_in)
    (hin_ball : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper,
      Metric.ball q δ_in ⊆ additiveInnerRoom θ α upper)
    (hin_gt : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper, 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {cap cap' : ℝ} (hcap' : 0 < cap') (hcap_lt : cap' < cap) (hcap_sp : 4 * spread < cap)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ V upper ∧ p.2.2 ∈ U₀})
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescription d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread cap F)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (upper : Bool) (K : ℕ) :
    let hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
    let basePiece := fun n π => CapPiece.ofBase B upper n π
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ ratioClockRoom κ' θ' s' α' upper → T < ‖Q‖ →
        ∀ w ∈ room', ∀ R : ℝ, ‖Q‖ ≤ 4 * spread' * R → R ≤ 4 * spread' * ‖Q‖ →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖fderiv ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
              (q, Q, w) (v_q, v_Q, v_w) -
            chargeFringeSum d
              (fun n => capDerivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n) (basePiece n))
              (fun n π' => (capDerivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n)
                (basePiece n) π').fringe)
              K J R q Q w‖ ≤
            constant * ((1 + ‖Q‖) ^ constant * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
              Real.exp (-(decay * ‖Q‖))) := by
  intro hsp'_pos basePiece
  obtain ⟨η, T_geom, hη, _, hmem⟩ := derivStep_perturbed_mem d radius hκ hκ_lt hθ hθ_lt hs_lt
    hα' hα_lt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hV harg_clocks v_q v_Q v_w
  obtain ⟨p₀, hp₀, hrem⟩ := B.fringe_remainder upper K
  refine ⟨(5 / 6) * p₀, by positivity, fun p hp hp_le => ?_⟩
  obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hb₁⟩ := hrem ((4 / 5) * p) (by positivity) (by linarith)
  obtain ⟨T₂, d₂, C₂, hd₂, hC₂, hb₂⟩ := hrem ((6 / 5) * p) (by positivity) (by linarith)
  let T' : ℝ := max T_geom (max T₁ T₂ + 2)
  let d' : ℝ := (19 / 20) * min d₁ d₂
  have hd' : 0 < d' := mul_pos (by norm_num) (lt_min hd₁ hd₂)
  let C_max : ℝ := max C₁ C₂
  have hC_max : 0 < C_max := lt_max_of_lt_left hC₁
  let M_fac : ℝ := (2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1) + 1
  have hM_fac : 0 < M_fac := by dsimp [M_fac]; positivity
  let C' : ℝ := max C_max (M_fac * C_max / η)
  have hC' : 0 < C' := lt_max_of_lt_left hC_max
  refine ⟨T', d', C', hd', hC', fun q Q hqQ hQT w hw R hR1 hR2 J hJ1 hJ2 => ?_⟩
  have hQT_geom : T_geom < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
  have hQT_12 : max T₁ T₂ + 2 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQT
  let G_F : ℂ × ℂ × ComplexSpace a → ℂ := fun pt => F pt.1 pt.2.1 pt.2.2
  let g : ℂ → ℂ := fun t => F (q + t * v_q) (Q + t * v_Q) (w + t • v_w) -
    chargeFringeSum d (B.prefactors upper) (B.fringe upper) K J R
      (q + t * v_q) (Q + t * v_Q) (w + t • v_w)
  have hF_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => F (q + u * v_q) (Q + u * v_Q) (w + u • v_w))
        (fderiv ℂ G_F (q + t * v_q, Q + t * v_Q, w + t • v_w) (v_q, v_Q, v_w)) t := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    have hd_F : DifferentiableAt ℂ G_F (q + t * v_q, Q + t * v_Q, w + t • v_w) :=
      (hF upper (q + t * v_q, Q + t * v_Q, w + t • v_w) ⟨hm.V_mem, hm.U₀_mem⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, Q + u * v_Q, w + u • v_w))
        (v_q, v_Q, v_w) t :=
      hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
        (hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_Q).const_add Q)
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_F.hasFDerivAt hlin rfl
  have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      AnalyticAt ℂ
        (fun u : ℂ => chargeFringeSum d (B.prefactors upper) (B.fringe upper) K J R
          (q + u * v_q) (Q + u * v_Q) (w + u • v_w)) t := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    exact analyticAt_chargeFringeSum
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      hm.q_slit hm.Q_slit d (B.prefactors upper) (B.fringe upper) K J R
      (fun n _ π _ j _ => B.fringe_analytic upper n π j R
        (q + t * v_q, chargeArguments d (q + t * v_q) (Q + t * v_Q), w + t • v_w)
        ⟨hm.inner_mem, hm.q_spread, hm.arg_mem, hm.room_mem,
          hm.capArg hd hcap_sp⟩)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
    ((hF_hd t ht).differentiableAt.sub (hsum_an t ht).differentiableAt).differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hm0 := hmem upper hqQ hQT_geom hw hR1 hR2 0 h0_2
  have hg_deriv0 : deriv g 0 =
      fderiv ℂ G_F (q, Q, w) (v_q, v_Q, v_w) -
        chargeFringeSum d
          (fun n => capDerivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
            (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n) (basePiece n))
          (fun n π' => (capDerivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
            (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n)
            (basePiece n) π').fringe)
          K J R q Q w := by
    have h1 : HasDerivAt (fun u : ℂ => F (q + u * v_q) (Q + u * v_Q) (w + u • v_w))
        (fderiv ℂ G_F (q, Q, w) (v_q, v_Q, v_w)) 0 := by
      simpa using hF_hd 0 h0_2
    have h2 : HasDerivAt
        (fun u : ℂ => chargeFringeSum d (B.prefactors upper) (B.fringe upper) K J R
          (q + u * v_q) (Q + u * v_Q) (w + u • v_w)) _ 0 :=
      capHasDerivAt_chargeFringeSum_slice hd K J hr' hr_lt hsp'_pos hsp_lt
        hδ_in (hin_ball upper) (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w
        (B.prefactors upper) basePiece ⟨hqQ.1, hqQ.2.2.2.1⟩
        (by simpa using hm0.q_spread) (by simpa using hm0.q_slit)
        (by simpa using hm0.Q_slit) (by simpa using hm0.arg_mem) hw
        (by simpa using hm0.capArg hd hcap_sp)
    exact (h1.sub h2).deriv
  have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ‖g t‖ ≤ M_fac * C_max *
        ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) + Real.exp (-(d' * ‖Q‖))) := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    let q' := q + t * v_q
    let Q' := Q + t * v_Q
    let w' := w + t • v_w
    have hQ'_gt_12 : max T₁ T₂ < ‖Q'‖ := by
      have htri : ‖Q‖ ≤ ‖Q'‖ + ‖-(t * v_Q)‖ := by
        simpa [Q'] using norm_add_le (Q + t * v_Q) (-(t * v_Q))
      rw [norm_neg] at htri
      linarith [hm.tv_Q_lt1]
    have h1Q'_le : 1 + ‖Q'‖ ≤ 2 * (1 + ‖Q‖) := by
      have htri : ‖Q'‖ ≤ ‖Q‖ + ‖t * v_Q‖ := norm_add_le Q (t * v_Q)
      linarith [hm.tv_Q_lt1, norm_nonneg Q]
    have hpow_Q' : ∀ {Ci : ℝ}, 0 ≤ Ci → Ci ≤ C_max →
        (1 + ‖Q'‖) ^ Ci ≤ (2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C' := by
      intro Ci hCi hCi_le
      calc (1 + ‖Q'‖) ^ Ci
          ≤ (1 + ‖Q'‖) ^ C_max :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg Q']) hCi_le
        _ ≤ (2 * (1 + ‖Q‖)) ^ C_max :=
            Real.rpow_le_rpow (by positivity) h1Q'_le hC_max.le
        _ = (2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C_max :=
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith [norm_nonneg Q] : 0 ≤ 1 + ‖Q‖)
        _ ≤ (2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg Q]) (le_max_left _ _))
              (by positivity)
    have hexp_K := norm_exp_neg_sub_perturbed (q := q) (Q := Q) K hm.tv_q_lt1 hm.tv_Q_lt1
    have h1_le_M : 1 ≤ M_fac := by
      dsimp [M_fac]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1) by positivity]
    rcases admissible_two_proportions hp hm.Q_lo hm.Q_hi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
    · have hb_t := hb₁ q' Q' hm.clock_mem
        (lt_of_le_of_lt (le_max_left T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi hm.q_spread J ha1 ha2
      have hterm1 : (1 + ‖Q'‖) ^ C₁ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) ≤
          M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by
        calc (1 + ‖Q'‖) ^ C₁ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1)
            ≤ ((2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C') *
                (Real.exp 2 ^ (K + 1) * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul (hpow_Q' hC₁.le (le_max_left _ _)) hexp_K (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1)) *
                ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by ring
          _ ≤ M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul_of_nonneg_right (by dsimp [M_fac]; linarith) (by positivity)
      have hterm2 : Real.exp (-(d₁ * ‖Q'‖)) ≤ M_fac * Real.exp (-(d' * ‖Q‖)) := by
        have hexp_d : Real.exp (-(d₁ * ‖Q'‖)) ≤ Real.exp (-(d' * ‖Q‖)) := by
          apply Real.exp_le_exp.mpr
          have hmin : min d₁ d₂ * ‖Q‖ ≤ d₁ * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg Q)
          have hlo_d : d₁ * ((19 / 20) * ‖Q‖) ≤ d₁ * ‖Q'‖ :=
            mul_le_mul_of_nonneg_left hm.Q_lo hd₁.le
          dsimp [d']; linarith
        exact hexp_d.trans (le_mul_of_one_le_left (Real.exp_nonneg _) h1_le_M)
      calc ‖g t‖
          ≤ C₁ * ((1 + ‖Q'‖) ^ C₁ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) +
              Real.exp (-(d₁ * ‖Q'‖))) := hb_t
        _ ≤ C_max * (M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) +
              M_fac * Real.exp (-(d' * ‖Q‖))) :=
            mul_le_mul (le_max_left C₁ C₂) (add_le_add hterm1 hterm2)
              (by positivity) hC_max.le
        _ = M_fac * C_max *
              ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
                Real.exp (-(d' * ‖Q‖))) := by ring
    · have hb_t := hb₂ q' Q' hm.clock_mem
        (lt_of_le_of_lt (le_max_right T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi hm.q_spread J hb1_J hb2_J
      have hterm1 : (1 + ‖Q'‖) ^ C₂ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) ≤
          M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by
        calc (1 + ‖Q'‖) ^ C₂ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1)
            ≤ ((2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C') *
                (Real.exp 2 ^ (K + 1) * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul (hpow_Q' hC₂.le (le_max_right _ _)) hexp_K (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1)) *
                ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by ring
          _ ≤ M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul_of_nonneg_right (by dsimp [M_fac]; linarith) (by positivity)
      have hterm2 : Real.exp (-(d₂ * ‖Q'‖)) ≤ M_fac * Real.exp (-(d' * ‖Q‖)) := by
        have hexp_d : Real.exp (-(d₂ * ‖Q'‖)) ≤ Real.exp (-(d' * ‖Q‖)) := by
          apply Real.exp_le_exp.mpr
          have hmin : min d₁ d₂ * ‖Q‖ ≤ d₂ * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg Q)
          have hlo_d : d₂ * ((19 / 20) * ‖Q‖) ≤ d₂ * ‖Q'‖ :=
            mul_le_mul_of_nonneg_left hm.Q_lo hd₂.le
          dsimp [d']; linarith
        exact hexp_d.trans (le_mul_of_one_le_left (Real.exp_nonneg _) h1_le_M)
      calc ‖g t‖
          ≤ C₂ * ((1 + ‖Q'‖) ^ C₂ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) +
              Real.exp (-(d₂ * ‖Q'‖))) := hb_t
        _ ≤ C_max * (M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) +
              M_fac * Real.exp (-(d' * ‖Q‖))) :=
            mul_le_mul (le_max_right C₁ C₂) (add_le_add hterm1 hterm2)
              (by positivity) hC_max.le
        _ = M_fac * C_max *
              ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
                Real.exp (-(d' * ‖Q‖))) := by ring
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
  rw [hg_deriv0] at hcauchy
  calc ‖_‖
      ≤ (M_fac * C_max *
          ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(d' * ‖Q‖)))) / η := hcauchy
    _ = (M_fac * C_max / η) *
          ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(d' * ‖Q‖))) := by ring
    _ ≤ C' * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
          Real.exp (-(d' * ‖Q‖))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma capDerivStep_bounded_transition {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_in δ_w : ℝ}
    (hδ_in : 0 < δ_in)
    (hin_ball : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper,
      Metric.ball q δ_in ⊆ additiveInnerRoom θ α upper)
    (hin_gt : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper, 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {cap cap' : ℝ} (hcap' : 0 < cap') (hcap_lt : cap' < cap) (hcap_sp : 4 * spread < cap)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescription d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread cap F)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (upper : Bool) (n : ℕ) (B_q : ℝ) (N : ℕ) (hN : 0 < N) :
    let hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
    let hin_sub : additiveInnerRoom θ' α' upper ⊆ additiveInnerRoom θ α upper :=
      fun q hq => hin_ball upper q hq (Metric.mem_ball_self hδ_in)
    let hrm_sub : room' ⊆ room := fun w hw => hroom w hw (Metric.mem_ball_self hδ_w)
    let basePiece := fun π => CapPiece.ofBase B upper n π
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T constant : ℝ, 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ ratioClockRoom κ' θ' s' α' upper → ‖q‖ ≤ B_q → T < ‖Q‖ →
        ∀ w ∈ room', ∀ R : ℝ, ‖Q‖ ≤ 4 * spread' * R → R ≤ 4 * spread' * ‖Q‖ →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖chargeFringeTerm d
              (capDerivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n) basePiece)
              (fun π' => (capDerivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n)
                basePiece π').fringe)
              J R q Q w -
            chargeBoundedTerm d N
              (derivBoundedPrefactors d n hin_sub hrm_sub v_q v_Q v_w
                (B.boundedPrefactors upper n) (B.boundedFormal upper n)
                (B.boundedFormal_analytic upper n))
              (fun π' => (derivBoundedPiece d n hin_sub hrm_sub v_q v_Q v_w
                (B.boundedPrefactors upper n) (B.boundedFormal upper n)
                (B.boundedFormal_analytic upper n) π').coeff)
              q Q w‖ ≤
            constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
  intro hsp'_pos hin_sub hrm_sub basePiece
  obtain ⟨η, T_geom, hη, _, hmem⟩ := derivStep_perturbed_mem d radius hκ hκ_lt hθ hθ_lt hs_lt
    hα' hα_lt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hV harg_clocks v_q v_Q v_w
  obtain ⟨p₀, hp₀, hbt⟩ := B.bounded_transition upper n (B_q + 1) N hN
  refine ⟨(5 / 6) * p₀, by positivity, fun p hp hp_le => ?_⟩
  obtain ⟨T₁, C₁, hC₁, hb₁⟩ := hbt ((4 / 5) * p) (by positivity) (by linarith)
  obtain ⟨T₂, C₂, hC₂, hb₂⟩ := hbt ((6 / 5) * p) (by positivity) (by linarith)
  let T' : ℝ := max T_geom (max T₁ T₂ + 2)
  let M_exp : ℝ := Real.exp ((n : ℝ) * ‖v_q - v_Q‖ * (2 * η))
  have hM_exp : 0 < M_exp := Real.exp_pos _
  let C_max : ℝ := max C₁ C₂
  have hC_max : 0 < C_max := lt_max_of_lt_left hC₁
  let C' : ℝ := M_exp * (4 : ℝ) ^ N * C_max / η
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨T', C', hC', fun q Q hqQ hqB hQT w hw R hR1 hR2 J hJ1 hJ2 => ?_⟩
  have hQT_geom : T_geom < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
  have hQT_12 : max T₁ T₂ + 2 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQT
  let g : ℂ → ℂ := fun t =>
    Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
      (chargeFringeTerm d (B.prefactors upper n) (B.fringe upper n) J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w) -
        chargeBoundedTerm d N (B.boundedPrefactors upper n) (B.boundedFormal upper n)
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
  have hg_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), AnalyticAt ℂ g t := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    have hexp_an : AnalyticAt ℂ (fun u : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * u)) t :=
      (analyticAt_const.mul analyticAt_id).cexp'
    have hfr_an := analyticAt_chargeFringeTerm
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      hm.q_slit hm.Q_slit d (B.prefactors upper n) (B.fringe upper n) J R
      (fun π _ j _ => B.fringe_analytic upper n π j R
        (q + t * v_q, chargeArguments d (q + t * v_q) (Q + t * v_Q), w + t • v_w)
        ⟨hm.inner_mem, hm.q_spread, hm.arg_mem, hm.room_mem,
          hm.capArg hd hcap_sp⟩)
    have hbd_an := analyticAt_chargeBoundedTerm
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      hm.Q_slit d N (B.boundedPrefactors upper n) (B.boundedFormal upper n)
      (fun π _ κ => B.boundedFormal_analytic upper n π κ
        (q + t * v_q, w + t • v_w) ⟨hm.inner_mem, hm.room_mem⟩)
    exact hexp_an.mul (hfr_an.sub hbd_an)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => (hg_an t ht).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hm0 := hmem upper hqQ hQT_geom hw hR1 hR2 0 h0_2
  have hg_deriv0 : deriv g 0 =
      chargeFringeTerm d
        (capDerivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
          (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n) basePiece)
        (fun π' => (capDerivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
          (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n)
          basePiece π').fringe)
        J R q Q w -
      chargeBoundedTerm d N
        (derivBoundedPrefactors d n hin_sub hrm_sub v_q v_Q v_w
          (B.boundedPrefactors upper n) (B.boundedFormal upper n)
          (B.boundedFormal_analytic upper n))
        (fun π' => (derivBoundedPiece d n hin_sub hrm_sub v_q v_Q v_w
          (B.boundedPrefactors upper n) (B.boundedFormal upper n)
          (B.boundedFormal_analytic upper n) π').coeff)
        q Q w := by
    have h1 := capHasDerivAt_chargeFringeTerm_exp_slice hd n J hr' hr_lt hsp'_pos hsp_lt
      hδ_in (hin_ball upper) (hin_gt upper) hδ_w hroom hcap' hcap_lt v_q v_Q v_w
      (B.prefactors upper n) basePiece ⟨hqQ.1, hqQ.2.2.2.1⟩
      (by simpa using hm0.q_spread) (by simpa using hm0.q_slit)
      (by simpa using hm0.Q_slit) (by simpa using hm0.arg_mem) hw
        (by simpa using hm0.capArg hd hcap_sp)
    have h2 := hasDerivAt_chargeBoundedTerm_exp_slice hd n N hin_sub hrm_sub v_q v_Q v_w
      (B.boundedPrefactors upper n) (B.boundedFormal upper n)
      (B.boundedFormal_analytic upper n) ⟨hqQ.1, hqQ.2.2.2.1⟩
      (by simpa using hm0.Q_slit) hw
    have hg_eq : g = fun t =>
        (Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeFringeTerm d (B.prefactors upper n) (B.fringe upper n) J R
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) -
        (Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeBoundedTerm d N (B.boundedPrefactors upper n) (B.boundedFormal upper n)
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
      funext t; dsimp [g]; ring
    rw [hg_eq]
    exact (h1.sub h2).deriv
  have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ‖g t‖ ≤ M_exp * (4 : ℝ) ^ N * C_max *
        (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    have ht_lt : ‖t‖ < 2 * η := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hexp_le : ‖Complex.exp ((n : ℂ) * (v_q - v_Q) * t)‖ ≤ M_exp := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc ((n : ℂ) * (v_q - v_Q) * t).re
          ≤ ‖(n : ℂ) * (v_q - v_Q) * t‖ := Complex.re_le_norm _
        _ = (n : ℝ) * ‖v_q - v_Q‖ * ‖t‖ := by
            rw [norm_mul, norm_mul, Complex.norm_natCast]
        _ ≤ (n : ℝ) * ‖v_q - v_Q‖ * (2 * η) :=
            mul_le_mul_of_nonneg_left ht_lt.le (by positivity)
    let q' := q + t * v_q
    let Q' := Q + t * v_Q
    let w' := w + t • v_w
    have hq'_B : ‖q'‖ ≤ B_q + 1 := by
      have htri : ‖q'‖ ≤ ‖q‖ + ‖t * v_q‖ := norm_add_le q (t * v_q)
      linarith [hm.tv_q_lt1]
    have hQ'_gt_12 : max T₁ T₂ < ‖Q'‖ := by
      have htri : ‖Q‖ ≤ ‖Q'‖ + ‖-(t * v_Q)‖ := by
        simpa [Q'] using norm_add_le (Q + t * v_Q) (-(t * v_Q))
      rw [norm_neg] at htri
      linarith [hm.tv_Q_lt1]
    have hpow_N := rpow_neg_log_perturbed_le hd N hm.Q_gt8 hm.Q_lo hm.Q_hi
    have hpow_N_nn : 0 ≤ (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N := by
      refine pow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg Q') _) ?_) N
      have h1Q' : 1 ≤ ‖Q'‖ := by linarith [hm.Q_gt8, hm.Q_lo]
      linarith [Real.log_nonneg h1Q']
    have hdiff_le : ‖chargeFringeTerm d (B.prefactors upper n) (B.fringe upper n) J R q' Q' w' -
        chargeBoundedTerm d N (B.boundedPrefactors upper n) (B.boundedFormal upper n) q' Q' w'‖ ≤
        (4 : ℝ) ^ N * C_max * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
      rcases admissible_two_proportions hp hm.Q_lo hm.Q_hi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
      · have hb_t := hb₁ q' Q' hm.clock_mem hq'_B
          (lt_of_le_of_lt (le_max_left T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi J ha1 ha2
        calc _ ≤ C₁ * (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N := hb_t
          _ ≤ C_max * ((4 : ℝ) ^ N * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) :=
              mul_le_mul (le_max_left C₁ C₂) hpow_N hpow_N_nn hC_max.le
          _ = (4 : ℝ) ^ N * C_max * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by ring
      · have hb_t := hb₂ q' Q' hm.clock_mem hq'_B
          (lt_of_le_of_lt (le_max_right T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi J hb1_J hb2_J
        calc _ ≤ C₂ * (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N := hb_t
          _ ≤ C_max * ((4 : ℝ) ^ N * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) :=
              mul_le_mul (le_max_right C₁ C₂) hpow_N hpow_N_nn hC_max.le
          _ = (4 : ℝ) ^ N * C_max * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by ring
    dsimp only [g]
    rw [norm_mul]
    calc ‖Complex.exp ((n : ℂ) * (v_q - v_Q) * t)‖ * ‖_‖
        ≤ M_exp * ((4 : ℝ) ^ N * C_max *
            (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) :=
          mul_le_mul hexp_le hdiff_le (norm_nonneg _) hM_exp.le
      _ = M_exp * (4 : ℝ) ^ N * C_max *
            (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by ring
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
  rw [hg_deriv0] at hcauchy
  calc ‖_‖
      ≤ (M_exp * (4 : ℝ) ^ N * C_max *
          (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) / η := hcauchy
    _ = C' * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by dsimp [C']; ring

def capAdditiveChargeDescription_derivStep {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_w : ℝ}
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {cap cap' : ℝ} (hcap' : 0 < cap') (hcap_lt : cap' < cap) (hcap_sp : 4 * spread < cap)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ V upper ∧ p.2.2 ∈ U₀})
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescription d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread cap F)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a) :
    AdditiveChargeDescription d radius' (ratioClockRoom κ' θ' s' α')
      (additiveInnerRoom θ' α') room' spread' cap'
      (fun q Q w =>
        fderiv ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
          (q, Q, w) (v_q, v_Q, v_w)) :=
  have hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
  have hin_ex := innerRoom_ball_subset hθ hθ_lt hα' hα_lt hsp' hsp_lt
  let δ_in : ℝ := Classical.choose hin_ex
  have hδ_in_spec := Classical.choose_spec hin_ex
  have hδ_in : 0 < δ_in := hδ_in_spec.1
  have hin_ball : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper,
      Metric.ball q δ_in ⊆ additiveInnerRoom θ α upper := fun upper q hq q' hq' =>
    (hδ_in_spec.2 upper (‖q‖ + 1) hq
      (by nlinarith [norm_nonneg q, hsp'] : ‖q‖ < spread' * (‖q‖ + 1)) q' hq').1
  have hin_gt : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper, 1 < ‖q‖ :=
    fun _ q hq => lt_of_lt_of_le (lt_of_le_of_lt hθ (lt_trans hθ_lt hq.1)) (Complex.re_le_norm q)
  have hin_sub : ∀ upper : Bool, additiveInnerRoom θ' α' upper ⊆ additiveInnerRoom θ α upper :=
    fun upper q hq => hin_ball upper q hq (Metric.mem_ball_self hδ_in)
  have hrm_sub : room' ⊆ room := fun w hw => hroom w hw (Metric.mem_ball_self hδ_w)
  let piece (upper : Bool) (n : ℕ) (π' : ℤ × ℤ × ℕ × ℕ) :
      CapPiece a d radius' (additiveInnerRoom θ' α' upper) room' spread' cap' :=
    capDerivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper) (hin_gt upper)
      hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n) (fun π => CapPiece.ofBase B upper n π) π'
  let bpiece (upper : Bool) (n : ℕ) (π' : ℤ × ℕ) :
      BoundedPiece a (additiveInnerRoom θ' α' upper) room' :=
    derivBoundedPiece d n (hin_sub upper) hrm_sub v_q v_Q v_w
      (B.boundedPrefactors upper n) (B.boundedFormal upper n) (B.boundedFormal_analytic upper n) π'
  { prefactors := fun upper n =>
      capDerivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper) (hin_gt upper)
        hδ_w hroom hcap' hcap_lt v_q v_Q v_w (B.prefactors upper n) (fun π => CapPiece.ofBase B upper n π)
    fringe := fun upper n π' => (piece upper n π').fringe
    fringe_analytic := fun upper n π' => (piece upper n π').fringe_analytic
    fringe_gevrey := fun upper n π' => (piece upper n π').fringe_gevrey
    fringe_remainder := fun upper K => by
      obtain ⟨p₀, hp₀, h⟩ := capDerivStep_fringe_remainder hd hr' hr_lt hκ hκ_lt hθ hθ_lt hs_lt
        hα' hα_lt hδ_in hin_ball hin_gt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hcap' hcap_lt hcap_sp
        hF hV harg_clocks B v_q v_Q v_w upper K
      refine ⟨p₀, hp₀, fun pr hpr hpr' => ?_⟩
      obtain ⟨T, dec, C, hdec, hC, h'⟩ := h pr hpr hpr'
      exact ⟨T, dec, C, hdec, hC, fun q Q hqQ hT w hw R hR1 hR2 _ J hJ1 hJ2 =>
        h' q Q hqQ hT w hw R hR1 hR2 J hJ1 hJ2⟩
    formal := fun upper n π' => (piece upper n π').formal
    formal_analytic := fun upper n π' => (piece upper n π').formal_analytic
    formal_bound := fun upper n π' => (piece upper n π').formal_bound
    inner_formal := fun upper n π' => (piece upper n π').inner_formal
    infinite := fun upper n π' => (piece upper n π').infinite
    infinite_analytic := fun upper n π' => (piece upper n π').infinite_analytic
    infinite_anchor := fun upper n π' => (piece upper n π').infinite_anchor
    infinite_formal := fun upper n π' => (piece upper n π').infinite_formal
    boundedPrefactors := fun upper n =>
      derivBoundedPrefactors d n (hin_sub upper) hrm_sub v_q v_Q v_w
        (B.boundedPrefactors upper n) (B.boundedFormal upper n) (B.boundedFormal_analytic upper n)
    boundedFormal := fun upper n π' => (bpiece upper n π').coeff
    boundedFormal_analytic := fun upper n π' => (bpiece upper n π').analytic
    bounded_transition := fun upper n B_q N hN =>
      capDerivStep_bounded_transition hd hr' hr_lt hκ hκ_lt hθ hθ_lt hs_lt hα' hα_lt
        hδ_in hin_ball hin_gt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hcap' hcap_lt hcap_sp hV
        harg_clocks B v_q v_Q v_w upper n B_q N hN }


def capChargeDescription_mono {a d : ℕ}
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    {clocks clocks' : Bool → Set (ℂ × ℂ)}
    (hcl : ∃ T_cl : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ clocks' upper → T_cl < ‖Q‖ → (q, Q) ∈ clocks upper)
    {inner inner' : Bool → Set ℂ} (hin : ∀ upper, inner' upper ⊆ inner upper)
    {room room' : Set (ComplexSpace a)} (hrm : room' ⊆ room)
    {spread spread' : ℝ} (hsp' : 0 < spread') (hsp_le : spread' ≤ spread)
    {cap cap' : ℝ} (hcap_le : cap' ≤ cap)
    {F F' : ℂ → ℂ → ComplexSpace a → ℂ} (hF_eq : F = F')
    (B : AdditiveChargeDescription d radius clocks inner room spread cap F) :
    AdditiveChargeDescription d radius' clocks' inner' room' spread' cap' F' :=
  let piece (upper : Bool) (n : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
      CapPiece a d radius' (inner' upper) room' spread' cap' :=
    CapPiece.mono hr' hr_le (hin upper) hrm hsp' hsp_le hcap_le (CapPiece.ofBase B upper n π)
  { prefactors := B.prefactors
    fringe := B.fringe
    fringe_analytic := fun upper n π => (piece upper n π).fringe_analytic
    fringe_gevrey := fun upper n π => (piece upper n π).fringe_gevrey
    fringe_remainder := fun upper K => by
      obtain ⟨T_cl, hT_cl⟩ := hcl
      obtain ⟨prop₀, hprop₀, hrem⟩ := B.fringe_remainder upper K
      refine ⟨prop₀, hprop₀, fun prop hprop_pos hprop_le => ?_⟩
      obtain ⟨T, decay, constant, hdec, hconst, hb⟩ := hrem prop hprop_pos hprop_le
      refine ⟨max T T_cl, decay, constant, hdec, hconst,
        fun q Q hqQ hQT w hw R hR_low hR_up hqR J hJ_low hJ_up => ?_⟩
      have hR_nn : 0 ≤ R := by nlinarith [norm_nonneg Q, hR_low, hsp']
      have hR_low_base : ‖Q‖ ≤ 4 * spread * R := by nlinarith [hR_low, hsp_le, hR_nn]
      have hR_up_base : R ≤ 4 * spread * ‖Q‖ := by nlinarith [hR_up, hsp_le, norm_nonneg Q]
      rw [← hF_eq]
      exact hb q Q (hT_cl upper hqQ (lt_of_le_of_lt (le_max_right _ _) hQT))
        (lt_of_le_of_lt (le_max_left _ _) hQT) w (hrm hw) R hR_low_base hR_up_base
        (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR_nn)) J hJ_low hJ_up
    formal := B.formal
    formal_analytic := fun upper n π => (piece upper n π).formal_analytic
    formal_bound := fun upper n π => (piece upper n π).formal_bound
    inner_formal := fun upper n π => (piece upper n π).inner_formal
    infinite := B.infinite
    infinite_analytic := fun upper n π => (piece upper n π).infinite_analytic
    infinite_anchor := fun upper n π => (piece upper n π).infinite_anchor
    infinite_formal := fun upper n π => (piece upper n π).infinite_formal
    boundedPrefactors := B.boundedPrefactors
    boundedFormal := B.boundedFormal
    boundedFormal_analytic := fun upper n π κ =>
      (B.boundedFormal_analytic upper n π κ).mono (Set.prod_mono (hin upper) hrm)
    bounded_transition := fun upper n B_q N hN => by
      obtain ⟨T_cl, hT_cl⟩ := hcl
      obtain ⟨prop₀, hprop₀, htr⟩ := B.bounded_transition upper n B_q N hN
      refine ⟨prop₀, hprop₀, fun prop hprop_pos hprop_le => ?_⟩
      obtain ⟨T, constant, hconst, hb⟩ := htr prop hprop_pos hprop_le
      refine ⟨max T T_cl, constant, hconst,
        fun q Q hqQ hqB hQT w hw R hR_low hR_up J hJ_low hJ_up => ?_⟩
      have hR_nn : 0 ≤ R := by nlinarith [norm_nonneg Q, hR_low, hsp']
      have hR_low_base : ‖Q‖ ≤ 4 * spread * R := by nlinarith [hR_low, hsp_le, hR_nn]
      have hR_up_base : R ≤ 4 * spread * ‖Q‖ := by nlinarith [hR_up, hsp_le, norm_nonneg Q]
      exact hb q Q (hT_cl upper hqQ (lt_of_le_of_lt (le_max_right _ _) hQT)) hqB
        (lt_of_le_of_lt (le_max_left _ _) hQT) w (hrm hw) R hR_low_base hR_up_base J hJ_low hJ_up }


end WordJets

end Hilbert16.AdditiveB
