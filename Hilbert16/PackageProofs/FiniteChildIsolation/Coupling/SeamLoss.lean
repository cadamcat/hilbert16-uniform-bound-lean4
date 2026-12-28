import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Vanishing logarithmic losses for the original join costs

Exponential derivative and reciprocal bounds give logarithmic costs
that are negligible against the same original join cost.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Set Filter Hilbert16.Blueprint
open scoped Topology

private lemma poly2_exp_neg_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => t ^ 2 * (1 + Real.log t) ^ N * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 2))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 ≤ Real.log t := Real.log_nonneg ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos : (0 : ℝ) ≤ 1 + Real.log t := by
      have : 0 ≤ Real.log t := Real.log_nonneg ht
      linarith
    have hle : 1 + Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
      linarith
    have hpow : (1 + Real.log t) ^ N ≤ t ^ N := pow_le_pow_left₀ hpos hle N
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc t ^ 2 * (1 + Real.log t) ^ N * Real.exp (-t)
        = t ^ 2 * ((1 + Real.log t) ^ N * Real.exp (-t)) := by ring
      _ ≤ t ^ 2 * (t ^ N * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) (by positivity)
      _ = t ^ (N + 2) * Real.exp (-t) := by
          have : t ^ 2 * (t ^ N * Real.exp (-t)) = (t ^ 2 * t ^ N) * Real.exp (-t) := by ring
          rw [this, ← pow_add, add_comm 2 N]

private lemma K_le_of_bounds {M g' w' cw w_inv Lu c C_cw : ℝ}
    (hM : 0 ≤ M) (hcw : 0 ≤ cw) (hcw_le : cw ≤ C_cw)
    (hLu : 1 ≤ Lu) (hc : 0 ≤ c)
    (hg : g' ≤ Real.exp (c * Lu))
    (hw' : w' ≤ Real.exp (c * Lu))
    (hw_inv : w_inv ≤ Real.exp (c * Lu))
    (hg0 : 0 ≤ g') (hw'_nonneg : 0 ≤ w') (hw_inv0 : 0 ≤ w_inv) :
    M * (1 + g' + cw * w' * w_inv) * w_inv ≤
      (M * (2 + C_cw)) * Real.exp (3 * c * Lu) := by
  have hpos_cL : 0 ≤ c * Lu := mul_nonneg hc (by linarith)
  have h1_le_exp : 1 ≤ Real.exp (c * Lu) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp_of_le hpos_cL
  have hexp_le_2 : Real.exp (c * Lu) ≤ Real.exp (2 * c * Lu) := by
    apply Real.exp_le_exp_of_le
    nlinarith
  have hexp_le_3 : Real.exp (2 * c * Lu) ≤ Real.exp (3 * c * Lu) := by
    apply Real.exp_le_exp_of_le
    nlinarith
  have h_prod : cw * w' * w_inv ≤ C_cw * Real.exp (2 * c * Lu) := by
    have hww : w' * w_inv ≤ Real.exp (c * Lu) * Real.exp (c * Lu) :=
      mul_le_mul hw' hw_inv hw_inv0 (Real.exp_pos _).le
    rw [← Real.exp_add] at hww
    have heq : c * Lu + c * Lu = 2 * c * Lu := by ring
    rw [heq] at hww
    have hC_pos : 0 ≤ C_cw := hcw.trans hcw_le
    calc cw * w' * w_inv
        = cw * (w' * w_inv) := by ring
      _ ≤ C_cw * Real.exp (2 * c * Lu) :=
        mul_le_mul hcw_le hww (mul_nonneg hw'_nonneg hw_inv0) hC_pos
  have h_sum : 1 + g' + cw * w' * w_inv ≤ (2 + C_cw) * Real.exp (2 * c * Lu) := by
    calc 1 + g' + cw * w' * w_inv
        ≤ Real.exp (c * Lu) + Real.exp (c * Lu) + C_cw * Real.exp (2 * c * Lu) := by
          linarith [h1_le_exp, hg, h_prod]
      _ ≤ Real.exp (2 * c * Lu) + Real.exp (2 * c * Lu) + C_cw * Real.exp (2 * c * Lu) := by
          linarith [hexp_le_2]
      _ = (2 + C_cw) * Real.exp (2 * c * Lu) := by ring
  have hM_sum : 0 ≤ M * (1 + g' + cw * w' * w_inv) := by
    have : 0 ≤ 1 + g' + cw * w' * w_inv := by
      have : 0 ≤ cw * w' * w_inv := mul_nonneg (mul_nonneg hcw hw'_nonneg) hw_inv0
      linarith [hg0]
    exact mul_nonneg hM this
  have hpos_C : 0 ≤ M * ((2 + C_cw) * Real.exp (2 * c * Lu)) := by
    have : 0 ≤ 2 + C_cw := by linarith [hcw.trans hcw_le]
    exact mul_nonneg hM (mul_nonneg this (Real.exp_pos _).le)
  calc M * (1 + g' + cw * w' * w_inv) * w_inv
      ≤ (M * ((2 + C_cw) * Real.exp (2 * c * Lu))) * Real.exp (c * Lu) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_sum hM) hw_inv hw_inv0 hpos_C
    _ = (M * (2 + C_cw)) * (Real.exp (2 * c * Lu) * Real.exp (c * Lu)) := by ring
    _ = (M * (2 + C_cw)) * Real.exp (3 * c * Lu) := by
        rw [← Real.exp_add]
        have : 2 * c * Lu + c * Lu = 3 * c * Lu := by ring
        rw [this]

private lemma real_log_max_one_mul_exp_le {C c L : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hLC : Real.log C ≤ L) :
    Real.log (max 1 (C * Real.exp (c * L))) ≤ (1 + c) * L := by
  have hexp_ge : 1 ≤ Real.exp (c * L) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp_of_le (mul_nonneg hc hL)
  have hprod_ge : 1 ≤ C * Real.exp (c * L) := by
    nlinarith
  rw [max_eq_right hprod_ge]
  have hposC : 0 < C := by linarith
  have hexp_pos : 0 < Real.exp (c * L) := Real.exp_pos _
  rw [Real.log_mul hposC.ne' hexp_pos.ne', Real.log_exp]
  linarith

def seamCutoffRatio {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (M : ℝ) (g w : ℝ → ℝ) (u : ℝ) : ℝ :=
  if (T.geometry.room sign j).start < u then
    Real.log (max 1 (M * (1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u) / w u)) /
      T.path.joinCost j u
  else 0

theorem seamCutoffRatio_nonneg {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (M : ℝ) (hM : 0 ≤ M) (g w : ℝ → ℝ)
    (hw_pos : ∀ u, (T.geometry.room sign j).start < u → 0 < w u) (u : ℝ) :
    0 ≤ seamCutoffRatio T sign j M g w u := by
  unfold seamCutoffRatio
  split_ifs with hu
  · have hpos : 0 < w u := hw_pos u hu
    have hcw : 0 ≤ (T.geometry.room sign j).collarWidth u :=
      ((T.geometry.room sign j).collar_positive u hu).le
    have hK_nonneg : 0 ≤ M * (1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u) / w u := by
      have hnum : 0 ≤ 1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u := by
        have : 0 ≤ (T.geometry.room sign j).collarWidth u * |deriv w u| / w u :=
          div_nonneg (mul_nonneg hcw (abs_nonneg _)) hpos.le
        linarith [abs_nonneg (deriv g u)]
      exact div_nonneg (mul_nonneg hM hnum) hpos.le
    have hlog : 0 ≤ Real.log (max 1 (M * (1 + |deriv g u| + (T.geometry.room sign j).collarWidth u * |deriv w u| / w u) / w u)) := by
      rw [← Real.log_one]
      exact Real.log_le_log (by positivity) (le_max_left 1 _)
    have hjoin : 0 < T.path.joinCost j u := by
      unfold FreePath.joinCost FreePath.scale
      have hrate : 0 < T.path.rate j u := T.geometry.rates_positive sign j u hu
      exact div_pos (Real.exp_pos _) hrate
    exact div_nonneg hlog hjoin.le
  · rfl

open scoped Topology in
theorem seamCutoffRatio_tendsto_zero {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (M : ℝ) (hM : 0 ≤ M)
    (g w : ℝ → ℝ) (c_g c_w U_g : ℝ)
    (hslope : ∀ u, U_g < u → |deriv g u| ≤ Real.exp (c_g * T.path.referenceLog j u))
    (hw_pos : ∀ u, (T.geometry.room sign j).start < u → 0 < w u)
    (hw_cw : ∀ u, (T.geometry.room sign j).start < u → w u ≤ (T.geometry.room sign j).collarWidth u)
    (hw_deriv : ∀ u, (T.geometry.room sign j).start < u → |deriv w u| ≤ Real.exp (c_w * T.path.referenceLog j u))
    (hw_inv : ∀ u, (T.geometry.room sign j).start < u → 1 / w u ≤ Real.exp (c_w * T.path.referenceLog j u)) :
    Tendsto (seamCutoffRatio T sign j M g w) atTop (𝓝 0) := by
  let G := T.geometry
  let P := T.path
  let B := G.room sign j
  let L := P.referenceLog j
  let C_cw := G.constant * G.epsilon j
  let c := |c_g| + |c_w| + 1
  let C_M := max 1 (M * (2 + C_cw))
  let C_log := 1 + 3 * c
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hcg : c_g ≤ c := by
    dsimp [c]
    linarith [le_abs_self c_g, abs_nonneg c_w]
  have hcw : c_w ≤ c := by
    dsimp [c]
    linarith [le_abs_self c_w, abs_nonneg c_g]
  have hC_M : 1 ≤ C_M := le_max_left 1 _
  have hpoly := (poly2_exp_neg_tendsto G.polylogPower).comp (G.reference_diverges j)
  have hbound_lim : Tendsto (fun u => (C_log * G.constant) *
      ((L u) ^ 2 * (1 + Real.log (L u)) ^ G.polylogPower * Real.exp (- L u))) atTop (𝓝 0) := by
    have h := hpoly.const_mul (C_log * G.constant)
    simpa [mul_zero] using h
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards with u
    exact seamCutoffRatio_nonneg T sign j M hM g w hw_pos u
  · filter_upwards [eventually_gt_atTop B.start,
        eventually_gt_atTop U_g,
        (G.reference_diverges j).eventually_ge_atTop 1,
        (G.reference_diverges j).eventually_ge_atTop G.constant,
        (G.reference_diverges j).eventually_ge_atTop (Real.log C_M)] with u huB huU huL1 huLC huLM
    unfold seamCutoffRatio
    rw [if_pos huB]
    have hpos : 0 < w u := hw_pos u huB
    have hcw_nonneg : 0 ≤ B.collarWidth u := (B.collar_positive u huB).le
    have hrate_pos : 0 < P.rate j u := G.rates_positive sign j u huB
    have hrate_bounds := G.real_rate_bounds sign j j u huB
    have hconst_pos : 0 < G.constant := G.constant_positive
    have hC_cw_nonneg : 0 ≤ C_cw :=
      (mul_pos G.constant_positive (G.epsilon_positive j)).le
    have hrate_ge1 : 1 ≤ P.rate j u := by
      calc 1 = G.constant / G.constant := (div_self hconst_pos.ne').symm
        _ ≤ L u / G.constant := div_le_div_of_nonneg_right huLC hconst_pos.le
        _ ≤ P.rate j u := hrate_bounds.1
    have hcw_upper := G.collar_width_upper sign j u huB
    have hcw_le : B.collarWidth u ≤ C_cw := by
      have hsq : 1 ≤ (P.rate j u) ^ 2 := by
        nlinarith
      calc B.collarWidth u
          ≤ G.constant * G.epsilon j / (P.rate j u) ^ 2 := hcw_upper
        _ ≤ G.constant * G.epsilon j / 1 :=
            div_le_div_of_nonneg_left hC_cw_nonneg (by linarith) hsq
        _ = C_cw := by ring
    have hg_le : |deriv g u| ≤ Real.exp (c * L u) := by
      have h1 := hslope u huU
      have h2 : Real.exp (c_g * L u) ≤ Real.exp (c * L u) :=
        Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right hcg (by linarith))
      exact h1.trans h2
    have hw'_le : |deriv w u| ≤ Real.exp (c * L u) := by
      have h1 := hw_deriv u huB
      have h2 : Real.exp (c_w * L u) ≤ Real.exp (c * L u) :=
        Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right hcw (by linarith))
      exact h1.trans h2
    have hwinv_le : 1 / w u ≤ Real.exp (c * L u) := by
      have h1 := hw_inv u huB
      have h2 : Real.exp (c_w * L u) ≤ Real.exp (c * L u) :=
        Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right hcw (by linarith))
      exact h1.trans h2
    have hK_le := K_le_of_bounds hM hcw_nonneg hcw_le huL1 hc hg_le hw'_le hwinv_le
      (abs_nonneg _) (abs_nonneg _) (by positivity)
    have hK_eq : M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| / w u) / w u =
        M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u) := by
      ring
    rw [hK_eq]
    have hK_bound : M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u) ≤
        C_M * Real.exp (3 * c * L u) := by
      calc M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u)
          ≤ (M * (2 + C_cw)) * Real.exp (3 * c * L u) := hK_le
        _ ≤ C_M * Real.exp (3 * c * L u) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le
    have hlog_le : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) ≤
        C_log * L u := by
      have hmax_le : max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u)) ≤
          max 1 (C_M * Real.exp (3 * c * L u)) :=
        max_le_max le_rfl hK_bound
      have hlog_step : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) ≤
          Real.log (max 1 (C_M * Real.exp (3 * c * L u))) :=
        Real.log_le_log (by positivity) hmax_le
      have hlog_exp := real_log_max_one_mul_exp_le (c := 3 * c) hC_M (by positivity) (by linarith) huLM
      exact hlog_step.trans hlog_exp
    have hjoin : P.joinCost j u = Real.exp (L u) / P.rate j u := rfl
    rw [hjoin]
    have hdiv_eq : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) /
        (Real.exp (L u) / P.rate j u) =
        Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) *
          P.rate j u * Real.exp (- L u) := by
      rw [Real.exp_neg]
      field_simp
    rw [hdiv_eq]
    have hrate_le := hrate_bounds.2
    have hexp_nn : 0 ≤ Real.exp (- L u) := (Real.exp_pos _).le
    have hrate_nn : 0 ≤ P.rate j u := hrate_pos.le
    have hlog_nn : 0 ≤ Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) := by
      rw [← Real.log_one]
      exact Real.log_le_log (by positivity) (le_max_left 1 _)
    calc Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) *
          P.rate j u * Real.exp (- L u)
        ≤ (C_log * L u) * (G.constant * L u * (1 + Real.log (L u)) ^ G.polylogPower) * Real.exp (- L u) := by
          have h1 : Real.log (max 1 (M * (1 + |deriv g u| + B.collarWidth u * |deriv w u| * (1 / w u)) * (1 / w u))) * P.rate j u ≤
              (C_log * L u) * (G.constant * L u * (1 + Real.log (L u)) ^ G.polylogPower) :=
            mul_le_mul hlog_le hrate_le hrate_nn (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hexp_nn
      _ = (C_log * G.constant) *
            ((L u) ^ 2 * (1 + Real.log (L u)) ^ G.polylogPower * Real.exp (- L u)) := by ring

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling
