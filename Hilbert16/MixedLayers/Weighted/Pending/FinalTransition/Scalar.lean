import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
/-! # Scalar estimates for fixed order transition jets -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem exists_exp_over_buffer (A c P δ : ℝ) (hP : 0 < P) (hδ : 0 < δ) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → 0 ≤ s → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
        Real.exp (A + c * L) ≤ K₀ * Real.exp (δ * G) := by
  refine ⟨max 1 ((|A| + |c|) * P * (Nat.factorial 7 : ℝ) / δ), 1, le_max_left _ _,
      by positivity, ?_⟩
  intro L G s hL _hs0 hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : (|A| + |c|) * P * (Nat.factorial 7 : ℝ) / δ ≤ L :=
    le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by exact_mod_cast Nat.factorial_pos 7
  have hfac : (|A| + |c|) * P * (Nat.factorial 7 : ℝ) ≤ δ * L := by
    have hfac' := (div_le_iff₀ hδ).mp hLP
    rw [mul_comm L δ] at hfac'
    exact hfac'
  have hpow : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le 7
  have hpoly : (|A| + |c|) * P * L ^ 6 ≤ δ * Real.exp L := by
    have hsplit : (|A| + |c|) * P * L ^ 6 =
        ((|A| + |c|) * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := by
      field_simp [hF.ne']
    calc (|A| + |c|) * P * L ^ 6
        = ((|A| + |c|) * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := hsplit
      _ ≤ (δ * L) * (L ^ 6 / (Nat.factorial 7 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac (div_nonneg (pow_nonneg hL0.le 6) hF.le)
      _ = δ * (L ^ 7 / (Nat.factorial 7 : ℝ)) := by ring
      _ ≤ δ * Real.exp L := mul_le_mul_of_nonneg_left hpow hδ.le
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hP5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hden : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
    mul_le_mul_of_nonneg_left hr hP.le
  have hdiv : Real.exp L / (P * L ^ 5) ≤ Real.exp L / (P * Real.rpow L (s + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hPQ hden
  have hG' : Real.exp L / (P * L ^ 5) ≤ G := hdiv.trans hG
  have hAL : A + c * L ≤ (|A| + |c|) * L := by
    have hA : A ≤ |A| * L :=
      le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
    have hc : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
    linarith
  have hlin : (|A| + |c|) * L ≤ δ * (Real.exp L / (P * L ^ 5)) := by
    have hrewδ : δ * (Real.exp L / (P * L ^ 5)) = δ * Real.exp L / (P * L ^ 5) := by ring
    rw [hrewδ, le_div_iff₀ hP5]
    have hrew : (|A| + |c|) * L * (P * L ^ 5) = (|A| + |c|) * P * L ^ 6 := by ring
    rw [hrew]
    exact hpoly
  have hAG : A + c * L ≤ δ * G := by
    calc A + c * L ≤ (|A| + |c|) * L := hAL
      _ ≤ δ * (Real.exp L / (P * L ^ 5)) := hlin
      _ ≤ δ * G := mul_le_mul_of_nonneg_left hG' hδ.le
  calc Real.exp (A + c * L) ≤ Real.exp (δ * G) := Real.exp_le_exp.mpr hAG
    _ = 1 * Real.exp (δ * G) := by ring

/-- A shifted weight `max (1, C exp (θ Re))` is at most `max (1, C) exp (θ Re)` when `θ Re ≥ 0`. -/
theorem shift_weight_le (C θ Re : ℝ) (hθ : 0 ≤ θ * Re) :
    max 1 (C * Real.exp (θ * Re)) ≤ max 1 C * Real.exp (θ * Re) := by
  have hexp : 1 ≤ Real.exp (θ * Re) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hθ
  refine max_le ?_ ?_
  · exact le_trans hexp (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- `(max (1, C exp (θ Re)) / ρ) ^ Nw` loses at most `exp (θ Nw Re)`. -/
theorem shift_power_le (C θ Re ρ : ℝ) (Nw : ℕ) (hρ : 0 < ρ) (hθ : 0 ≤ θ * Re) :
    (max 1 (C * Real.exp (θ * Re)) / ρ) ^ Nw ≤
      (max 1 C / ρ) ^ Nw * Real.exp (θ * (Nw : ℝ) * Re) := by
  have hbase : max 1 (C * Real.exp (θ * Re)) / ρ ≤
      (max 1 C / ρ) * Real.exp (θ * Re) := by
    have hdiv : (max 1 C * Real.exp (θ * Re)) / ρ =
        (max 1 C / ρ) * Real.exp (θ * Re) := by ring
    rw [← hdiv]
    exact div_le_div_of_nonneg_right (shift_weight_le C θ Re hθ) hρ.le
  have hnonneg : 0 ≤ max 1 (C * Real.exp (θ * Re)) / ρ :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)) hρ.le
  have hpow := pow_le_pow_left₀ hnonneg hbase Nw
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hcoeff : (↑Nw * (θ * Re)) = θ * (Nw : ℝ) * Re := by ring
  rw [hcoeff] at hpow
  exact hpow

/-- Once the real part dominates `exp L`, the Cauchy prefactor and the quarter from the shifted
weight leave a full budget of decay. -/
theorem budget_majorant (B cut θNw ε Re A c L Kabs Cpre : ℝ)
    (hcut : cut = max 0 B + 1) (hθ : θNw ≤ 1 / 4) (hRe : 0 ≤ Re)
    (hK : 0 ≤ Kabs) (hC : 0 ≤ Cpre)
    (habs : Real.exp (A + c * L) ≤ Kabs * Real.exp ((3 / 4) * Re)) :
    Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) * Real.exp (A + c * L) ≤
      Kabs * Cpre * Real.exp (cut * ε) * Real.exp (-B * Re) := by
  have hcut1 : cut - 1 = max 0 B := by rw [hcut]; ring
  have hBRe : B * Re ≤ (cut - 1) * Re := by
    rw [hcut1]
    exact mul_le_mul_of_nonneg_right (le_max_right 0 B) hRe
  have hθRe : θNw * Re ≤ (1 / 4) * Re := mul_le_mul_of_nonneg_right hθ hRe
  have hleft : 0 ≤ Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) := by
    positivity
  have hstep : Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) * Real.exp (A + c * L) ≤
      Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
        (Kabs * Real.exp ((3 / 4) * Re)) :=
    mul_le_mul_of_nonneg_left habs hleft
  have hform : Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
      (Kabs * Real.exp ((3 / 4) * Re)) =
      Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) := by
    calc Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
          (Kabs * Real.exp ((3 / 4) * Re))
        = Kabs * Cpre * (Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
            Real.exp ((3 / 4) * Re)) := by ring
      _ = Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) := by
          rw [← Real.exp_add, ← Real.exp_add]
  have hexp : θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re ≤ cut * ε - B * Re := by
    have hlin : θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re ≤
        (1 / 4) * Re + (-cut * (Re - ε)) + (3 / 4) * Re := by linarith
    have hrest : (1 / 4) * Re + (-cut * (Re - ε)) + (3 / 4) * Re =
        cut * ε - (cut - 1) * Re := by ring
    linarith [hBRe]
  have htail : Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) ≤
      Kabs * Cpre * Real.exp (cut * ε - B * Re) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (mul_nonneg hK hC)
  have hsplit : Kabs * Cpre * Real.exp (cut * ε - B * Re) =
      Kabs * Cpre * Real.exp (cut * ε) * Real.exp (-B * Re) := by
    rw [show cut * ε - B * Re = cut * ε + (-B * Re) by ring, Real.exp_add]
    ring
  exact hstep.trans ((le_of_eq hform).trans (htail.trans (le_of_eq hsplit)))


theorem cauchy_exp (N : ℕ) (ε C L : ℝ) (hε : 0 < ε) (hC : 1 ≤ C) :
    (((N : ℝ) + 1) / (ε / (C * Real.exp (L + 1)) ^ (m + 1))) ^ N =
      Real.exp ((N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε +
        (N : ℝ) * ((m : ℝ) + 1) * (Real.log C + 1) + (N : ℝ) * ((m : ℝ) + 1) * L) := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hexp : 0 < C * Real.exp (L + 1) := mul_pos hCpos (Real.exp_pos _)
  have hden : 0 < (C * Real.exp (L + 1)) ^ (m + 1) := pow_pos hexp _
  have hR : 0 < ε / (C * Real.exp (L + 1)) ^ (m + 1) := div_pos hε hden
  have hbase : 0 < ((N : ℝ) + 1) / (ε / (C * Real.exp (L + 1)) ^ (m + 1)) :=
    div_pos (by positivity) hR
  rw [← Real.exp_log hbase, ← Real.exp_nat_mul]
  congr 1
  rw [Real.log_div (by positivity) hR.ne', Real.log_div hε.ne' hden.ne', Real.log_pow,
    Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  ring


theorem real_perturb (j : ℕ) (mass rho : ℝ) (ν : Fin m → ℝ)
    (Z0 Z1 : Fin m → ℂ) (hmass : ∑ l : Fin m, |ν l| ≤ mass) (hrho : 0 ≤ rho)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0)
    (hmove : ∀ l : Fin m, j ≤ l.val → ‖Z1 l - Z0 l‖ ≤ rho) :
    |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤ mass * rho := by
  have habs : |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤
      ∑ l : Fin m, |ν l * ((Z1 l).re - (Z0 l).re)| :=
    Finset.abs_sum_le_sum_abs _ _
  refine habs.trans ?_
  have hterm : ∀ l : Fin m, |ν l * ((Z1 l).re - (Z0 l).re)| ≤ |ν l| * rho := by
    intro l
    by_cases hl : j ≤ l.val
    · rw [abs_mul]
      have hre : |(Z1 l).re - (Z0 l).re| ≤ ‖Z1 l - Z0 l‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (Z1 l - Z0 l)
      exact mul_le_mul_of_nonneg_left (hre.trans (hmove l hl)) (abs_nonneg _)
    · have hlt : l.val < j := Nat.lt_of_not_ge hl
      simp only [hzero l hlt, abs_zero, zero_mul]
      exact le_rfl
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hmass hrho


theorem jet_budget_chain
    (jetNorm Mball δ Rball Cpre thetaNw Rej cut rho Acoeff ccoeff Lj Kabs Kfinal B : ℝ)
    (nmax wordLen : ℕ) (hMball0 : 0 ≤ Mball)
    (hcauchy : jetNorm ≤ Mball / δ ^ wordLen)
    (hdivId : Mball / δ ^ wordLen =
      Mball * (((nmax : ℝ) + 1) / Rball) ^ wordLen)
    (hpowLen : (((nmax : ℝ) + 1) / Rball) ^ wordLen ≤
      (((nmax : ℝ) + 1) / Rball) ^ nmax)
    (hExp : (((nmax : ℝ) + 1) / Rball) ^ nmax = Real.exp (Acoeff + ccoeff * Lj))
    (hMeq : Mball * Real.exp (Acoeff + ccoeff * Lj) =
      Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj))
    (hmaj : Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj) ≤
      Kabs * Cpre * Real.exp (cut * rho) * Real.exp (-B * Rej))
    (hfold : Kabs * Cpre * Real.exp (cut * rho) = Kfinal) :
    jetNorm ≤ Kfinal * Real.exp (-B * Rej) := by
  calc jetNorm ≤ Mball / δ ^ wordLen := hcauchy
    _ = Mball * (((nmax : ℝ) + 1) / Rball) ^ wordLen := hdivId
    _ ≤ Mball * (((nmax : ℝ) + 1) / Rball) ^ nmax :=
        mul_le_mul_of_nonneg_left hpowLen hMball0
    _ = Mball * Real.exp (Acoeff + ccoeff * Lj) := by rw [hExp]
    _ = Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
          Real.exp (Acoeff + ccoeff * Lj) := hMeq
    _ ≤ Kabs * Cpre * Real.exp (cut * rho) * Real.exp (-B * Rej) := hmaj
    _ = Kfinal * Real.exp (-B * Rej) := by rw [hfold]


/-- A fixed maximum word length gives one Cauchy factor for all requested jets. -/
theorem jet_bound_of_ball {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {R M : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hM : 0 ≤ M)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (D : ℕ) (wd : List (ComplexDerivativeSlot d)) (hlen : wd.length ≤ D) :
    ‖complexIndependentJet wd f x‖ ≤ M * (((D : ℝ) + 1) / R) ^ D := by
  let δ : ℝ := R / ((D : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlenR : (wd.length : ℝ) * δ < R := by
    have hle : (wd.length : ℝ) * δ ≤ (D : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hδ.le
    have hfrac : (D : ℝ) / ((D : ℝ) + 1) < 1 := by
      apply (div_lt_one (by positivity)).mpr
      linarith
    have hh := mul_lt_mul_of_pos_left hfrac hR
    have heq : (D : ℝ) * δ = R * ((D : ℝ) / ((D : ℝ) + 1)) := by dsimp [δ]; ring
    exact hle.trans_lt (by rw [heq]; simpa only [mul_one] using hh)
  have hx : x ∈ Metric.ball x (R - (wd.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    linarith
  have hc := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbound wd hδ hx
  have hbase : 1 ≤ ((D : ℝ) + 1) / R := by
    rw [one_le_div hR]
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  calc _ ≤ M / δ ^ wd.length := hc
    _ = M * (((D : ℝ) + 1) / R) ^ wd.length := by
      dsimp [δ]
      rw [div_eq_mul_inv, ← inv_pow, inv_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hlen) hM

end Hilbert16.MixedLayers.FinalTransitionProof
