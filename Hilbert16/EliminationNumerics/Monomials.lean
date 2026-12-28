import Hilbert16.Blueprint.Elimination.Monomials.AtAnchor
import Hilbert16.Blueprint.Elimination.Monomials.BoundedBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.CurrentMonomial
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.Elimination.Monomials.MonomialSensitivity
import Hilbert16.Blueprint.Elimination.Monomials.TwoSidedModerate
import Hilbert16.Blueprint.Elimination.Monomials.Value
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.MonomialAnchors
import Hilbert16.EliminationNumerics.MonomialLocal
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Moderate monomial sensitivity

A two-sided moderate current monomial involves only scales at or below the
first width scale. On the ball of radius `ρ` about the anchor these scales
move by `o(1)` and have jets bounded by powers of `1 + |log ρ|`; the bounded
log remainder has bounded jets. This gives polylogarithmic jets for the
logarithms of the monomial and of the width, comparability with their anchor
values, and vanishing width feedback `ρ ∂ log ρ → 0` in every physical
direction.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {F : FlagSignature m k}

theorem norm_iteratedFDerivWithin_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {u : E → ℝ} {s : Set E} {x : E} {l : ℕ} (hu : ContDiffWithinAt ℝ l u s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ l (fun y => c * u y) s x‖ = |c| * ‖iteratedFDerivWithin ℝ l u s x‖ := by
  have h := iteratedFDerivWithin_const_smul_apply (a := c) hu hs hx
  have hfun : (fun y => c * u y) = c • u := by funext y; simp [smul_eq_mul]
  rw [hfun, h, norm_smul, Real.norm_eq_abs]

section Chart

variable (C : CurrentScaleChart F n) (W : CurrentWidth C)

theorem moderate_log_bound {β : Space m} (hmod : TwoSidedModerate C W β) :
    ∃ N : ℕ, ∀ᶠ q in atTop,
      |∑ i, β i * anchorScale C q i| ≤ N * |Real.log (W.atAnchor q)| := by
  obtain ⟨N, hN⟩ := hmod
  refine ⟨N, ?_⟩
  filter_upwards [hN] with q hqN
  have hρ := atAnchor_pos C W q
  have hm0 := currentMonomial_pos C β q (C.point q)
  have hlogm : Real.log (currentMonomial C β q (C.point q)) = -∑ i, β i * anchorScale C q i := by
    rw [log_currentMonomial]; simp [anchorScale, C.anchor_scale q]
  have h1 := Real.log_le_log (pow_pos hρ N) hqN.1
  have h2 := Real.log_le_log hm0 hqN.2
  rw [Real.log_pow] at h1
  rw [Real.log_inv, Real.log_pow] at h2
  rw [hlogm] at h1 h2
  rw [abs_le]
  have := neg_abs_le (Real.log (W.atAnchor q))
  have := le_abs_self (Real.log (W.atAnchor q))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  constructor <;> nlinarith

theorem log_currentMonomial_fun (β : Space m) (q : ℕ) :
    (fun y => Real.log (currentMonomial C β q y)) =
      fun y => ∑ i, (-β i) * C.scale q y i := by
  funext y
  rw [log_currentMonomial]
  simp [Finset.sum_neg_distrib]

theorem log_width_fun (q : ℕ) :
    (fun y => Real.log (W.value q y)) =
      fun y => (∑ i, (-W.exponent i) * C.scale q y i) + (-1) * W.logRemainder q y 0 := by
  funext y
  rw [log_width_value]
  simp [Finset.sum_neg_distrib]
  ring

theorem mul_pow_le_mul_pow {L K K' : ℝ} {P P' : ℕ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hPP : P ≤ P') : K * L ^ P ≤ K' * L ^ P' :=
  mul_le_mul hKK (pow_le_pow_right₀ hL hPP) (by positivity) (hK.trans hKK)

/-- Displacement of a scale combination supported at or below the first width scale. -/
theorem combo_disp (γ : Space m) (hγ : ∀ i, i < W.first → γ i = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      |∑ i, γ i * C.scale q x i - ∑ i, γ i * anchorScale C q i| ≤
        K * logLoss C W q ^ P * W.atAnchor q := by
  obtain ⟨Kp, hKp, Pp, hp⟩ := uniformize_bounds (fun i => W.first ≤ i)
    (fun i K P q => ∀ x ∈ localRoom C W q,
      |C.scale q x i - anchorScale C q i| ≤ K * logLoss C W q ^ P * W.atAnchor q)
    (fun i K K' P P' q hK hKK hPP h => pointClaim_mono C W i K K' P P' q hK hKK hPP h)
    (pointClaim_all C W)
  refine ⟨(∑ i, |γ i|) * Kp, by positivity, Pp, ?_⟩
  filter_upwards [hp] with q hpq x hx
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul]
  by_cases hi : W.first ≤ i
  · have := mul_le_mul_of_nonneg_left (hpq i hi x hx) (abs_nonneg (γ i))
    linarith [show |γ i| * (Kp * logLoss C W q ^ Pp * W.atAnchor q) =
      |γ i| * Kp * logLoss C W q ^ Pp * W.atAnchor q by ring]
  · rw [hγ i (not_le.1 hi)]; simp

/-- Jets of a scale combination supported at or below the first width scale. -/
theorem combo_jets (γ : Space m) (hγ : ∀ i, i < W.first → γ i = 0) (order : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      ∀ l, 1 ≤ l → l ≤ order →
        ‖iteratedFDerivWithin ℝ l (fun y => ∑ i, γ i * C.scale q y i) (C.domain q) x‖ ≤
          K * logLoss C W q ^ P := by
  obtain ⟨Kj, hKj, Pj, hj⟩ := uniformize_bounds (fun i => W.first ≤ i)
    (fun i K P q => ∀ x ∈ localRoom C W q, ∀ l, 1 ≤ l → l ≤ order →
      ‖iteratedFDeriv ℝ l (fun y => C.scale q y i) x‖ ≤ K * logLoss C W q ^ P)
    (fun i K K' P P' q hK hKK hPP h => jetClaim_mono C W order i K K' P P' q hK hKK hPP h)
    (jetClaim_all C W order)
  refine ⟨(∑ i, |γ i|) * Kj, by positivity, Pj, ?_⟩
  filter_upwards [hj, eventually_localRoom_subset_domain C W] with q hjq hsub x hx l h1 h2
  have hxD := hsub hx
  have hopen := C.domain_open q
  refine (norm_iteratedFDerivWithin_lincomb_le (l := l) Finset.univ γ
    (fun i y => C.scale q y i) hopen.uniqueDiffOn hxD fun i _ =>
      ((scale_component_smooth C q i) x hxD).of_le (by simp)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : W.first ≤ i
  · rw [iteratedFDerivWithin_of_isOpen l hopen hxD]
    have := mul_le_mul_of_nonneg_left (hjq i hi x hx l h1 h2) (abs_nonneg (γ i))
    linarith [show |γ i| * (Kj * logLoss C W q ^ Pj) = |γ i| * Kj * logLoss C W q ^ Pj by ring]
  · rw [hγ i (not_le.1 hi)]; simp

theorem remainder_disp : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
    |W.logRemainder q x 0 - W.logRemainder q (C.point q) 0| ≤ K * W.atAnchor q := by
  obtain ⟨KB, hKB, hBlip⟩ := jets_lipschitz C W W.remainder_jets
  refine ⟨KB, hKB, ?_⟩
  filter_upwards [eventually_localRoom_subset_domain C W] with q hsub x hx
  have := hBlip q hsub x hx
  rw [← Pi.sub_apply]
  exact (norm_le_pi_norm _ 0).trans this

theorem remainder_jets_bound (order : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in atTop,
    ∀ x ∈ localRoom C W q, ∀ l, l ≤ order →
      ‖iteratedFDerivWithin ℝ l (fun y => W.logRemainder q y 0) (C.domain q) x‖ ≤ K := by
  obtain ⟨CB, hCB, hCBb⟩ := jets_uniform W.remainder_jets order
  refine ⟨CB, hCB, ?_⟩
  filter_upwards [eventually_localRoom_subset_domain C W] with q hsub x hx l hl
  have hxD := hsub hx
  have hopen := C.domain_open q
  rw [iteratedFDerivWithin_of_isOpen l hopen hxD]
  exact (norm_iteratedFDeriv_component_le
    ((W.remainder_jets.smooth q).contDiffAt (hopen.mem_nhds hxD)) (by simp) 0).trans
    (hCBb l hl q x hxD)

theorem remainder_component_smooth (q : ℕ) :
    ContDiffOn ℝ ⊤ (fun y => W.logRemainder q y 0) (C.domain q) :=
  (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (W.remainder_jets.smooth q)

theorem combo_smooth (γ : Space m) (q : ℕ) :
    ContDiffOn ℝ ⊤ (fun y => ∑ i, γ i * C.scale q y i) (C.domain q) :=
  ContDiffOn.sum fun i _ => contDiffOn_const.mul (scale_component_smooth C q i)

/-- Jets of the logarithm of a moderate monomial. -/
theorem monomial_log_jets {β : Space m} (hmod : TwoSidedModerate C W β) (order : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      ∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun y => Real.log (currentMonomial C β q y)) x‖ ≤
          K * logLoss C W q ^ P := by
  obtain ⟨N, hN⟩ := moderate_log_bound C W hmod
  have hβ0 := moderate_exponent_zero C W hmod
  have hnβ0 : ∀ i, i < W.first → -β i = 0 := fun i hi => by rw [hβ0 i hi, neg_zero]
  obtain ⟨Kd, hKd, Pd, hd⟩ := combo_disp C W β hβ0
  obtain ⟨Kj, hKj, Pj, hj⟩ := combo_jets C W (fun i => -β i) hnβ0 order
  refine ⟨N + 1 + Kj, by positivity, 1 + Pj, ?_⟩
  filter_upwards [hN, hd, hj, eventually_small C W Kd Pd one_pos,
    eventually_localRoom_subset_domain C W] with q hNq hdq hjq hsmall hsub x hx j hj'
  have hL := one_le_logLoss C W q
  rw [log_currentMonomial_fun]
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have heq : ∑ i, (-β i) * C.scale q x i = -(∑ i, β i * anchorScale C q i) -
        (∑ i, β i * C.scale q x i - ∑ i, β i * anchorScale C q i) := by
      simp only [neg_mul, Finset.sum_neg_distrib]; ring
    rw [heq]
    have h1 := abs_sub (-(∑ i, β i * anchorScale C q i))
      (∑ i, β i * C.scale q x i - ∑ i, β i * anchorScale C q i)
    rw [abs_neg] at h1
    have h2 : |Real.log (W.atAnchor q)| ≤ logLoss C W q := by unfold logLoss; linarith
    have h3 : (N : ℝ) * |Real.log (W.atAnchor q)| ≤ N * logLoss C W q :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    have h4 : (N + 1 : ℝ) * logLoss C W q ≤ (N + 1 + Kj) * logLoss C W q ^ (1 + Pj) := by
      have := mul_pow_le_mul_pow (K := (N + 1 : ℝ)) (K' := N + 1 + Kj) (P := 1) (P' := 1 + Pj) hL
        (by positivity) (by linarith) (by omega)
      rwa [pow_one] at this
    nlinarith [hdq x hx]
  · rw [← iteratedFDerivWithin_of_isOpen j (C.domain_open q) (hsub hx)]
    refine (hjq x hx j hpos hj').trans ?_
    exact mul_pow_le_mul_pow hL hKj (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by omega)

/-- Jets of the logarithm of the width. -/
theorem width_log_jets (order : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      ∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun y => Real.log (W.value q y)) x‖ ≤ K * logLoss C W q ^ P := by
  have hnα0 : ∀ i, i < W.first → -W.exponent i = 0 := fun i hi => by
    rw [W.before_first i hi, neg_zero]
  obtain ⟨Kd, hKd, Pd, hd⟩ := combo_disp C W W.exponent W.before_first
  obtain ⟨KB, hKB, hB⟩ := remainder_disp C W
  obtain ⟨Kj, hKj, Pj, hj⟩ := combo_jets C W (fun i => -W.exponent i) hnα0 order
  obtain ⟨CB, hCB, hCBb⟩ := remainder_jets_bound C W order
  refine ⟨2 + Kj + CB, by positivity, 1 + Pj, ?_⟩
  filter_upwards [hd, hB, hj, hCBb, eventually_small C W (Kd + KB) Pd one_pos,
    eventually_localRoom_subset_domain C W] with q hdq hBq hjq hCBq hsmall hsub x hx j hj'
  have hL := one_le_logLoss C W q
  have hρ := atAnchor_pos C W q
  have hxD := hsub hx
  have hopen := C.domain_open q
  rw [log_width_fun]
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have heq : (∑ i, (-W.exponent i) * C.scale q x i) + (-1) * W.logRemainder q x 0 =
        Real.log (W.atAnchor q) - (∑ i, W.exponent i * C.scale q x i -
          ∑ i, W.exponent i * anchorScale C q i) -
        (W.logRemainder q x 0 - W.logRemainder q (C.point q) 0) := by
      rw [log_atAnchor]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    rw [heq]
    have h1 := abs_sub (Real.log (W.atAnchor q) - (∑ i, W.exponent i * C.scale q x i -
      ∑ i, W.exponent i * anchorScale C q i))
      (W.logRemainder q x 0 - W.logRemainder q (C.point q) 0)
    have h2 := abs_sub (Real.log (W.atAnchor q))
      (∑ i, W.exponent i * C.scale q x i - ∑ i, W.exponent i * anchorScale C q i)
    have hdx := hdq x hx
    have hBx := hBq x hx
    have hLP : 1 ≤ logLoss C W q ^ Pd := one_le_pow₀ hL
    have hKBρ : KB * W.atAnchor q ≤ KB * logLoss C W q ^ Pd * W.atAnchor q := by
      have := mul_le_mul_of_nonneg_left hLP hKB
      nlinarith
    have h3 : |Real.log (W.atAnchor q)| ≤ logLoss C W q := by unfold logLoss; linarith
    have h4 : (2 : ℝ) * logLoss C W q ≤ (2 + Kj + CB) * logLoss C W q ^ (1 + Pj) := by
      have := mul_pow_le_mul_pow (K := (2 : ℝ)) (K' := 2 + Kj + CB) (P := 1) (P' := 1 + Pj) hL
        (by norm_num) (by linarith) (by omega)
      rwa [pow_one] at this
    nlinarith
  · rw [← iteratedFDerivWithin_of_isOpen j hopen hxD]
    have hcd1 : ContDiffWithinAt ℝ j (fun y => ∑ i, (-W.exponent i) * C.scale q y i)
        (C.domain q) x := (combo_smooth C (fun i => -W.exponent i) q x hxD).of_le (by simp)
    have hcd2 : ContDiffWithinAt ℝ j (fun y => (-1 : ℝ) * W.logRemainder q y 0)
        (C.domain q) x :=
      (contDiffWithinAt_const.mul (remainder_component_smooth C W q x hxD)).of_le (by simp)
    rw [fun_iteratedFDerivWithin_add_apply hcd1 hcd2 hopen.uniqueDiffOn hxD]
    refine (norm_add_le _ _).trans ?_
    have hB1 : ‖iteratedFDerivWithin ℝ j (fun y => (-1 : ℝ) * W.logRemainder q y 0)
        (C.domain q) x‖ ≤ CB := by
      rw [norm_iteratedFDerivWithin_const_mul (-1)
        ((remainder_component_smooth C W q x hxD).of_le (by simp)) hopen.uniqueDiffOn hxD]
      simp only [abs_neg, abs_one, one_mul]
      exact hCBq x hx j hj'
    have hα1 := hjq x hx j hpos hj'
    have h5 : Kj * logLoss C W q ^ Pj ≤ Kj * logLoss C W q ^ (1 + Pj) :=
      mul_pow_le_mul_pow hL hKj le_rfl (by omega)
    have h6 : CB ≤ CB * logLoss C W q ^ (1 + Pj) := le_mul_of_one_le_right hCB (one_le_pow₀ hL)
    have h7 : 0 ≤ 2 * logLoss C W q ^ (1 + Pj) := by positivity
    nlinarith

theorem monomial_ratio {β : Space m} (hmod : TwoSidedModerate C W β) :
    ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      1 / 2 ≤ currentMonomial C β q x / currentMonomial C β q (C.point q) ∧
        currentMonomial C β q x / currentMonomial C β q (C.point q) ≤ 2 := by
  obtain ⟨Kd, hKd, Pd, hd⟩ := combo_disp C W β (moderate_exponent_zero C W hmod)
  filter_upwards [hd, eventually_small C W Kd Pd (by norm_num : (0 : ℝ) < 1 / 4)]
    with q hdq hsmall x hx
  have hratio : currentMonomial C β q x / currentMonomial C β q (C.point q) =
      Real.exp (-(∑ i, β i * C.scale q x i - ∑ i, β i * anchorScale C q i)) := by
    unfold currentMonomial
    rw [← Real.exp_sub]
    congr 1
    simp only [scale_at_point]
    ring
  rw [hratio]
  exact exp_mem_half_two (by rw [abs_neg]; exact (hdq x hx).trans hsmall)

theorem width_ratio :
    ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      1 / 2 ≤ W.value q x / W.atAnchor q ∧ W.value q x / W.atAnchor q ≤ 2 := by
  obtain ⟨Kd, hKd, Pd, hd⟩ := combo_disp C W W.exponent W.before_first
  obtain ⟨KB, hKB, hB⟩ := remainder_disp C W
  filter_upwards [hd, hB, eventually_small C W (Kd + KB) Pd (by norm_num : (0 : ℝ) < 1 / 4)]
    with q hdq hBq hsmall x hx
  have hL := one_le_logLoss C W q
  have hρ := atAnchor_pos C W q
  have hratio : W.value q x / W.atAnchor q = Real.exp (-(∑ i, W.exponent i * C.scale q x i -
      ∑ i, W.exponent i * anchorScale C q i) -
      (W.logRemainder q x 0 - W.logRemainder q (C.point q) 0)) := by
    unfold CurrentWidth.atAnchor
    rw [width_value_eq, width_value_eq, ← Real.exp_sub]
    congr 1
    simp only [scale_at_point]
    ring
  rw [hratio]
  refine exp_mem_half_two ?_
  have h1 := abs_sub (-(∑ i, W.exponent i * C.scale q x i -
      ∑ i, W.exponent i * anchorScale C q i))
      (W.logRemainder q x 0 - W.logRemainder q (C.point q) 0)
  rw [abs_neg] at h1
  have hdx := hdq x hx
  have hBx := hBq x hx
  have hLP : 1 ≤ logLoss C W q ^ Pd := one_le_pow₀ hL
  have hKBρ : KB * W.atAnchor q ≤ KB * logLoss C W q ^ Pd * W.atAnchor q := by
    have := mul_le_mul_of_nonneg_left hLP hKB
    nlinarith
  nlinarith

/-- All sensitivity estimates on the power ball of radius `ρ`. -/
theorem sensitivity_estimates {β : Space m} (hmod : TwoSidedModerate C W β) (order : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
      x ∈ C.domain q ∧
      (∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun y => Real.log (currentMonomial C β q y)) x‖ ≤
          K * (1 + |Real.log (W.atAnchor q)|) ^ P) ∧
      (∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun y => Real.log (W.value q y)) x‖ ≤
          K * (1 + |Real.log (W.atAnchor q)|) ^ P) ∧
      (1 / 2 ≤ currentMonomial C β q x / currentMonomial C β q (C.point q) ∧
        currentMonomial C β q x / currentMonomial C β q (C.point q) ≤ 2) ∧
      (1 / 2 ≤ W.value q x / W.atAnchor q ∧ W.value q x / W.atAnchor q ≤ 2) := by
  obtain ⟨K₁, hK₁, P₁, h₁⟩ := monomial_log_jets C W hmod order
  obtain ⟨K₂, hK₂, P₂, h₂⟩ := width_log_jets C W order
  refine ⟨K₁ + K₂ + 1, by positivity, P₁ + P₂, ?_⟩
  filter_upwards [eventually_localRoom_subset_domain C W, h₁, h₂, monomial_ratio C W hmod,
    width_ratio C W] with q hsub hq₁ hq₂ hr₁ hr₂ x hx
  have hL := one_le_logLoss C W q
  refine ⟨hsub hx, fun j hj => ?_, fun j hj => ?_, hr₁ x hx, hr₂ x hx⟩
  · exact (hq₁ x hx j hj).trans (mul_pow_le_mul_pow hL hK₁ (by linarith) (by omega))
  · exact (hq₂ x hx j hj).trans (mul_pow_le_mul_pow hL hK₂ (by linarith) (by omega))

end Chart

end Hilbert16.EliminationNumerics

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics Filter Metric Set
open scoped Topology

theorem moderate_monomial_sensitivity_proof {m k n : ℕ} {F : FlagSignature m k}
    (C : CurrentScaleChart F n) (W : CurrentWidth C) (exponent : Space m)
    (hmoderate : TwoSidedModerate C W exponent) :
    Tendsto W.atAnchor atTop (𝓝 0) ∧
    (∀ order : ℕ, Nonempty (MonomialSensitivity C W exponent order)) ∧
    ∀ j : Fin n, Tendsto (fun q => W.atAnchor q *
      fderiv ℝ (fun x => Real.log (W.value q x)) (C.point q)
        (Pi.single (Fin.castAdd k j) 1)) atTop (𝓝 0) := by
  refine ⟨atAnchor_tendsto_zero C W, fun order => ?_, fun j => ?_⟩
  · obtain ⟨K, hK, P, h⟩ := sensitivity_estimates C W hmoderate order
    exact ⟨{
      sourceExponent := 1
      sourceExponent_positive := one_pos
      radius := 1
      radius_positive := one_pos
      constant := K
      constant_positive := hK
      logPower := P
      estimates := by
        filter_upwards [h] with q hq x hx hfree
        exact hq x ⟨by simpa using hx, hfree⟩ }⟩
  · obtain ⟨K, hK, P, h⟩ := sensitivity_estimates C W hmoderate 1
    have hlim : Tendsto (fun q => K * ((1 + |Real.log (W.atAnchor q)|) ^ P * W.atAnchor q ^ 1))
        atTop (𝓝 0) := by
      have := (tendsto_logLoss_mul_pow (atAnchor_tendsto_zero C W) (atAnchor_pos C W) P 1
        le_rfl).const_mul K
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [h] with q hq
    obtain ⟨-, -, hW, -, -⟩ := hq (C.point q) (center_mem_localRoom C W q)
    have h1 := hW 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    have hv : ‖(Pi.single (Fin.castAdd k j) (1 : ℝ) : Space (n + k))‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      by_cases hi : i = Fin.castAdd k j
      · subst hi; simp
      · simp [hi]
    have hρ := atAnchor_pos C W q
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρ, pow_one]
    calc W.atAnchor q * |fderiv ℝ (fun x => Real.log (W.value q x)) (C.point q)
          (Pi.single (Fin.castAdd k j) 1)|
        ≤ W.atAnchor q * (K * (1 + |Real.log (W.atAnchor q)|) ^ P) := by
          gcongr
          rw [← Real.norm_eq_abs]
          calc _ ≤ ‖fderiv ℝ (fun x => Real.log (W.value q x)) (C.point q)‖ *
                ‖(Pi.single (Fin.castAdd k j) (1 : ℝ) : Space (n + k))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖fderiv ℝ (fun x => Real.log (W.value q x)) (C.point q)‖ * 1 :=
                mul_le_mul_of_nonneg_left hv (norm_nonneg _)
            _ ≤ _ := by rw [mul_one]; exact h1
      _ = K * ((1 + |Real.log (W.atAnchor q)|) ^ P * W.atAnchor q) := by ring

#print axioms moderate_monomial_sensitivity_proof

end Hilbert16.Blueprint.Packages
