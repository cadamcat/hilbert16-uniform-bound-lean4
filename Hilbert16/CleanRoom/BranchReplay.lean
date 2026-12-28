import Hilbert16.Blueprint.Elimination.CommonDomains.RootCenter
import Hilbert16.Blueprint.Elimination.CommonDomains.RootPerturbation
import Hilbert16.Blueprint.Elimination.CommonDomains.RootReplay
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ReplayCenterFamily
import Hilbert16.EliminationNumerics.Blocks
/-! # A lifted root is close to the center root to every accuracy

A center equation with a regular root, bounded derivatives and a root with
power-bounded derivatives on source balls of one power is a center of the
common-domain root replay. A lifted equation close to it to a high power on
those balls is a perturbation. The replayed branch is a root of the lifted
equation near the center root, so it is the lifted root when that root is
unique near the center root at the anchor. Hence the lifted root is
`C^k`-close to the center root to any accuracy, on source balls of a power
fixed before the equations.
Source: `05-elimination.tex:475–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

/-- A lifted root is `C^k`-close to the center root to any accuracy. -/
theorem branch_replay (n p k a : ℕ) (d : ℕ → ℕ) (r : NumericalWidth) :
    ∃ (sourceExponent : ℕ) (derivativeExponent : ℕ → ℕ) (neededAccuracy : ℕ → ℕ),
    ∀ (α : ℕ → Space n) (E₀ E₁ : ℕ → Space (n + p) → Space p)
      (dom₀ dom₁ : ℕ → Set (Space (n + p))) (root₀ root₁ : ℕ → Space n → Space p)
      {s C L ε : ℝ} (T₀ : ℕ), 0 < s → 0 < C → 0 ≤ L → 0 < ε →
      (∀ q, IsOpen (dom₀ q)) → (∀ q, IsOpen (dom₁ q)) →
      (∀ q, AnalyticOnNhd ℝ (E₀ q) (dom₀ q)) → (∀ q, AnalyticOnNhd ℝ (E₁ q) (dom₁ q)) →
      (∀ q, ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a) ⊆ dom₀ q ∩ dom₁ q) →
      (∀ q, AnalyticOnNhd ℝ (root₀ q) (ball (α q) (s * r.value q ^ a))) →
      (∀ q, ∀ x ∈ ball (α q) (s * r.value q ^ a), E₀ q (Fin.append x (root₀ q x)) = 0 ∧
        ‖root₀ q x - root₀ q (α q)‖ ≤ L * ‖x - α q‖) →
      (∀ q, ∀ x ∈ ball (α q) (s * r.value q ^ a), ∃ e : Space p ≃L[ℝ] Space p,
        fderiv ℝ (fun v => E₀ q (Fin.append x v)) (root₀ q x) = e.toContinuousLinearMap ∧
        ‖e.symm.toContinuousLinearMap‖ ≤ C) →
      (∀ q j, 1 ≤ j → j ≤ max k 2 + 1 →
        ∀ z ∈ ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a),
          ‖iteratedFDeriv ℝ j (E₀ q) z‖ ≤ C) →
      (∀ q j, 1 ≤ j → j ≤ max k 2 + 1 → ∀ x ∈ ball (α q) (s * r.value q ^ a),
        ‖iteratedFDeriv ℝ j (root₀ q) x‖ ≤ C * (r.value q ^ d j)⁻¹) →
      (∀ q j, j ≤ max k 2 + 1 →
        ∀ z ∈ ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a),
          ‖iteratedFDeriv ℝ j (fun y => E₁ q y - E₀ q y) z‖ ≤ C * r.value q ^ T₀) →
      (∀ᶠ q in atTop, ∀ x ∈ ball (α q) (s * r.value q ^ a),
        E₁ q (Fin.append x (root₁ q x)) = 0 ∧
        ∀ v, ‖v - root₀ q (α q)‖ ≤ ε → E₁ q (Fin.append x v) = 0 → v = root₁ q x) →
      ∀ accuracy, neededAccuracy accuracy ≤ T₀ →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ q in atTop,
          ∀ x ∈ ball (α q) (c * r.value q ^ sourceExponent),
            (∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => root₁ q y - root₀ q y) x‖ ≤
              K * r.value q ^ accuracy) ∧
            (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (root₁ q) x‖ ≤
              K * (r.value q ^ derivativeExponent j)⁻¹) := by
  obtain ⟨sE, tE, dE, needed, ha, he, h⟩ := replay_one_center n p k a a 0 (fun _ => 0) d r
  refine ⟨sE, dE, needed, ?_⟩
  intro α E₀ E₁ dom₀ dom₁ root₀ root₁ s C L ε T₀ hs hC hL hε open₀ open₁ ana₀ ana₁ room
    rootAna eqn₀ jac jets rootBound close eqn₁ acc hacc
  have rpos := r.positive
  set s₁ : ℝ := s / (2 * (2 + L)) with hs₁
  have hs₁pos : 0 < s₁ := by positivity
  have hs₁s : s₁ ≤ s := by
    rw [hs₁, div_le_iff₀ (by positivity)]
    nlinarith
  have small : ∀ q, ∀ x ∈ ball (α q) (s₁ * r.value q ^ a), x ∈ ball (α q) (s * r.value q ^ a) :=
    fun q x hx => ball_subset_ball (mul_le_mul_of_nonneg_right hs₁s (pow_pos (rpos q) a).le) hx
  -- The tube of the center lies in the ball about the anchor point.
  have tube : ∀ q, rootTube (α q) (root₀ q) (s₁ * r.value q ^ a) (s₁ * r.value q ^ a) ⊆
      ball (Fin.append (α q) (root₀ q (α q))) (s * r.value q ^ a) := by
    intro q z hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have ra := pow_pos (rpos q) a
    have dx : ‖sourceBlock z - α q‖ < s₁ * r.value q ^ a := by rw [← dist_eq_norm]; exact hz₁
    have lip := (eqn₀ q _ (small q _ hz₁)).2
    rw [mem_ball, dist_eq_norm]
    have split : z - Fin.append (α q) (root₀ q (α q)) =
        Fin.append (sourceBlock z - α q) (unknownBlock z - root₀ q (α q)) := by
      rw [← append_sub_append, append_blocks]
    rw [split]
    refine lt_of_le_of_lt (norm_append_le _ _) (max_lt ?_ ?_)
    · calc ‖sourceBlock z - α q‖ < s₁ * r.value q ^ a := dx
        _ ≤ s * r.value q ^ a := mul_le_mul_of_nonneg_right hs₁s ra.le
    · have u : ‖unknownBlock z - root₀ q (α q)‖ ≤
          ‖unknownBlock z - root₀ q (sourceBlock z)‖ +
            ‖root₀ q (sourceBlock z) - root₀ q (α q)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have key : s₁ * r.value q ^ a + L * (s₁ * r.value q ^ a) < s * r.value q ^ a := by
        have e1 : s₁ * (1 + L) < s := by
          rw [hs₁, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        nlinarith
      calc ‖unknownBlock z - root₀ q (α q)‖
          ≤ s₁ * r.value q ^ a + L * ‖sourceBlock z - α q‖ := by linarith
        _ ≤ s₁ * r.value q ^ a + L * (s₁ * r.value q ^ a) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left dx.le hL)
        _ < s * r.value q ^ a := key
  classical
  let Cn : RootCenter n p k a a 0 (fun _ => 0) d r :=
    { anchor := α
      sourceConstant := s₁
      sourceConstant_positive := hs₁pos
      unknownConstant := s₁
      unknownConstant_positive := hs₁pos
      root := root₀
      root_analytic := fun q => (rootAna q).mono fun x hx => small q x hx
      field := E₀
      domain := dom₀
      domain_open := open₀
      field_analytic := ana₀
      tube_inside := fun q z hz => (room q (tube q hz)).1
      root_equation := fun q x hx => (eqn₀ q x (small q x hx)).1
      jacobian := fun q x =>
        if hx : x ∈ ball (α q) (s * r.value q ^ a) then (jac q x hx).choose
        else ContinuousLinearEquiv.refl ℝ (Space p)
      jacobian_identity := fun q x hx => by
        simp only [small q x hx, ↓reduceDIte]
        exact (jac q x (small q x hx)).choose_spec.1
      constant := C
      constant_positive := hC
      inverse_bound := fun q x hx => by
        simp only [small q x hx, ↓reduceDIte, pow_zero, inv_one, mul_one]
        exact (jac q x (small q x hx)).choose_spec.2
      field_bound := fun q j hj1 hj z hz => by
        simp only [pow_zero, inv_one, mul_one]
        exact jets q j hj1 hj z (tube q hz)
      root_bound := fun q j hj1 hj x hx => rootBound q j hj1 hj x (small q x hx) }
  let P : RootPerturbation Cn T₀ :=
    { field := E₁
      domain := dom₁
      domain_open := open₁
      field_analytic := ana₁
      sourceConstant := s₁
      sourceConstant_positive := hs₁pos
      unknownConstant := s₁
      unknownConstant_positive := hs₁pos
      constant := C
      constant_positive := hC
      estimates := Eventually.of_forall fun q z hz => by
        have hz' : z ∈ rootTube (α q) (root₀ q) (min s₁ s₁ * r.value q ^ a)
            (min s₁ s₁ * r.value q ^ a) := hz
        rw [min_self] at hz'
        exact ⟨(room q (tube q hz')).2, fun j hj => close q j hj z (tube q hz')⟩ }
  obtain ⟨sC, tC, K, hsC, htC, hK, ev⟩ := h Cn T₀ P acc hacc
  refine ⟨sC, K, hsC, hK, ?_⟩
  -- Eventually the trial tube and the source ball are small against `ε`.
  have tends : Tendsto (fun q => tC * r.value q ^ tE + L * (sC * r.value q ^ sE)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q => r.value q ^ tE) atTop (𝓝 0) := by
      have t := r.tends_zero.pow tE
      rwa [zero_pow (by omega)] at t
    have h2 : Tendsto (fun q => r.value q ^ sE) atTop (𝓝 0) := by
      have t := r.tends_zero.pow sE
      rwa [zero_pow (by omega)] at t
    have t := (h1.const_mul tC).add ((h2.const_mul sC).const_mul L)
    simpa only [mul_zero, add_zero] using t
  filter_upwards [ev, eqn₁, tends.eventually (gt_mem_nhds hε)] with q hq h₁ hsmall x hx
  obtain ⟨hball, -, ⟨R⟩⟩ := hq
  -- On the source ball the replayed branch is the lifted root.
  have same : ∀ y ∈ ball (α q) (sC * r.value q ^ sE), R.branch y = root₁ q y := by
    intro y hy
    have hy' : y ∈ ball (α q) (min s₁ s₁ * r.value q ^ a) := hball hy
    rw [min_self] at hy'
    have ya := small q y hy'
    refine (h₁ y ya).2 (R.branch y) ?_ (R.equation y hy)
    have near := R.inside_trial_tube y hy
    have lip := (eqn₀ q y ya).2
    have dy : ‖y - α q‖ < sC * r.value q ^ sE := by rw [← dist_eq_norm]; exact hy
    calc ‖R.branch y - root₀ q (α q)‖
        ≤ ‖R.branch y - root₀ q y‖ + ‖root₀ q y - root₀ q (α q)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ tC * r.value q ^ tE + L * (sC * r.value q ^ sE) :=
          add_le_add near.le (lip.trans (mul_le_mul_of_nonneg_left dy.le hL))
      _ ≤ ε := hsmall.le
  have locally : (fun y => root₁ q y - root₀ q y) =ᶠ[𝓝 x] (fun y => R.branch y - root₀ q y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [same y hy]
  have locally' : root₁ q =ᶠ[𝓝 x] R.branch := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [same y hy]
  refine ⟨fun j hj => ?_, fun j hj1 hj => ?_⟩
  · rw [(locally.iteratedFDeriv ℝ j).eq_of_nhds]
    exact R.comparison j hj x hx
  · rw [(locally'.iteratedFDeriv ℝ j).eq_of_nhds]
    exact R.actual_bounds j hj1 hj x hx

#print axioms branch_replay

end Hilbert16.CleanRoom
