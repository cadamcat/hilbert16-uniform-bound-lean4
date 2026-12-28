import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Uniform independent jets of an ordinary holomorphic function -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

private theorem complexOrdinaryPart_norm_sub_le {n k : ℕ} (x₀ x : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (x - x₀) (Fin.castAdd k i)

/-- Compactness bounds `f` on the closed ordinary ball of radius `3ρ/2`,
which lies in its analytic ball. For an input with ordinary part in the
ball of radius `ρ`, its full ball of radius `ρ/2` has ordinary part in
that compact ball: the ordinary projection decreases norm. Analyticity
of the projection and `complexIndependentJet_bound_of_ball_local`, with
radius share `(ρ/2)/(N+1)`, bound every requested jet. Enlarge the bound
by one and the reciprocal radius share by one before raising it to `N`.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:280–313`. -/
theorem analyticOrdinaryLift_exists_jet_bound {n k : ℕ} {b : Space n}
    {ρ : ℝ} (hρ : 0 < ρ) {f : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (complexify b) (2 * ρ))) (N : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) ρ →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y => f (complexOrdinaryPart y)) x‖ ≤ M := by
  have hK_sub : Metric.closedBall (complexify b) (3 * ρ / 2) ⊆
      Metric.ball (complexify b) (2 * ρ) := fun z hz =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (complexify b) (3 * ρ / 2)).exists_bound_of_continuousOn
      (hf.continuousOn.mono hK_sub)
  have hM₀_nonneg : 0 ≤ M₀ :=
    (norm_nonneg (f (complexify b))).trans
      (hM₀ (complexify b) (Metric.mem_closedBall_self (by positivity)))
  let R : ℝ := ρ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let δ : ℝ := R / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hR (by positivity)
  let share : ℝ := 1 / δ + 1
  have hshare : 1 ≤ share := by
    dsimp [share]
    linarith [one_div_pos.mpr hδ]
  let Mbound : ℝ := (M₀ + 1) * share ^ N
  have hMbound : 1 ≤ Mbound :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hshare)
  refine ⟨Mbound, hMbound, ?_⟩
  intro x hx w hw
  have hord_closed : ∀ y ∈ Metric.ball x R,
      complexOrdinaryPart y ∈ Metric.closedBall (complexify b) (3 * ρ / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hproj := complexOrdinaryPart_norm_sub_le x y
    have hyx : ‖y - x‖ < R := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hy
    have hxb : ‖complexOrdinaryPart x - complexify b‖ < ρ := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hx
    have hsplit : complexOrdinaryPart y - complexify b =
        (complexOrdinaryPart y - complexOrdinaryPart x) +
          (complexOrdinaryPart x - complexify b) := by abel
    have htri : ‖complexOrdinaryPart y - complexify b‖ ≤
        ‖complexOrdinaryPart y - complexOrdinaryPart x‖ +
          ‖complexOrdinaryPart x - complexify b‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hsum : ‖complexOrdinaryPart y - complexOrdinaryPart x‖ +
        ‖complexOrdinaryPart x - complexify b‖ < R + ρ :=
      add_lt_add (lt_of_le_of_lt hproj hyx) hxb
    have hradius : R + ρ = 3 * ρ / 2 := by dsimp [R]; ring
    exact le_of_lt ((htri.trans_lt hsum).trans_eq hradius)
  let g : ComplexSpace (n + k) → ℂ := fun y => f (complexOrdinaryPart y)
  have hana : AnalyticOnNhd ℂ g (Metric.ball x R) := by
    intro y hy
    have hyord : complexOrdinaryPart y ∈ Metric.ball (complexify b) (2 * ρ) :=
      hK_sub (hord_closed y hy)
    exact (hf _ hyord).comp (analyticAt_complexOrdinaryPart_local y)
  have hbnd : ∀ y ∈ Metric.ball x R, ‖g y‖ ≤ M₀ := fun y hy =>
    hM₀ _ (hord_closed y hy)
  have hxball : x ∈ Metric.ball x (R - (w.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    have hlt : (w.length : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hw
    have hmul : (w.length : ℝ) * δ < R := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right hlt hR]
    linarith
  have hjet : ‖complexIndependentJet w g x‖ ≤ M₀ / δ ^ w.length :=
    complexIndependentJet_bound_of_ball_local hana hbnd w hδ hxball
  have hdiv : M₀ / δ ^ w.length = M₀ * (1 / δ) ^ w.length := by
    rw [div_eq_mul_one_div, one_div_pow]
  have hrec_le : 1 / δ ≤ share := by
    dsimp [share]
    linarith
  have hpow : (1 / δ) ^ w.length ≤ share ^ N :=
    (pow_le_pow_left₀ (one_div_nonneg.mpr hδ.le) hrec_le _).trans
      (pow_le_pow_right₀ hshare hw)
  have hpre : M₀ * (1 / δ) ^ w.length ≤ (M₀ + 1) * (1 / δ) ^ w.length :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (one_div_nonneg.mpr hδ.le) _)
  have htail : (M₀ + 1) * (1 / δ) ^ w.length ≤ Mbound := by
    dsimp [Mbound]
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  calc ‖complexIndependentJet w g x‖
      ≤ M₀ / δ ^ w.length := hjet
    _ = M₀ * (1 / δ) ^ w.length := hdiv
    _ ≤ (M₀ + 1) * (1 / δ) ^ w.length := hpre
    _ ≤ Mbound := htail

end Hilbert16.AdditiveA
