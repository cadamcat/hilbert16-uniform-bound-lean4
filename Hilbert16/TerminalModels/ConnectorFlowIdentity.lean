import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.ClockUniqueness
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.NormalizationAnalytic
import Hilbert16.TerminalModels.ScalarDependence
/-! # Physical trajectory identities for polynomial connector transfers -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

theorem normalizedConnector_physical_field (d : ℕ)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x y sign radius s z : ℝ)
    (hv : coefficientPolynomial d clock x y ≠ 0)
    (hsign : sign ≠ 0) (hradius : radius ≠ 0) :
    radius * connectorField d
      (normalizedConnectorCoefficients d clock state x y sign radius, s, fun _ => z) 0 /
        (sign * radius ^ 2) =
      coefficientPolynomial d state (x + sign * radius ^ 2 * s) (y + radius * z) /
        coefficientPolynomial d clock (x + sign * radius ^ 2 * s) (y + radius * z) := by
  unfold connectorField
  rw [normalizedConnector_numerator, normalizedConnector_denominator]
  by_cases hclock : coefficientPolynomial d clock
      (x + sign * radius ^ 2 * s) (y + radius * z) = 0
  · simp [hclock]
  · field_simp

/-- A connector transfer is the state of the original polynomial graph
trajectory. The normalized clock stays in its admitted interval; all clock
velocities remain nonzero on the physical trajectory. -/
theorem connector_transfer_eq_physical {d : ℕ} (K : PolynomialConnectorKernel d)
    (clock state : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x₀ y₀ sign radius : ℝ) (hsign : sign ≠ 0) (hradius : radius ≠ 0)
    (hv : coefficientPolynomial d clock x₀ y₀ ≠ 0)
    (hp : Fin.snoc (normalizedConnectorCoefficients d clock state x₀ y₀ sign radius) 0 ∈
      K.kernel.domain)
    (x y : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b,
      HasDerivAt x (coefficientPolynomial d clock (x t) (y t)) t)
    (hy : ∀ t ∈ Icc a b,
      HasDerivAt y (coefficientPolynomial d state (x t) (y t)) t)
    (hclock : ∀ t ∈ Icc a b, coefficientPolynomial d clock (x t) (y t) ≠ 0)
    (hroom : ∀ t ∈ Icc a b, (x t - x₀) / (sign * radius ^ 2) ∈ Icc (0 : ℝ) 1)
    (hxa : x a = x₀) (hya : y a = y₀) (hxb : x b = x₀ + sign * radius ^ 2) :
    y b = y₀ + radius * K.kernel.transfer
      (Fin.snoc (normalizedConnectorCoefficients d clock state x₀ y₀ sign radius) 0) := by
  let C := coefficientPolynomial d clock
  let S := coefficientPolynomial d state
  let Δ := sign * radius ^ 2
  have hΔ : Δ ≠ 0 := mul_ne_zero hsign (pow_ne_zero 2 hradius)
  let p : Space (connectorDimension d + 1) :=
    Fin.snoc (normalizedConnectorCoefficients d clock state x₀ y₀ sign radius) 0
  let q : ℝ → ℝ := fun t => (x t - x₀) / Δ
  let z : ℝ → ℝ := fun t => K.kernel.solution p (q t)
  let actual : ℝ → ℝ × ℝ := fun t => (x t, y t)
  let predicted : ℝ → ℝ × ℝ := fun t => (x t, y₀ + radius * z t)
  let F : ℝ × ℝ → ℝ × ℝ := fun w => (1, S w.1 w.2 / C w.1 w.2)
  let D : Set (ℝ × ℝ) := {w | C w.1 w.2 ≠ 0}
  let c : ℝ → ℝ := fun t => C (x t) (y t)
  have hC (w : ℝ × ℝ) : AnalyticAt ℝ (fun v : ℝ × ℝ => C v.1 v.2) w :=
    coefficientPolynomial_analytic (fun i j _ => clock i j) Prod.fst Prod.snd w
      (fun _ _ => analyticAt_const) analyticAt_fst analyticAt_snd
  have hS (w : ℝ × ℝ) : AnalyticAt ℝ (fun v : ℝ × ℝ => S v.1 v.2) w :=
    coefficientPolynomial_analytic (fun i j _ => state i j) Prod.fst Prod.snd w
      (fun _ _ => analyticAt_const) analyticAt_fst analyticAt_snd
  have hF (w : ℝ × ℝ) (hw : w ∈ D) : ContDiffAt ℝ 1 F w :=
    (analyticAt_const.prod ((hS w).div (hC w) hw)).contDiffAt
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn c (Icc a b) := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun v : ℝ × ℝ => C v.1 v.2) (f := fun s => (x s, y s))
      (hC (x t, y t)).continuousAt
      ((hxc t ht).prodMk (hyc t ht))
  have hq (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt q (c t / Δ) t :=
    (hx t ht |>.sub_const x₀).div_const Δ
  have hfield (s w : ℝ) :
      K.kernel.field (p, s, w) = connectorField d
        (normalizedConnectorCoefficients d clock state x₀ y₀ sign radius, s, fun _ => w) 0 := by
    rw [K.field]
    simp [scalarState, p]
  have hpredD (t : ℝ) (ht : t ∈ Icc a b) : predicted t ∈ D := by
    have h := K.kernel.solution_room p hp (q t) (hroom t ht)
    rw [K.stateDomain] at h
    change connectorDenominator d
      (Fin.init p, q t, fun _ => K.kernel.solution p (q t)) ≠ 0 at h
    simp only [p, Fin.init_snoc] at h
    rw [normalizedConnector_denominator] at h
    have hnonzero := (div_ne_zero_iff.mp h).1
    have hrecover : x₀ + sign * radius ^ 2 * q t = x t := by
      dsimp [q, Δ]
      field_simp
      <;> ring
    change C (x t) (y₀ + radius * z t) ≠ 0
    simpa only [hrecover] using hnonzero
  have hactual (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt actual (c t • F (actual t)) t := by
    convert (hx t ht).prodMk (hy t ht) using 1
    dsimp [actual, c, F]
    ext <;> simp [smul_eq_mul, C, S]
    field_simp [hclock t ht]
  have hpred (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt predicted (c t • F (predicted t)) t := by
    have hz := (K.kernel.solution_derivative p hp (q t) (hroom t ht)).scomp t (hq t ht)
    have hz' : HasDerivAt (fun t => y₀ + radius * z t)
        (radius * (K.kernel.field (p, q t, z t) * (c t / Δ))) t := by
      simpa [z, smul_eq_mul, mul_comm] using (hz.const_mul radius).const_add y₀
    convert (hx t ht).prodMk hz' using 1
    dsimp only [predicted, F, Prod.smul_mk, smul_eq_mul]
    apply Prod.ext
    · simp [c, C]
    · rw [hfield]
      have heq := normalizedConnector_physical_field d clock state x₀ y₀ sign radius
        (q t) (z t) hv hsign hradius
      have hrecover : x₀ + sign * radius ^ 2 * q t = x t := by
        dsimp [q, Δ]
        field_simp
        <;> ring
      rw [hrecover] at heq
      symm
      change radius * (_ * (c t / Δ)) = c t * (S _ _ / C _ _)
      rw [← heq]
      dsimp only [Δ]
      ring
  have hstart : actual a = predicted a := by
    have hq₀ : q a = 0 := by simp [q, hxa]
    have hz₀ : z a = 0 := by
      dsimp [z]
      rw [hq₀, K.kernel.solution_initial p hp, K.input]
      simp [p]
    simp [actual, predicted, hya, hz₀]
  have heq := eqOn_compact_scaled_solutions hF hc hactual hpred
    (fun t ht => hclock t ht) hpredD hstart ⟨hab, le_rfl⟩
  have hq₁ : q b = 1 := by simp [q, hxb, Δ, hsign, hradius]
  have hend := congrArg Prod.snd heq
  change y b = y₀ + radius * K.kernel.solution p (q b) at hend
  rwa [hq₁, ← K.kernel.transfer_identity p hp] at hend

#print axioms normalizedConnector_physical_field
#print axioms connector_transfer_eq_physical

end Hilbert16.TerminalModels
