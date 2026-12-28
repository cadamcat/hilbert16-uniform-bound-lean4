import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AffineStatePieces
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootShellBoxes
import Hilbert16.TerminalModels.RootShellLower
import Hilbert16.TerminalModels.RootShellSlabs
/-! # Nozero boxes on state slabs from root proximity

A state slab about `σ * w0` with `|w0| = 3/2` and `η ≤ 1/2` sits on the
shell `σ ≤ |z - ρc| ≤ 2σ`. There the mean value lower bound gives the shell
box its uniform nozero margin `cσ/4`, once the genuine root is within `σ/4`
of the chart center and the derivative margin holds on the `3σ` ball.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- On a state slab of the shell, the old factor is at least `c σ / 4`, from
root proximity and the derivative margin on the `3σ` ball. -/
theorem shell_slab_lower {Q : ScalarIdentityPiece A} {θ : ℝ}
    (M : TerminalBoxForm Q θ)
    (R0 : ComplexSpace M.factor.ordinaryCount → ℂ)
    {σ : ℝ} (hσ : 0 < σ) (w0 : ℝ)
    (D : AffineStateDomain Q (shellCenter M.factor.ordinary R0))
    {η : ℝ}
    {c : ℝ} (hc : 0 < c)
    (root : Space a → Space M.profiles.count → ℝ)
    (hzero : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      M.factor.value (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
        (root (fun i => x (Fin.castAdd 2 i))
          (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)) = 0)
    (hmem : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      ∀ w ∈ ball (shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
        (3 * σ),
      complexify (M.factor.arguments (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1) w) ∈
        M.factor.field.domain)
    (hderiv : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      ∀ w ∈ ball (shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
        (3 * σ),
      c / 2 ≤ |deriv (M.factor.value (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)) w|)
    (hprox : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      |root (fun i => x (Fin.castAdd 2 i))
          (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1) -
        shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))| ≤ σ / 4)
    (hring_lo : 1 ≤ |w0| - η) (hring_hi : |w0| + η ≤ 2) :
    ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      c / 4 * σ ≤ |M.factor.value (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
        (Q.coordinate x).2| :=
  fun x hx => by
      have hmem' : ∀ w ∈ ball (shellCenter M.factor.ordinary R0
          (fun i => x (Fin.castAdd 2 i))) (3 * σ),
          complexify (Fin.append (Fin.append
            (M.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
            (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1))
            (fun _ : Fin 1 => w)) ∈ M.factor.field.domain := by
        simpa only [ScalarFactor.arguments] using hmem x hx
      have hderiv' : ∀ w ∈ ball (shellCenter M.factor.ordinary R0
          (fun i => x (Fin.castAdd 2 i))) (3 * σ),
          c / 2 ≤ |deriv (fun w => M.factor.field.realValue
            (Fin.append (Fin.append
              (M.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
              (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1))
              (fun _ : Fin 1 => w))) w| := by
        intro w hw
        exact hderiv x hx w hw
      have hbound := shell_factor_lower_bound M.factor.field
        (M.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
        (root (fun i => x (Fin.castAdd 2 i))
          (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1))
        (shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
        (Q.coordinate x).2 σ hσ hc (hzero x hx) hmem' hderiv' (hprox x hx)
        ?_ ?_
      · calc c / 4 * σ = c * σ / 4 := by ring
          _ ≤ |M.factor.field.realValue (Fin.append (Fin.append
            (M.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
            (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1))
            (fun _ : Fin 1 => (Q.coordinate x).2))| := hbound
          _ = |M.factor.value (fun i => x (Fin.castAdd 2 i))
            (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
            (Q.coordinate x).2| := rfl
      · have hdist := slabDomain_dist_bounds D hσ w0 x hx
        have hlo : σ * (|w0| - η) ≤
            |(Q.coordinate x).2 -
              shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))| :=
          hdist.1
        have hle : σ * 1 ≤ σ * (|w0| - η) :=
          mul_le_mul_of_nonneg_left hring_lo hσ.le
        rw [mul_one] at hle
        exact hle.trans hlo
      · have hdist := slabDomain_dist_bounds D hσ w0 x hx
        have hle : σ * (|w0| + η) ≤ 2 * σ := by
          have h2 := mul_le_mul_of_nonneg_left hring_hi hσ.le
          linarith
        exact hdist.2.trans hle

/-- A state slab on the shell carries a nozero terminal box in the affine
chart, given root proximity and the derivative margin on the `3σ` ball. -/
theorem shell_slab_nozero_box {Q : ScalarIdentityPiece A} {θ : ℝ}
    (M : TerminalBoxForm Q θ)
    (R0 : ComplexSpace M.factor.ordinaryCount → ℂ)
    (c₀ : ComplexSpace M.factor.ordinaryCount)
    {r : ℝ} (hr : 0 < r)
    (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace M.profiles.count)
      (R0 β) ∈ ball M.factor.center (3 / 2 * M.factor.radius))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r),
      M.factor.field.value (factorArgs β (0 : ComplexSpace M.profiles.count) (R0 β)) = 0)
    (hR0real : ∀ β : Space M.factor.ordinaryCount, complexify β ∈ ball c₀ (2 * r) →
      (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W)
    (hsmall : σ * (W + 2 * r) ≤ M.factor.radius / 8)
    (D : AffineStateDomain Q (shellCenter M.factor.ordinary R0))
    {η : ℝ} (hηr : η ≤ r) (hθ : θ ≤ σ * η)
    (hbase : ∀ x ∈ D.region,
      complexify (M.factor.ordinary (fun i => x (Fin.castAdd 2 i))) ∈ ball c₀ r)
    {c : ℝ} (hc : 0 < c)
    (root : Space a → Space M.profiles.count → ℝ)
    (hzero : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      M.factor.value (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
        (root (fun i => x (Fin.castAdd 2 i))
          (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)) = 0)
    (hmem : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      ∀ w ∈ ball (shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
        (3 * σ),
      complexify (M.factor.arguments (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1) w) ∈
        M.factor.field.domain)
    (hderiv : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      ∀ w ∈ ball (shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i)))
        (3 * σ),
      c / 2 ≤ |deriv (M.factor.value (fun i => x (Fin.castAdd 2 i))
        (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)) w|)
    (hprox : ∀ x ∈ (slabDomain D (σ * w0) (σ * η)).region,
      |root (fun i => x (Fin.castAdd 2 i))
          (M.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1) -
        shellCenter M.factor.ordinary R0 (fun i => x (Fin.castAdd 2 i))| ≤ σ / 4)
    (hring_lo : 1 ≤ |w0| - η) (hring_hi : |w0| + η ≤ 2) :
    Nonempty (TerminalBoxForm
      (affineStatePiece Q (shellCenter M.factor.ordinary R0) hσ
        (slabDomain D (σ * w0) (σ * η))) η) :=
  ⟨shellBox M R0 c₀ hr hR0an hR0room hR0zero hR0real hσ w0 hw0 hsmall
    (slabDomain D (σ * w0) (σ * η)) hηr
    (fun x hx j => (M.profile_small x (D.subset hx.1) j).trans_le hθ)
    (fun x hx => hbase x hx.1)
    (fun x hx => slabDomain_chart_mem D hσ w0 x hx)
    (c' := c / 4) (by positivity) (shell_slab_lower M R0 hσ w0 D hc root hzero hmem hderiv hprox hring_lo hring_hi)⟩

end Hilbert16.TerminalModels
