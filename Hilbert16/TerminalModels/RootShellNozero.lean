import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.RootShellSlabs
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootShellLower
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

end Hilbert16.TerminalModels
