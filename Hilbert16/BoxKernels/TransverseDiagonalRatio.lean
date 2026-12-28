import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DiagonalCenterRatio
import Hilbert16.BoxKernels.TransverseCompAnalytic
import Hilbert16.BoxKernels.TransverseCompValue
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Diagonal center ratio on the composed transverse function

Composing the joint transverse-derivative map along an analytic profile
root gives an analytic transverse function whose center value is the
nonzero joint derivative at the root point. At a center with vanishing
rate-weighted coordinates the box-rate diagonal package therefore fires,
identifying the diagonal center value with the pinned transverse constant.
Source: 10-terminal.tex:199–218; 10-terminal.tex:266–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The diagonal package on the composed transverse function, with the
nonzero center ratio. -/
theorem transverse_diagonal_center_ratio
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (D : Space (N.profiles.count + 1) → ℝ)
    (w₀ : Space (N.profiles.count + 1))
    (hD : AnalyticAt ℝ D w₀)
    (R : Space N.profiles.count → ℝ)
    (Y₀ : Space N.profiles.count)
    (hR : AnalyticAt ℝ R Y₀)
    (hpt : (Fin.snoc Y₀ (R Y₀) : Space (N.profiles.count + 1)) = w₀)
    (hne : D w₀ ≠ 0)
    (hc : ∀ j, (N.profiles.clockPower j : ℝ) * Y₀ j = 0)
    (hlam : N.clockPower ≠ 0) :
    ∃ H S : Space N.profiles.count → ℝ,
      AnalyticAt ℝ H Y₀ ∧ AnalyticAt ℝ S Y₀ ∧
      (∀ᶠ x in 𝓝 Y₀,
        (fun Y : Space N.profiles.count =>
          D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) x =
            (N.clockPower : ℝ) * H x +
          fderiv ℝ H x
            (eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) x) +
          S x ∧
        fderiv ℝ S x
            (eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) x) =
          -(N.clockPower : ℝ) * S x) ∧
      (N.clockPower = 0 → H Y₀ = 0) ∧
      S Y₀ = 0 ∧
      (fun Y : Space N.profiles.count =>
        D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ =
          (N.clockPower : ℝ) * H Y₀ ∧
      H Y₀ = (fun Y : Space N.profiles.count =>
        D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ /
          (N.clockPower : ℝ) ∧
      (fun Y : Space N.profiles.count =>
        D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ ≠ 0 := by
  have hb : AnalyticAt ℝ (fun Y : Space N.profiles.count =>
      D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ :=
    transverse_comp_analytic N D w₀ hD R Y₀ hR hpt
  have hbval : (fun Y : Space N.profiles.count =>
      D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ = D w₀ :=
    transverse_comp_value N D R Y₀ w₀ hpt
  have hbne : (fun Y : Space N.profiles.count =>
      D ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))) Y₀ ≠ 0 := by
    rw [hbval]
    exact hne
  obtain ⟨H, S, hH, hS, hid, hHz, hSc, hfc, hHc⟩ :=
    framed_diagonal_center_ratio N _ Y₀ hb hc hlam
  exact ⟨H, S, hH, hS, hid, hHz, hSc, hfc, hHc, hbne⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.transverse_diagonal_center_ratio
