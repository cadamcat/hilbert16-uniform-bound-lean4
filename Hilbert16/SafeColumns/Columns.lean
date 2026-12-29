import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
import Hilbert16.SafeColumns.Lattice
/-!
# Common safe columns

A single column avoids all finitely many real lattices with a fixed detuning.
The assumed real shift of the complex continuation keeps it separated on
the whole applicable angular range. Source: 02-flags.tex:842–899.
-/

noncomputable section

namespace Hilbert16.SafeColumns

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Twice differentiable real functions, in the form used for sweeps. -/
theorem differentiable_and_deriv {x : ℝ → ℝ} (hx : ContDiff ℝ (⊤ : ℕ∞) x) :
    Differentiable ℝ x ∧ Differentiable ℝ (deriv x) := by
  have h2 : ContDiff ℝ (1 + 1) x := hx.of_le (by simp)
  obtain ⟨hd, -, hd'⟩ := contDiff_succ_iff_deriv.mp h2
  exact ⟨hd, hd'.differentiable (by norm_num)⟩

/-- The fixed detuning used for a finite list of lattices. -/
def detuning {r : ℕ} (period : Fin r → ℝ) : ℝ :=
  1 / (2 + ∑ b, 32 * ((r : ℝ) + 1) / period b)

theorem detuning_spec {r : ℕ} (period : Fin r → ℝ) (hp : ∀ b, 0 < period b) :
    0 < detuning period ∧ detuning period ≤ 1 / 2 ∧
      ∀ b, 32 * ((r : ℝ) + 1) * detuning period ≤ period b := by
  have hsum : 0 ≤ ∑ b, 32 * ((r : ℝ) + 1) / period b :=
    Finset.sum_nonneg fun b _ => div_nonneg (by positivity) (hp b).le
  have hden : 0 < 2 + ∑ b, 32 * ((r : ℝ) + 1) / period b := by linarith
  refine ⟨by unfold detuning; positivity, ?_, ?_⟩
  · unfold detuning
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  · intro b
    unfold detuning
    have hb : 32 * ((r : ℝ) + 1) / period b ≤ ∑ b, 32 * ((r : ℝ) + 1) / period b :=
      Finset.single_le_sum (f := fun b => 32 * ((r : ℝ) + 1) / period b)
        (fun b _ => div_nonneg (by positivity) (hp b).le) (Finset.mem_univ b)
    rw [mul_one_div, div_le_iff₀ hden]
    have : 32 * ((r : ℝ) + 1) = 32 * ((r : ℝ) + 1) / period b * period b := by
      field_simp [(hp b).ne']
    nlinarith [hp b]

end Hilbert16.SafeColumns

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.SafeColumns

end Hilbert16.Blueprint.Packages
