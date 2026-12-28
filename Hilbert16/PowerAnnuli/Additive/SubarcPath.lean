import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.Pending.WeightBetween
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Residual paths of subarcs

A subarc whose ordinary block lies near the center of residual data, for a
small tolerance, is a residual path.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}

theorem argOrd_argAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) :
    argOrdC (argAt N V curve s) = complexify (N.factor.ordinary (A.parameter V)) := by
  funext l; simp [argAt, annArgC, argOrdC, mkArg, complexify]

theorem argProf_argAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) :
    argProfC (argAt N V curve s) = complexify (N.profiles.value (A.parameter V)
      (chartAlong P V curve s).1 (chartAlong P V curve s).2) := by
  funext l; simp [argAt, annArgC, argProfC, mkArg, complexify]

/-- At a point of the piece the realized profiles are below the tolerance. -/
theorem norm_argProf_argAt_lt (hε : 0 < ε) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    ‖argProfC (argAt N V curve s)‖ < ε := by
  rw [argProf_argAt, norm_complexify]
  obtain ⟨hX, -, -⟩ := N.bounds _ hs
  rw [append_castAdd_param] at hX
  exact (pi_norm_lt_iff hε).mpr fun j => by
    rw [Real.norm_eq_abs]; exact hX j

/-- A subarc near the center of residual data is a residual path. -/
theorem residualPath_of_subarc (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) {V : PolynomialVectorField}
    {curve : ℝ → Plane} {start finish : ℝ} (h : ScalarSubarc P V curve start finish)
    (hω : ‖N.factor.ordinary (A.parameter V) - ω₀‖ < ρ₁) (hε : 0 < ε)
    (hεs : ε ≤ min ρ₁ (min ρ₃ (1 / 2) / C) / 2) :
    ResidualPath Rd V curve start finish := by
  have hb : min ρ₁ (min ρ₃ (1 / 2) / C) / 2 < min ρ₁ (min ρ₃ (1 / 2) / C) := by
    have : 0 < min ρ₁ (min ρ₃ (1 / 2) / C) := lt_of_lt_of_le (by linarith) (by linarith : 2 * ε ≤ _)
    linarith
  have hlt : ∀ s ∈ Icc start finish, ‖argProfC (argAt N V curve s)‖ < min ρ₁ (min ρ₃ (1 / 2) / C) :=
    fun s hs => (norm_argProf_argAt_lt hε V curve s (h.admissible s hs)).trans_le (hεs.trans hb.le)
  refine ⟨h.degree, fun s _ => h.solution s, h.admissible, fun s hs => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · rw [argOrd_argAt]
    have : complexify (N.factor.ordinary (A.parameter V)) - complexify ω₀ =
        complexify (N.factor.ordinary (A.parameter V) - ω₀) := by
      funext l; simp [complexify]
    rw [this, norm_complexify]; exact hω
  · exact (hlt s hs).trans_le (min_le_left _ _)
  · exact (hlt s hs).trans_le (min_le_right _ _)

end Hilbert16.PowerAnnuli
