import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedDependentDisk
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskVariation
/-! # The prepared disk of a dependent affine logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual dependent affine logarithm, or its signed difference,
inherits a prepared disk from the later logarithms and the first
positive real leading scale. Source: `02-flags.tex:409–424,508–518`. -/
theorem BandDetermination.affineLog_bound_on_preparedDisk (D : BandDetermination P)
    (coefficient : Fin m → ℝ) (background : ℂ → ℂ) (leading : Fin m)
    {u a C value : ℝ} (aPositive : 0 < a) (Cnonnegative : 0 ≤ C)
    (valueLarge : 1 ≤ value) (past : P.start < u) (realHit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ l, D.background u l = (P.referenceBackground u l : ℂ))
    (removed : ∀ l, l < leading → coefficient l = 0)
    (ordering : ∀ l, leading ≤ l → 1 ≤ P.referenceLog l u ∧ P.referenceLog l u ≤ P.referenceLog leading u)
    (leadingValue : a * P.scale leading u / 4 ≤ value) (power : ℕ)
    (cutoff : 2 * (1 + C) * (1 + |Real.log (a / 4)|) ^ (power + 1) ≤ 1 + Real.log value)
    (analytic : ∀ l, leading ≤ l → AnalyticOnNhd ℂ (D.logarithm l)
      (closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power)))
    (laterBounds : ∀ l, leading ≤ l →
      ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power),
        ‖D.logarithm l w‖ ≤ C * P.referenceLog l u)
    (boundedBackground : ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log value) ^ (power + 2)),
      ‖background z‖ ≤ value) :
    ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log value) ^ (power + 2)),
      ‖∑ l, (coefficient l : ℂ) * Complex.exp (D.logarithm l z) + background z‖ ≤
        (1 + 4 * Real.exp 1 * (∑ l, |coefficient l|) / a) * value := by
  intro z hz
  refine norm_affineLog_on_preparedDisk coefficient (fun l => D.logarithm l z) (background z) aPositive
    leadingValue (boundedBackground z hz) ?_
  intro l active
  have kept : leading ≤ l := le_of_not_gt fun early => active (removed l early)
  obtain ⟨floor, below⟩ := ordering l kept
  have normalized : a * Real.exp (P.referenceLog l u) / 4 ≤ value := calc
    _ ≤ a * Real.exp (P.referenceLog leading u) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr below) aPositive.le) (by norm_num)
    _ ≤ _ := leadingValue
  have close := norm_laterLog_displacement_of_leadingValue aPositive Cnonnegative floor valueLarge
    power normalized cutoff (analytic l kept) (laterBounds l kept) hz
  have reClose := (Complex.abs_re_le_norm (D.logarithm l z - D.logarithm l (u : ℂ))).trans close
  rw [Complex.sub_re, BandDetermination.logarithm_ofReal D past realHit realBackground l, Complex.ofReal_re] at reClose
  linarith only [(abs_le.mp reClose).2, below]

#print axioms BandDetermination.affineLog_bound_on_preparedDisk

end Hilbert16.CleanRoom
