import Hilbert16.Separation.AdmissibleRectangles
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
/-! # Stopped and admissible rectangle suppression with the rate displayed

The bounded-slope payment of the rectangle weight with the contraction displayed (`rectangleFactor`), from a
bounded-slope suppression with displayed rates (`ExplicitBoundedSuppression`), and the stopped and admissible
rectangle suppression of the raw preceding-fringe targets at the displayed rate `stoppedRate` past the displayed slope
cutoff `stoppedSlope`: they read the source precision, a common lower bound of the angles, the central precision and
slope threshold, and the central bounded-slope rate at the cutoff. Source: `03-separation.tex:959–1058`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The contraction of the rectangle amplitude `a` for the central rate `r`. -/
noncomputable def rectangleFactor (r a : ℝ) : ℝ := min 1 (2 * r / (a * Real.exp ((17 : ℝ) / 8)))

/-- The width of the stopped rectangle for the central precision `ν`. -/
noncomputable def stoppedWidth (ν : ℝ) : ℝ := Real.pi / (2 * rectangleKappa Real.pi ν)

/-- The slope cutoff of the stopped rectangle for the central precision `ν` and slope threshold `s`. -/
noncomputable def stoppedSlope (m : ℕ) (ν s : ℝ) : ℝ :=
  max (columnTransferSlope m (stoppedWidth ν) s)
    (max (admissibleTubeSlope m (stoppedWidth ν) (1 / 2)) (admissibleTubeSlope m (stoppedWidth ν) (1 / 2)))

/-- The rate of the stopped rectangle suppression. -/
noncomputable def stoppedRate (σ elow ν r : ℝ) : ℝ :=
  rectangleFactor r (rectangleAmplitude σ elow (1 / 2)) *
    (rectangleAmplitude σ elow (1 / 2) * Real.sinh (rectangleKappa Real.pi ν / 2) *
      Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A positive contraction makes the common envelope coefficient no
larger than any prescribed positive suppression precision. -/
theorem exists_positive_rectangle_weight_contraction_displayed {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ factor : ℝ, factor = rectangleFactor c a ∧ 0 < factor ∧ factor ≤ 1 ∧
      (factor * a / 2 * Real.exp ((17 : ℝ) / 8)) ≤ c := by
  let factor := min 1 (2 * c / (a * Real.exp ((17 : ℝ) / 8)))
  have hden : 0 < a * Real.exp ((17 : ℝ) / 8) := mul_pos ha (Real.exp_pos _)
  have hfactor : 0 < factor := lt_min zero_lt_one (div_pos (by linarith only [hc]) hden)
  have hbudget := (le_div_iff₀ hden).mp
    (min_le_right 1 (2 * c / (a * Real.exp ((17 : ℝ) / 8))))
  refine ⟨factor, rfl, hfactor, min_le_left _ _, ?_⟩
  change factor * (a * Real.exp ((17 : ℝ) / 8)) ≤ 2 * c at hbudget
  nlinarith only [hbudget]

end Hilbert16.CleanRoom
