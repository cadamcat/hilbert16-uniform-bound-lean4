import Hilbert16.Separation.RealColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleTransfer
/-! # Real column transfer with the rectangle parameters displayed

The rectangle parameters with the frequency displayed (`rectangleKappa`, width `π / (2κ)`), the coordinate edges, the
paid transfer and the real column transfer at preceding-fringe targets, for heights below `π`: the exponent
`c = a sinh(κ/2) cos θ` has `κ = rectangleKappa π ν` (`ν` the central precision), `θ = κ (π + 1/2)` and the displayed
amplitude `a = rectangleAmplitude σ elow (1/2)`; the slope cutoff is `columnTransferSlope`. Source:
`03-separation.tex:959–1058`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The frequency of the rectangle weight for heights below `C` and central precision `ν`. -/
noncomputable def rectangleKappa (C ν : ℝ) : ℝ := min (1 / 2) (min (ν / 2) (Real.pi / (4 * (C + 1))))

/-- The slope cutoff of the paid rectangle transfer. -/
noncomputable def paidTransferSlope (m : ℕ) (W : ℝ) : ℝ :=
  max (admissibleTubeSlope m W (1 / 2)) (max (sourceCostSlope m W (1 / 2)) (admissibleTubeSlope m W (1 / 2)))

/-- The slope cutoff of the real column transfer, with the central slope threshold `s`. -/
noncomputable def columnTransferSlope (m : ℕ) (W s : ℝ) : ℝ :=
  max (paidTransferSlope m W) (max (admissibleTubeSlope m W (1 / 2)) s)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A wide strip has a small positive frequency, a positive target
margin and a right edge where the central decay exponent dominates. -/
theorem exists_rectangle_weight_parameters_displayed {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) :
    ∃ W κ θ B₁ : ℝ, κ = rectangleKappa C ν ∧ W = Real.pi / (2 * κ) ∧ C + 1 < W ∧ 0 < κ ∧ κ ≤ 3 / 4 ∧ κ < ν ∧
      κ * W = Real.pi / 2 ∧ θ = κ * (C + 1 / 2) ∧ 0 ≤ θ ∧ θ < Real.pi / 2 ∧
      2 ≤ B₁ ∧ 1 + κ * (B₁ - 1) < ν * B₁ := by
  let κ := min ((1 : ℝ) / 2) (min (ν / 2) (Real.pi / (4 * (C + 1))))
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (half_pos hν)
    (div_pos Real.pi_pos (by linarith only [hC])))
  have hκhalf : κ ≤ 1 / 2 := min_le_left _ _
  have hκν : κ ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ Real.pi / (4 * (C + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hκν' : κ < ν := by linarith only [hκν, hν]
  let W := Real.pi / (2 * κ)
  have hκW : κ * W = Real.pi / 2 := by dsimp only [W]; field_simp
  have hsmall : κ * (C + 1) ≤ Real.pi / 4 := by
    have h := (le_div_iff₀ (by linarith only [hC] : 0 < 4 * (C + 1))).mp hκC
    nlinarith only [h]
  have hW : C + 1 < W := by
    apply (mul_lt_mul_iff_right₀ hκ).mp
    linarith only [hsmall, hκW, Real.pi_pos]
  let θ := κ * (C + 1 / 2)
  have hθ : θ < Real.pi / 2 := by
    dsimp only [θ]
    nlinarith only [hsmall, hκ, Real.pi_pos]
  let B₁ := max 2 ((2 - κ) / (ν - κ))
  have hright : 1 + κ * (B₁ - 1) < ν * B₁ := by
    have h := (div_le_iff₀ (sub_pos.mpr hκν')).mp
      (le_max_right 2 ((2 - κ) / (ν - κ)))
    change 2 - κ ≤ B₁ * (ν - κ) at h
    nlinarith only [h]
  exact ⟨W, κ, θ, B₁, rfl, rfl, hW, hκ, by linarith only [hκhalf], hκν', hκW, rfl,
    mul_nonneg hκ.le (by linarith only [hC]), hθ, le_max_left _ _, hright⟩

end Hilbert16.CleanRoom
