import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChartRoomContinuation.InitialShiftedSideMargin
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The buffer paid by a corrected fourth-power side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Where a small correction makes the fourth-power barrier nonnegative,
the original margin still pays the inward buffer with any constant at
least four.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_shifted_inward_buffer
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u t shift c : ℝ} (late : T.S0 < u)
    (height : |t| ≤ 2 / P.rate j u) (phase : |th (D sign j) sign j u t| ≤ Real.pi / 2)
    (power : T.K = 4) (constant : 4 ≤ c) (shiftSmall : shift ≤ 1 / 100)
    (corrected : 0 ≤ ((D sign j).barrier j T.w T.K (atHeight sign u t)).re + shift) :
    T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i (atHeight sign u t)).re) +
      P.scale j u / (c * Real.rpow (P.referenceLog j u) (T.K + 1)) ≤
        ((D sign j).scale j (atHeight sign u t)).re := by
  let f := P.referenceLog j u
  let z := atHeight sign u t
  let Q := Real.exp f / f ^ 5
  have large : 100 ≤ f := (T.reg late).f_ge j
  have positive : 0 < f := by linarith only [large]
  have cPositive := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) constant
  have expBudget : f ^ 5 ≤ Real.exp f := by
    have h := Real.pow_div_factorial_le_exp f positive.le 7
    norm_num [Nat.factorial] at h
    refine le_trans ?_ h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5040)]
    have square : (5040 : ℝ) ≤ f ^ 2 := by nlinarith only [large, sq_nonneg (f - 100)]
    have product := mul_le_mul_of_nonneg_left square (pow_nonneg positive.le 5)
    simpa only [← pow_add] using product
  have Qone : 1 ≤ Q := by
    change 1 ≤ Real.exp f / f ^ 5
    rwa [le_div_iff₀ (pow_pos positive _), one_mul]
  have buffer : P.scale j u / (c * Real.rpow (P.referenceLog j u) (T.K + 1)) ≤ Q / 4 := by
    rw [FreePath.scale, power, show (4 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
    change Real.exp f / (c * f ^ ((5 : ℕ) : ℝ)) ≤ Q / 4
    rw [Real.rpow_natCast]
    dsimp only [Q]
    rw [div_div, mul_comm (f ^ 5) 4]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_right constant (pow_nonneg positive.le _))
  have marginLower : Q / 3 ≤ (margin (D sign j) j T.K z).re := by
    rw [power]
    have h := initialSetup_margin_four_ge T sign j late height phase
    change Real.exp f / (3 * f ^ 5) ≤ (margin (D sign j) j 4 z).re at h
    dsimp only [Q]
    simpa only [div_div, mul_comm (f ^ 5) 3] using h
  change 0 ≤ ((D sign j).barrier j T.w T.K z).re + shift at corrected
  rw [margin] at marginLower
  rw [barrier_re] at corrected
  linarith only [buffer, marginLower, corrected, shiftSmall, Qone]

#print axioms initialSetup_shifted_inward_buffer

end Hilbert16.FramePolynomial.ChartRoomAssembly
