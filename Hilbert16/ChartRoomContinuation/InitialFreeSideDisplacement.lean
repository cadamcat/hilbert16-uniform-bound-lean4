import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialCommonSideDisplacement
import Hilbert16.ChartRoomContinuation.InitialExceptionalRoomTransfer
import Hilbert16.ChartRoomContinuation.InitialFreeOldSideResidual
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Distance from the original side to the corrected side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- A small original-side residual bounds the angular displacement of
the corrected side. The two sides lie past the first phase level, where
the secant bound holds. Source: `02-flags.tex:602–630,659–697`. -/
theorem initialSetup_shifted_side_displacement_le
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (sign : Bool) (j : Fin m) {u old side shift e : ℝ} (late : S.S0 < u)
    (oldNonnegative : 0 ≤ old) (oldHeight : |old| ≤ 2 / P.rate j u)
    (oldPhase : th (D sign j) sign j u old ≤ Real.pi / 2)
    (residual : |((D sign j).barrier j S.w S.K (atHeight sign u old)).re| ≤ e)
    (budget : e < Real.exp (P.referenceLog j u) * (S.ε j / (2 * P.rate j u)) / 2)
    (bracket : side ∈ Icc (S.lroot sign j 1 u) (S.lroot sign j 2 u))
    (equation : ((D sign j).barrier j S.w S.K (atHeight sign u side)).re + shift = 0) :
    |old - side| ≤ (e + |shift|) / ((9 / 10) * (Real.exp (P.referenceLog j u) * P.rate j u)) := by
  let f := fun t => ((D sign j).barrier j S.w S.K (atHeight sign u t)).re
  let v := max old side
  let slope := (9 / 10 : ℝ) * (Real.exp (P.referenceLog j u) * P.rate j u)
  have oldLower := initialSetup_level_one_le_of_small_barrier S sign j late oldHeight oldNonnegative
    ((le_abs_self _).trans residual) budget
  have sideProperties := S.window_props sign j late bracket
  have height : |v| ≤ 2 / P.rate j u := by
    rcases le_total old side with h | h
    · simpa only [v, max_eq_right h] using sideProperties.1
    · simpa only [v, max_eq_left h] using oldHeight
  have phase : th (D sign j) sign j u v ≤ Real.pi / 2 := by
    rcases le_total old side with h | h
    · simpa only [v, max_eq_right h] using sideProperties.2.2.1
    · simpa only [v, max_eq_left h] using oldPhase
  have slopePositive : 0 < slope := by
    have := (S.reg late).rate_pos' j
    dsimp only [slope]
    positivity
  have secant (a : ℝ) (ha : a ∈ Icc (S.lroot sign j 1 u) v)
      (b : ℝ) (hb : b ∈ Icc (S.lroot sign j 1 u) v) (order : a ≤ b) :
      slope * (b - a) ≤ (f a + shift) - (f b + shift) := by
    have bound := initialSetup_barrier_secant_above_level_one S sign j late height phase ha hb order
    change slope * (b - a) ≤ f a - f b at bound
    linarith only [bound]
  exact initialSide_height_error_le (B := fun t => f t + shift)
    ⟨oldLower, le_max_left _ _⟩ ⟨bracket.1, le_max_right _ _⟩ slopePositive secant
    ((abs_add_le _ _).trans (add_le_add residual le_rfl)) equation

#print axioms initialSetup_shifted_side_displacement_le

end Hilbert16.FramePolynomial.ChartRoomAssembly
