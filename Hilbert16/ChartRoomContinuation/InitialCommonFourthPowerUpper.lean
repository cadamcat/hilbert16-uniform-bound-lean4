import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMatchedFourthPowerBarrier
import Hilbert16.ChartRoomContinuation.InitialMatchedSideRadius
import Hilbert16.ChartRoomContinuation.InitialMatchedSmallSidePower
import Hilbert16.ChartRoomContinuation.InitialOldNormalizedDeficit
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The common fourth-power upper edge at a matched chart sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours

/-- The fourth-power barrier pays a sixth-power upper width in the
below-side, small side-power, and higher buffer-power cases for any
positive width constant within the common cap.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_below_common_fourth_power_upper_with_width_constant
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 11 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re)
    (covered : signedHeight sign z ≤ (T.geometry.room sign j).side z.re ∨
      T.geometry.sidePower ≤ 3 ∨ 7 ≤ T.geometry.bufferPower)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (rate : P.rate j z.re = T.path.rate j z.re)
    (reference : P.referenceLog j z.re = T.path.referenceLog j z.re)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4) (late : S.S0 < z.re)
    {c cap : ℝ} (cPositive : 0 < c) (largeCap : 32 ≤ cap) (capBound : c ≤ cap)
    (separation : cap * (4 * (3 + T.geometry.sideWeight * (m : ℝ))) ≤ 1 + P.referenceLog j z.re)
    (expBound : cap * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re)) :
    signedHeight sign z < S.side sign j z.re +
      2 * (2 / (c * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6)) := by
  let G := T.geometry
  let f := P.referenceLog j z.re
  let F₀ := 1 + f
  let Λ := P.rate j z.re
  let M₀ := 4 * (3 + G.sideWeight * (m : ℝ))
  let e := G.error.value z.re
  let deficit := e + M₀ * Real.exp f / F₀ ^ 7
  let radius := 2 * (2 / (c * Λ * F₀ ^ 6))
  have fLarge : 11 ≤ f := by simpa only [f, reference] using refLarge
  have base : 1 ≤ F₀ := by dsimp only [F₀]; linarith only [fLarge]
  have basePos := zero_lt_one.trans_le base
  have ratePos : 0 < Λ := (S.reg late).rate_pos' j
  have radiusPos : 0 < radius := by dsimp only [radius]; positivity
  have sidePos : 0 < S.side sign j z.re :=
    (S.lroot_spec sign j 1 late).1.trans (S.side_spec sign j late).1
  by_cases height : 0 ≤ signedHeight sign z
  swap
  · change signedHeight sign z < S.side sign j z.re + radius
    linarith only [lt_of_not_ge height, sidePos, radiusPos]
  have wPos := G.sideWeight_positive
  have Mnonnegative : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have eNonnegative : 0 ≤ e := G.error.nonnegative _
  have extraNonnegative : 0 ≤ M₀ * Real.exp f / F₀ ^ 7 := by positivity
  have gain := (initialMatchedChart_barrier_re_four_gain E T rooms inside height error refLarge
    ordinary value freeLog).1
  have lowerBound : -deficit ≤ ((D sign j).barrier j S.w S.K z).re := by
    rw [det, weight, power]
    by_cases below : signedHeight sign z ≤ (G.room sign j).side z.re
    · have defining : 0 ≤ (G.sideDefining sign j z).re := by
        rcases below.lt_or_eq with strict | eq
        · exact (G.inward_positive sign j z inside strict).le
        · have h := G.side_equation sign j z.re inside.1
          rw [← eq, atHeight_signedHeight] at h
          exact h.ge
      have approximation := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j z inside)
      rw [Complex.sub_re] at approximation
      dsimp only [deficit]
      linarith only [gain, defining, (abs_le.mp approximation).2, extraNonnegative]
    have above := (lt_of_not_ge below).le
    rcases covered.resolve_left below with small | thin
    · have sep : 32 * M₀ ≤ 1 + T.path.referenceLog j z.re := by
        rw [← reference]
        exact (mul_le_mul_of_nonneg_right largeCap Mnonnegative).trans separation
      have exponential : 32 * (1 + T.path.referenceLog j z.re) ^ 4 ≤ Real.exp (T.path.referenceLog j z.re) := by
        rw [← reference]
        change 32 * F₀ ^ 4 ≤ Real.exp f
        calc
          _ ≤ 32 * F₀ ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base (by norm_num)) (by norm_num)
          _ ≤ cap * F₀ ^ 6 := mul_le_mul_of_nonneg_right largeCap (by positivity)
          _ ≤ _ := expBound
      have nonnegative := initialMatchedChart_aboveSide_four_barrier_nonnegative E T rooms inside above
        error refLarge referenceOrder small sep exponential ordinary value freeLog
      dsimp only [deficit]
      linarith only [nonnegative, eNonnegative, extraNonnegative]
    · have raw := initialOldRoom_barrier_re_ge_normalized_deficit E T rooms inside above error
        (by linarith only [refLarge]) referenceOrder
      dsimp only at raw
      rw [← reference] at raw
      have widthBound : M₀ * Real.exp f / F₀ ^ G.bufferPower ≤ M₀ * Real.exp f / F₀ ^ 7 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ base thin)
      dsimp only [deficit]
      linarith only [raw, widthBound, gain]
  let Q := Real.exp f / (c * F₀ ^ 6)
  have Qpositive : 0 < Q := by dsimp only [Q]; positivity
  have pay : 1 ≤ Q := by
    change 1 ≤ Real.exp f / (c * F₀ ^ 6)
    exact (le_div_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right capBound (by positivity)).trans expBound)
  have widthPay : M₀ * Real.exp f / F₀ ^ 7 ≤ Q := by
    have sep : c * M₀ ≤ F₀ := (mul_le_mul_of_nonneg_right capBound Mnonnegative).trans separation
    have poly : M₀ * (c * F₀ ^ 6) ≤ F₀ ^ 7 := by
      have h := mul_le_mul_of_nonneg_right sep (pow_nonneg basePos.le 6)
      nlinarith only [h]
    change M₀ * Real.exp f / F₀ ^ 7 ≤ Real.exp f / (c * F₀ ^ 6)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right poly (Real.exp_pos f).le
    nlinarith only [h]
  have speedWidth : (9 / 10) * (Real.exp f * Λ) * radius = (18 / 5) * Q := by
    dsimp only [radius, Q]
    field_simp [cPositive.ne', ratePos.ne', basePos.ne']
    <;> ring
  have budget : deficit < (9 / 10) * (Real.exp f * Λ) * radius := by
    rw [speedWidth]
    dsimp only [deficit]
    change e ≤ 1 / 100 at error
    linarith only [error, pay, widthPay, Qpositive]
  exact initialMatchedChart_height_lt_side_add_of_barrier E T rooms inside error ordinary value
    freeLog rate S det late lowerBound radiusPos budget

/-- The sixth-power upper edge with common side power four retains a matched
sample below the old side, in an old buffer of exponent at least seven, or
when the old side power is at most three.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_below_common_fourth_power_upper
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 11 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re)
    (covered : signedHeight sign z ≤ (T.geometry.room sign j).side z.re ∨
      T.geometry.sidePower ≤ 3 ∨ 7 ≤ T.geometry.bufferPower)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (rate : P.rate j z.re = T.path.rate j z.re)
    (reference : P.referenceLog j z.re = T.path.referenceLog j z.re)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4) (late : S.S0 < z.re)
    {cap : ℝ} (largeCap : 32 ≤ cap) (capBound : S.Cg ≤ cap)
    (separation : cap * (4 * (3 + T.geometry.sideWeight * (m : ℝ))) ≤ 1 + P.referenceLog j z.re)
    (expBound : cap * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re)) :
    signedHeight sign z < S.side sign j z.re +
      2 * (2 / (S.Cg * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6)) := by
  have positive : 0 < S.Cg := by linarith [S.Cg_ge.1]
  exact initialMatchedChart_below_common_fourth_power_upper_with_width_constant E T rooms inside error refLarge
    referenceOrder covered ordinary value freeLog rate reference S det weight power late positive largeCap
    capBound separation expBound

#print axioms initialMatchedChart_below_common_fourth_power_upper_with_width_constant
#print axioms initialMatchedChart_below_common_fourth_power_upper

end Hilbert16.FramePolynomial.ChartRoomAssembly
