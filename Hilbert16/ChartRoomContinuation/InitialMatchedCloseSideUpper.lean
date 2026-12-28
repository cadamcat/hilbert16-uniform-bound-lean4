import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMatchedFourthPowerBarrier
import Hilbert16.ChartRoomContinuation.InitialMatchedSideRadius
import Hilbert16.ChartRoomContinuation.InitialOldAboveSideDeficit
import Hilbert16.ChartRoomContinuation.InitialOldBarrierSlope
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # The sixth-power upper edge near the original side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours

/-- The upper-edge comparison within half the original side width holds
with any positive width constant at most the original one.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_below_sixth_power_upper_close_side_with_width_constant
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (above : (T.geometry.room sign j).side z.re ≤ signedHeight sign z)
    (close : signedHeight sign z - (T.geometry.room sign j).side z.re ≤
      (T.geometry.room sign j).sideWidth z.re / 2)
    (oldPower : T.geometry.bufferPower = 6)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 11 ≤ T.path.referenceLog j z.re)
    (separated : ∀ i, j < i → Real.exp (T.path.referenceLog i z.re) ≤
      (1 / (16 * T.geometry.sideWeight * (m : ℝ))) * Real.exp (T.path.referenceLog j z.re))
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (rate : P.rate j z.re = T.path.rate j z.re)
    (reference : P.referenceLog j z.re = T.path.referenceLog j z.re)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4) (late : S.S0 < z.re)
    {c : ℝ} (cPositive : 0 < c) (compatible : c ≤ T.geometry.constant)
    (expBound : c * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re)) :
    signedHeight sign z < S.side sign j z.re +
      2 * (2 / (c * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6)) := by
  let G := T.geometry
  let B := G.room sign j
  let f := T.path.referenceLog j z.re
  let Λ := T.path.rate j z.re
  let e := G.error.value z.re
  let α : ℝ := 1 / (16 * G.sideWeight * (m : ℝ))
  have ΛPositive : 0 < Λ := G.rates_positive sign j z.re inside.1
  have basePositive : 0 < 1 + f := by dsimp only [f]; linarith only [refLarge]
  have eNonnegative : 0 ≤ e := G.error.nonnegative _
  have eSmall : e ≤ 1 / 100 := error
  have weightPositive := G.sideWeight_positive
  have mPositive : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have ratioNonnegative : 0 ≤ α := by dsimp only [α]; positivity
  have coefficient : (3 + G.sideWeight * ((m : ℝ) * α)) = 49 / 16 := by
    dsimp only [α]
    field_simp [weightPositive.ne', mPositive.ne']
    ring
  have expSmall : Real.exp e ≤ 51 / 50 := by
    refine (Real.exp_le_exp.mpr eSmall).trans ?_
    have h := Real.exp_bound' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 2)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have expFactor : Real.exp (f + e) ≤ Real.exp f * (51 / 50) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left expSmall (Real.exp_pos _).le
  have rateFactor : (1 + 2 * e) * Λ ≤ (51 / 50) * Λ :=
    mul_le_mul_of_nonneg_right (by linarith only [eSmall]) ΛPositive.le
  let speed := (10 / 3 : ℝ) * (Real.exp f * Λ)
  have slope : Real.exp (f + e) * ((1 + 2 * e) * Λ) ≤
      ((51 / 50 : ℝ) ^ 2) * (Real.exp f * Λ) := by
    calc
      _ ≤ (Real.exp f * (51 / 50)) * ((51 / 50) * Λ) :=
        mul_le_mul expFactor rateFactor (by positivity) (by positivity)
      _ = _ := by ring
  have barrierSlope : ∀ t, atHeight sign z.re t ∈ B.domain →
      ∃ d, HasDerivAt
        (fun v => ((G.determination sign j).barrier j G.sideWeight G.sidePower
          (atHeight sign z.re v)).re) d t ∧ |d| ≤ speed := by
    intro t ht
    obtain ⟨d, derivative, bound⟩ := initialOldRoom_barrier_derivative_bound_of_scale_ratio G ht
      error (by linarith only [refLarge]) (α := α) ratioNonnegative separated
    change |d| ≤ (3 + G.sideWeight * ((m : ℝ) * α)) *
      (Real.exp (f + e) * ((1 + 2 * e) * Λ)) at bound
    rw [coefficient] at bound
    refine ⟨d, derivative, bound.trans ((mul_le_mul_of_nonneg_left slope (by norm_num)).trans ?_)⟩
    change (49 / 16 : ℝ) * ((51 / 50 : ℝ) ^ 2 * (Real.exp f * Λ)) ≤ speed
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have raw := initialOldRoom_barrier_re_ge_of_displacement T inside above barrierSlope
  have oldWidth : B.sideWidth z.re ≤ 2 / (G.constant * Λ * (1 + f) ^ 6) := by
    simpa only [oldPower] using (rooms.2.1 sign j z.re inside.1).2
  have widthLe : B.sideWidth z.re / 2 ≤ 1 / (c * Λ * (1 + f) ^ 6) := by
    calc
      _ ≤ (2 / (G.constant * Λ * (1 + f) ^ 6)) / 2 :=
        div_le_div_of_nonneg_right oldWidth (by norm_num)
      _ = 1 / (G.constant * Λ * (1 + f) ^ 6) := by ring
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right compatible ΛPositive.le)
          (pow_nonneg basePositive.le _))
  let Q := Real.exp f / (c * (1 + f) ^ 6)
  have Qone : 1 ≤ Q := by
    change 1 ≤ Real.exp f / (c * (1 + f) ^ 6)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    simpa only [reference] using expBound
  have move : (signedHeight sign z - B.side z.re) * speed ≤ (10 / 3 : ℝ) * Q := by
    calc
      _ ≤ (1 / (c * Λ * (1 + f) ^ 6)) * speed :=
        mul_le_mul_of_nonneg_right (close.trans widthLe) (by dsimp only [speed]; positivity)
      _ = _ := by
        dsimp only [speed, Q]
        field_simp [cPositive.ne', ΛPositive.ne', basePositive.ne']
  have signedNonnegative : 0 ≤ signedHeight sign z := by
    have goodPositive := (B.collar_small z.re inside.1).1
    have side := (B.ordered z.re inside.1).2.1
    have collar := B.collar_positive z.re inside.1
    have hw := B.side_positive z.re inside.1
    have positive : 0 < B.side z.re := by linarith only [goodPositive, side, collar, hw]
    exact positive.le.trans above
  have gain := (initialMatchedChart_barrier_re_four_gain E T rooms inside signedNonnegative
    error refLarge ordinary value freeLog).1
  let deficit := e + (10 / 3 : ℝ) * Q
  have barrier : -deficit ≤ ((D sign j).barrier j S.w S.K z).re := by
    rw [det, weight, power]
    refine le_trans ?_ gain
    change -(e + (10 / 3 : ℝ) * Q) ≤ _
    exact (neg_le_neg (add_le_add (le_refl _) move)).trans raw
  let radius := 2 * (2 / (c * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6))
  have positive : 0 < radius := by dsimp only [radius]; rw [rate, reference]; positivity
  have slopeWidth : (9 / 10) * (Real.exp (P.referenceLog j z.re) * P.rate j z.re) * radius =
      (18 / 5 : ℝ) * Q := by
    dsimp only [radius, Q]
    rw [rate, reference]
    change (9 / 10 : ℝ) * (Real.exp f * Λ) * (2 * (2 / (c * Λ * (1 + f) ^ 6))) =
      (18 / 5 : ℝ) * (Real.exp f / (c * (1 + f) ^ 6))
    field_simp [cPositive.ne', ΛPositive.ne', basePositive.ne']
    ring
  have budget : deficit < (9 / 10) * (Real.exp (P.referenceLog j z.re) * P.rate j z.re) * radius := by
    rw [slopeWidth]
    dsimp only [deficit]
    linarith only [eSmall, Qone]
  exact initialMatchedChart_height_lt_side_add_of_barrier E T rooms inside error ordinary
    value freeLog rate S det late barrier positive budget

/-- Within half the original sixth-power side width, matching at the sample
controls the barrier deficit by the new room's width when its constant is
compatible with the original one.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_below_sixth_power_upper_close_side
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (above : (T.geometry.room sign j).side z.re ≤ signedHeight sign z)
    (close : signedHeight sign z - (T.geometry.room sign j).side z.re ≤
      (T.geometry.room sign j).sideWidth z.re / 2)
    (oldPower : T.geometry.bufferPower = 6)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 11 ≤ T.path.referenceLog j z.re)
    (separated : ∀ i, j < i → Real.exp (T.path.referenceLog i z.re) ≤
      (1 / (16 * T.geometry.sideWeight * (m : ℝ))) * Real.exp (T.path.referenceLog j z.re))
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (rate : P.rate j z.re = T.path.rate j z.re)
    (reference : P.referenceLog j z.re = T.path.referenceLog j z.re)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4) (late : S.S0 < z.re)
    (compatible : S.Cg ≤ T.geometry.constant)
    (expBound : S.Cg * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re)) :
    signedHeight sign z < S.side sign j z.re +
      2 * (2 / (S.Cg * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6)) := by
  have positive : 0 < S.Cg := by linarith [S.Cg_ge.1]
  exact initialMatchedChart_below_sixth_power_upper_close_side_with_width_constant E T rooms inside above
    close oldPower error refLarge separated ordinary value freeLog rate reference S det weight power late
    positive compatible expBound

#print axioms initialMatchedChart_below_sixth_power_upper_close_side_with_width_constant
#print axioms initialMatchedChart_below_sixth_power_upper_close_side

end Hilbert16.FramePolynomial.ChartRoomAssembly
