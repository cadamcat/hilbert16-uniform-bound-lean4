import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOldAboveSideDeficit
/-! # The polynomial deficit above an original chart side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- Above the original side, the additional barrier deficit decays at
the original buffer power relative to the owning exponential scale.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialOldRoom_barrier_re_ge_normalized_deficit
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (above : (T.geometry.room sign j).side z.re ≤ signedHeight sign z)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 5 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re) :
    let G := T.geometry
    let f := T.path.referenceLog j z.re;
    -(G.error.value z.re + (4 * (3 + G.sideWeight * (m : ℝ))) *
      Real.exp f / (1 + f) ^ G.bufferPower) ≤
      ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re := by
  let G := T.geometry
  let f := T.path.referenceLog j z.re
  let L := T.path.rate j z.re
  let e := G.error.value z.re
  let B := G.room sign j
  let P := (1 + f) ^ G.bufferPower
  let M := 4 * (3 + G.sideWeight * (m : ℝ))
  have Lpos : 0 < L := G.rates_positive sign j z.re inside.1
  have Ppos : 0 < P := pow_pos (by change 0 < 1 + f; linarith only [refLarge]) _
  have oldCpos := G.constant_positive
  have const : 4 ≤ G.constant := by
    have room := (G.collar_width_lower sign j z.re inside.1).trans
      (G.collar_width_quarter sign j z.re inside.1)
    by_contra! contra
    have denom := mul_lt_mul_of_pos_right contra (pow_pos Lpos 2)
    exact (not_lt_of_ge room) (div_lt_div_of_pos_left (G.epsilon_positive j) (by positivity) denom)
  have oldWidth : B.sideWidth z.re ≤ 1 / (2 * L * P) := by
    refine ((rooms.2.1 sign j z.re inside.1).2).trans ?_
    change 2 / (G.constant * L * P) ≤ 1 / (2 * L * P)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h := mul_le_mul_of_nonneg_right const (mul_nonneg Lpos.le Ppos.le)
    nlinarith only [h]
  have extent : 2 * B.sideWidth z.re * L * P ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * L * P)).mp oldWidth
    nlinarith only [h]
  have eLarge : Real.exp e ≤ 2 := by
    have half : (1 / 2 : ℝ) ≤ Real.exp (-e) := by
      have h := Real.add_one_le_exp (-e)
      change e ≤ 1 / 100 at error
      linarith only [h, error]
    have prod : Real.exp e * Real.exp (-e) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_left half (Real.exp_pos e).le
    linarith only [prod, h]
  let oldSlope := (3 + G.sideWeight * (m : ℝ)) * (Real.exp (f + e) * ((1 + 2 * e) * L))
  have weight := G.sideWeight_positive
  have Mnonnegative : 0 ≤ M := by dsimp only [M]; positivity
  have oldSlopeBound : oldSlope ≤ M * Real.exp f * L := by
    have expLe : Real.exp (f + e) ≤ Real.exp f * 2 := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left eLarge (Real.exp_pos f).le
    have speedLe : (1 + 2 * e) * L ≤ 2 * L :=
      mul_le_mul_of_nonneg_right (by change e ≤ 1 / 100 at error; linarith only [error]) Lpos.le
    have eNonneg : 0 ≤ e := G.error.nonnegative _
    have product := mul_le_mul expLe speedLe (by positivity : 0 ≤ (1 + 2 * e) * L)
      (by positivity : 0 ≤ Real.exp f * 2)
    dsimp only [oldSlope, M]
    calc
      _ ≤ (3 + G.sideWeight * (m : ℝ)) * ((Real.exp f * 2) * (2 * L)) :=
        mul_le_mul_of_nonneg_left product (by positivity)
      _ = _ := by ring
  have movement : 2 * B.sideWidth z.re * oldSlope ≤ M * Real.exp f / P := by
    calc
      _ ≤ 2 * B.sideWidth z.re * (M * Real.exp f * L) :=
        mul_le_mul_of_nonneg_left oldSlopeBound
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (B.side_positive z.re inside.1).le)
      _ ≤ _ := by
        rw [le_div_iff₀ Ppos]
        have h := mul_le_mul_of_nonneg_right extent (mul_nonneg Mnonnegative (Real.exp_pos f).le)
        nlinarith only [h]
  have raw : -(e + 2 * B.sideWidth z.re * oldSlope) ≤
      ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re :=
    initialOldRoom_barrier_re_ge_aboveSide E T rooms inside above error refLarge referenceOrder
  exact (neg_le_neg (add_le_add (le_refl e) movement)).trans raw

#print axioms initialOldRoom_barrier_re_ge_normalized_deficit

end Hilbert16.FramePolynomial.ChartRoomAssembly
