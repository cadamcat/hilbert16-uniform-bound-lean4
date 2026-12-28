import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-! # The buffered upper edge at an aligned chart side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- At matched column data, an aligned side with a compatible buffered
width contains the full open upper edge of the original buffered room.
Source `02-flags.tex:602–630` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_below_buffered_upper_of_aligned_side
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    {buffer : ℕ} (bufferLe : buffer ≤ T.geometry.bufferPower)
    {P : FreePath F} (G : AngularGeometry P)
    (rate : P.rate j z.re = T.path.rate j z.re)
    (reference : P.referenceLog j z.re = T.path.referenceLog j z.re)
    (constant : G.constant ≤ T.geometry.constant)
    (aligned : (T.geometry.room sign j).side z.re ≤ (G.room sign j).side z.re) :
    signedHeight sign z < (G.room sign j).side z.re +
      2 * (2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ buffer)) := by
  let B := T.geometry.room sign j
  let Λ := P.rate j z.re
  let f := P.referenceLog j z.re
  have ratePos : 0 < Λ := by
    simpa only [Λ, rate] using T.geometry.rates_positive sign j z.re inside.1
  have refLarge : 1 < f := by
    simpa only [f, reference] using T.geometry.reference_positive sign j j z.re inside.1
  have basePos : 0 < 1 + f := by linarith only [refLarge]
  have cgPos := G.constant_positive
  obtain ⟨edge, oldWidth⟩ := rooms.2.1 sign j z.re inside.1
  have widthBound : B.sideWidth z.re ≤ 2 / (G.constant * Λ * (1 + f) ^ buffer) := by
    have powBound := pow_le_pow_right₀ (by linarith only [refLarge] : 1 ≤ 1 + f) bufferLe
    have h : B.sideWidth z.re ≤ 2 / (T.geometry.constant * Λ * (1 + f) ^ T.geometry.bufferPower) := by
      simpa only [Λ, f, reference, rate] using oldWidth
    refine h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right constant ratePos.le)
      (pow_nonneg basePos.le _)).trans
      (mul_le_mul_of_nonneg_left powBound (mul_nonneg T.geometry.constant_positive.le ratePos.le))
  change signedHeight sign z < (G.room sign j).side z.re + 2 * (2 / (G.constant * Λ * (1 + f) ^ buffer))
  have sample : signedHeight sign z < B.upper z.re := inside.2.2
  have edge' : B.upper z.re ≤ B.side z.re + 2 * B.sideWidth z.re := edge
  have aligned' : B.side z.re ≤ (G.room sign j).side z.re := aligned
  linarith only [sample, edge', aligned', widthBound]

#print axioms initialMatchedChart_below_buffered_upper_of_aligned_side

end Hilbert16.FramePolynomial.ChartRoomAssembly
