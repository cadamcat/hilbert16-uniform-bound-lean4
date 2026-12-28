import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialCommonFourthPowerUpper
import Hilbert16.ChartRoomContinuation.InitialMatchedAlignedSideUpper
import Hilbert16.ChartRoomContinuation.InitialMatchedCloseSideUpper
import Hilbert16.ChartRoomContinuation.InitialSideTargetUnique
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # The initial chart's sixth-power upper edge in every original band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours

/-- A matched point lies below the new upper edge in every original band.
At a sixth-power edge with large original side power, points past half the
old side width use the aligned side. The other cases use the barrier
at the matched sample. Source `02-flags.tex:602–630,659–697` and
`04-calculus.tex:795–812`. -/
theorem initialMatchedChart_below_sixth_power_upper
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M) (G : AngularGeometry P)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : ∀ sign j, D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4) (z : ℂ) (late : S.S0 < z.re)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (matched : ∀ j, T.path.referenceLog j z.re = P.referenceLog j z.re ∧ T.path.rate j z.re = P.rate j z.re)
    (error : T.geometry.error.value z.re ≤ 1 / 100)
    {cap : ℝ} (largeCap : 32 ≤ cap) (capBound : G.constant ≤ cap) (compatible : G.constant ≤ T.geometry.constant)
    (refLarge : ∀ j, 11 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ j i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re)
    (separation : ∀ j, cap * (4 * (3 + T.geometry.sideWeight * (m : ℝ))) ≤ 1 + P.referenceLog j z.re)
    (expBound : ∀ j, cap * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re))
    (scaleRatio : ∀ j i, j < i → Real.exp (T.path.referenceLog i z.re) ≤
      (1 / (16 * T.geometry.sideWeight * (m : ℝ))) * Real.exp (T.path.referenceLog j z.re))
    (sideCompare : ∀ sign j, S.side sign j z.re ≤ (G.room sign j).side z.re)
    (upperFormula : ∀ sign j, (G.room sign j).upper z.re =
      (G.room sign j).side z.re + 2 * (2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6)))
    (aligned : ∀ sign j, NearOriginalSide T z sign j →
      (T.geometry.room sign j).side z.re ≤ (G.room sign j).side z.re) :
    ∀ sign j, z ∈ (T.geometry.room sign j).domain → signedHeight sign z < (G.room sign j).upper z.re := by
  intro sign j inside
  rw [upperFormula]
  let B := T.geometry.room sign j
  have sideLe := add_le_add (sideCompare sign j)
    (le_refl (2 * (2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6))))
  have rate := (matched j).2.symm
  have reference := (matched j).1.symm
  by_cases covered : signedHeight sign z ≤ B.side z.re ∨ T.geometry.sidePower ≤ 3 ∨
      7 ≤ T.geometry.bufferPower
  · exact (initialMatchedChart_below_common_fourth_power_upper_with_width_constant E T rooms inside
      error (refLarge j) (referenceOrder j) covered ordinary value freeLog rate reference S
      (det sign j) weight power late G.constant_positive largeCap capBound (separation j) (expBound j)).trans_le sideLe
  have above : B.side z.re ≤ signedHeight sign z :=
    (lt_of_not_ge (fun h => covered (.inl h))).le
  have sidePower : 3 < T.geometry.sidePower :=
    lt_of_not_ge (fun h => covered (.inr (.inl h)))
  have bufferLt : T.geometry.bufferPower < 7 :=
    lt_of_not_ge (fun h => covered (.inr (.inr h)))
  have bufferGtReal : (5 : ℝ) < (T.geometry.bufferPower : ℝ) := by
    linarith only [sidePower, rooms.2.2.1]
  have bufferGt : 5 < T.geometry.bufferPower := by exact_mod_cast bufferGtReal
  have oldPower : T.geometry.bufferPower = 6 := by omega
  by_cases close : signedHeight sign z - B.side z.re ≤ B.sideWidth z.re / 2
  · have expPay : G.constant * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re) :=
      (mul_le_mul_of_nonneg_right capBound (by positivity)).trans (expBound j)
    exact (initialMatchedChart_below_sixth_power_upper_close_side_with_width_constant E T rooms inside
      above close oldPower error (refLarge j) (scaleRatio j) ordinary value freeLog rate reference S
      (det sign j) weight power late G.constant_positive compatible expPay).trans_le sideLe
  · have near : NearOriginalSide T z sign j := ⟨inside, oldPower, sidePower, (lt_of_not_ge close).le⟩
    exact initialMatchedChart_below_sixth_power_upper_of_aligned_side E T rooms inside
      oldPower G rate reference compatible (aligned sign j near)

#print axioms initialMatchedChart_below_sixth_power_upper

end Hilbert16.FramePolynomial.ChartRoomAssembly
