import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMatchedBufferedAlignedSide
import Hilbert16.ChartRoomContinuation.InitialMatchedBufferedCloseSide
import Hilbert16.ChartRoomContinuation.InitialPastHalfOriginalSide
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # The buffered upper edge at a matched chart sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours

/-- At every incident original band, either the sample is within the
barrier displacement budget or the original side serves as an
auxiliary match. Source: `02-flags.tex:602–630,659–697` and
`04-calculus.tex:695–745,795–812`. -/
theorem initialMatchedChart_below_admissible_power_upper
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M) (G : AngularGeometry P)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : ∀ sign j, D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = T.geometry.sidePower) (z : ℂ) (late : S.S0 < z.re)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (matched : ∀ j, T.path.referenceLog j z.re = P.referenceLog j z.re ∧ T.path.rate j z.re = P.rate j z.re)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (compatible : G.constant ≤ T.geometry.constant)
    (refLarge : ∀ j, 11 ≤ T.path.referenceLog j z.re)
    {buffer : ℕ} (bufferLe : buffer ≤ T.geometry.bufferPower) (bufferSix : buffer ≤ 6)
    (expBound : ∀ j, G.constant * (1 + P.referenceLog j z.re) ^ buffer ≤ Real.exp (P.referenceLog j z.re))
    (scaleRatio : ∀ j i, j < i → Real.exp (T.path.referenceLog i z.re) ≤
      (1 / (16 * T.geometry.sideWeight * (m : ℝ))) * Real.exp (T.path.referenceLog j z.re))
    (sideCompare : ∀ sign j, S.side sign j z.re ≤ (G.room sign j).side z.re)
    (upperFormula : ∀ sign j, (G.room sign j).upper z.re =
      (G.room sign j).side z.re + 2 * (2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ buffer)))
    (aligned : ∀ sign j, PastHalfOriginalSide T z sign j →
      (T.geometry.room sign j).side z.re ≤ (G.room sign j).side z.re) :
    ∀ sign j, z ∈ (T.geometry.room sign j).domain → signedHeight sign z < (G.room sign j).upper z.re := by
  intro sign j inside
  rw [upperFormula]
  let B := T.geometry.room sign j
  have rate := (matched j).2.symm
  have reference := (matched j).1.symm
  by_cases close : signedHeight sign z - B.side z.re ≤ B.sideWidth z.re / 2 ∨ 6 < T.geometry.bufferPower
  · have bound := initialMatchedChart_below_buffered_upper_close_side E T rooms inside
      close bufferLe bufferSix error (refLarge j) (scaleRatio j) ordinary value freeLog rate reference
      S (det sign j) weight power late G.constant_positive compatible (expBound j)
    exact bound.trans_le (add_le_add (sideCompare sign j) le_rfl)
  · have near : PastHalfOriginalSide T z sign j :=
      ⟨inside, le_of_not_gt (fun h => close (.inr h)), le_of_not_ge (fun h => close (.inl h))⟩
    exact initialMatchedChart_below_buffered_upper_of_aligned_side E T rooms inside bufferLe
      G rate reference compatible (aligned sign j near)

#print axioms initialMatchedChart_below_admissible_power_upper

end Hilbert16.FramePolynomial.ChartRoomAssembly
