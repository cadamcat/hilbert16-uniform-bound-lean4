import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialGoodCollarEarlierBand
/-! # The band containing the good collar or side at a sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- At sufficiently large rates and rate gaps, a sample can lie at or above
the lower good-collar edge in at most one incident signed band. This applies
both to good-collar samples and to points above a side.
Source `02-flags.tex:581–619,735–760` and `04-calculus.tex:795–812`. -/
theorem initialBand_above_lower_good_unique
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {z : ℂ} (late : T.geometry.commonStart < z.re)
    (error : T.geometry.error.value z.re ≤ 1 / 100)
    (rates : ∀ j, 4 ≤ T.path.rate j z.re) (half : ∀ j, T.geometry.epsilon j ≤ 1 / 2)
    (gaps : ∀ i j, i < j → 10 ≤ T.path.rate i z.re - T.path.rate j z.re)
    {s t : Bool} {i j : Fin m}
    (insideI : z ∈ (T.geometry.room s i).domain)
    (insideJ : z ∈ (T.geometry.room t j).domain)
    (first : (T.geometry.room s i).good z.re - (T.geometry.room s i).collarWidth z.re ≤ signedHeight s z)
    (second : (T.geometry.room t j).good z.re - (T.geometry.room t j).collarWidth z.re ≤ signedHeight t z) :
    (s, i) = (t, j) := by
  let G := T.geometry
  have positive (sign : Bool) (l : Fin m)
      (lower : (G.room sign l).good z.re - (G.room sign l).collarWidth z.re ≤ signedHeight sign z) :
      0 < signedHeight sign z := by
    have roomLate : (G.room sign l).start < z.re := by rwa [G.common_start]
    obtain ⟨goodPositive, collarSmall⟩ := (G.room sign l).collar_small z.re roomLate
    linarith only [goodPositive, collarSmall, lower]
  have posFirst := positive s i first
  have posSecond := positive t j second
  have sameSign : s = t := by
    cases s <;> cases t
    · rfl
    · simp [signedHeight, lateralSign] at posFirst posSecond
      linarith only [posFirst, posSecond]
    · simp [signedHeight, lateralSign] at posFirst posSecond
      linarith only [posFirst, posSecond]
    · rfl
  subst t
  rcases lt_trichotomy i j with earlier | equal | later
  · exact (initialGoodCollar_excludes_earlier_band E T rooms earlier late error (rates j) (half j)
      (gaps i j earlier) insideJ second insideI).elim
  · exact congrArg (Prod.mk s) equal
  · exact (initialGoodCollar_excludes_earlier_band E T rooms later late error (rates i) (half i)
      (gaps j i later) insideI first insideJ).elim

#print axioms initialBand_above_lower_good_unique

end Hilbert16.FramePolynomial.ChartRoomAssembly
