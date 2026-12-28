import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialGoodCollarBandUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # Uniqueness of the original side target -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Separation (atHeight_mem_band_iff good_height_mem_band)
open Hilbert16.PackageProofs.RetainedContours (atHeight_signedHeight)

/-- A sample past half the side width in an original sixth-power buffer
whose side power exceeds three. Source `02-flags.tex:602–630` and
`04-calculus.tex:795–812`. -/
def NearOriginalSide {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) (sign : Bool) (j : Fin m) : Prop :=
  let B := T.geometry.room sign j
  z ∈ B.domain ∧ T.geometry.bufferPower = 6 ∧ 3 < T.geometry.sidePower ∧
    B.sideWidth z.re / 2 ≤ signedHeight sign z - B.side z.re

/-- A sample requiring the original side as an auxiliary target has a
unique signed band for that target and lies in no lower half of an original
good collar. Source `02-flags.tex:581–630` and `04-calculus.tex:695–745,795–812`. -/
theorem initialBand_side_target_unique
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {z : ℂ} (late : T.geometry.commonStart < z.re)
    (error : T.geometry.error.value z.re ≤ 1 / 100)
    (rates : ∀ j, 4 ≤ T.path.rate j z.re) (half : ∀ j, T.geometry.epsilon j ≤ 1 / 2)
    (gaps : ∀ i j, i < j → 10 ≤ T.path.rate i z.re - T.path.rate j z.re)
    {s : Bool} {i : Fin m} (near : NearOriginalSide T z s i) :
    (∀ t j, NearOriginalSide T z t j → (s, i) = (t, j)) ∧
      ∀ t j, ¬ ((T.geometry.room t j).good z.re - (T.geometry.room t j).collarWidth z.re ≤ signedHeight t z ∧
        signedHeight t z ≤ (T.geometry.room t j).good z.re - (T.geometry.room t j).collarWidth z.re / 2) := by
  let G := T.geometry
  have above {t : Bool} {j : Fin m} (h : NearOriginalSide T z t j) :
      (G.room t j).good z.re - (G.room t j).collarWidth z.re ≤ signedHeight t z := by
    let B := G.room t j
    have start : B.start < z.re := h.1.1
    have hgap : B.sideWidth z.re / 2 ≤ signedHeight t z - B.side z.re := h.2.2.2
    change B.good z.re - B.collarWidth z.re ≤ signedHeight t z
    linarith only [hgap, (B.ordered z.re start).2.1, B.collar_positive z.re start,
      B.side_positive z.re start]
  constructor
  · intro t j other
    exact initialBand_above_lower_good_unique E T rooms late error rates half gaps
      near.1 other.1 (above near) (above other)
  · intro t j lowerHalf
    let B := G.room t j
    have start : B.start < z.re := by change (G.room t j).start < z.re; rwa [G.common_start]
    have vLower : B.good z.re - B.collarWidth z.re ≤ signedHeight t z := lowerHalf.1
    have vUpper : signedHeight t z ≤ B.good z.re - B.collarWidth z.re / 2 := lowerHalf.2
    have goodInside := good_height_mem_band B start
    have goodUpper := ((atHeight_mem_band_iff B z.re (B.good z.re)).mp goodInside).2.2
    have collar := B.collar_positive z.re start
    have inRoom : z ∈ B.domain := by
      rw [← atHeight_signedHeight t z]
      exact (atHeight_mem_band_iff B z.re (signedHeight t z)).mpr
        ⟨start, ((B.ordered z.re start).1).trans_le vLower, by linarith only [vUpper, goodUpper, collar]⟩
    have same := initialBand_above_lower_good_unique E T rooms late error rates half gaps
      near.1 inRoom (above near) vLower
    have sameSide := congrArg Prod.fst same
    have sameIndex := congrArg Prod.snd same
    dsimp only at sameSide sameIndex
    subst t
    subst j
    have hgap : B.sideWidth z.re / 2 ≤ signedHeight s z - B.side z.re := near.2.2.2
    linarith only [hgap, vUpper, (B.ordered z.re start).2.1, collar, B.side_positive z.re start]

#print axioms initialBand_side_target_unique

end Hilbert16.FramePolynomial.ChartRoomAssembly
