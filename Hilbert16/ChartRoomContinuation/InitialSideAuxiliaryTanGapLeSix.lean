import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryHeight
import Hilbert16.ChartRoomContinuation.InitialGoodCollarPhase
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.ChartRoomContinuation.InitialSideAuxiliaryHeightLeSix
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # Squared tangent separation at the original side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.PackageProofs.RetainedContours (abs_lateralSign atHeight_im atHeight_signedHeight)

/-- Beyond half the original polynomial side width the original side is
an admitted auxiliary point with comparable height and an eighth-power
squared tangent separation. Source `02-flags.tex:581–630` and
`04-calculus.tex:695–745,795–812`. -/
theorem initialBand_auxiliary_side_tan_gap_of_le_six
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : ∀ i, ChartTestRooms E (A.test i))
    {a : ℝ} (aPositive : 0 < a) (i : ι) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ ((A.test i).geometry.room sign j).domain)
    (exponent : (A.test i).geometry.bufferPower ≤ 6)
    (error : (A.test i).geometry.error.value z.re ≤ 1 / 100)
    (rate : 4 ≤ (A.test i).path.rate j z.re) (half : (A.test i).geometry.epsilon j ≤ 1 / 2)
    (pole : a * |z.im| < Real.pi / 2)
    (separated : ((A.test i).geometry.room sign j).sideWidth z.re / 2 ≤
      signedHeight sign z - ((A.test i).geometry.room sign j).side z.re) :
    let w := atHeight sign z.re (((A.test i).geometry.room sign j).side z.re)
    w ∈ ((A.test i).geometry.room sign j).domain ∧ (3 / 8 : ℝ) * |z.im| ≤ |w.im| ∧ |w.im| < |z.im| ∧
      a ^ 2 / (256 * A.commonBound * (1 + A.commonBound) ^ 6) * |z.im| ^ 8 ≤
        |Real.tan (a * z.im) ^ 2 - Real.tan (a * w.im) ^ 2| := by
  let T := A.test i
  let B := T.geometry.room sign j
  let s := B.side z.re
  let v := signedHeight sign z
  let w := atHeight sign z.re s
  let Λ := T.path.rate j z.re
  let W := 256 * A.commonBound * (1 + A.commonBound) ^ 6
  have late : B.start < z.re := inside.1
  have rateOne : 1 ≤ Λ := by change 4 ≤ Λ at rate; linarith only [rate]
  have ratePos : 0 < Λ := zero_lt_one.trans_le rateOne
  obtain ⟨auxiliary, sidePos, gap⟩ := initialBand_auxiliary_side_separation_of_le_six E A rooms i
    inside exponent error rateOne separated
  have sideLt : s < v := by
    change B.sideWidth z.re / 2 ≤ v - s at separated
    linarith only [B.side_positive z.re late, separated]
  have samplePos : 0 < v := sidePos.trans sideLt
  have sampleAbs : |z.im| = v := by
    have same : |v| = |z.im| := by rw [show v = signedHeight sign z from rfl, signedHeight,
      abs_mul, abs_lateralSign, one_mul]
    rwa [abs_of_pos samplePos, eq_comm] at same
  have auxiliaryAbs : |w.im| = s := by
    dsimp only [w]
    rw [atHeight_im, abs_mul, abs_lateralSign, abs_of_pos sidePos, one_mul]
  have goodBound := (initialGoodCollar_height_phase T.geometry sign j late error rate half
    (v := B.good z.re - B.collarWidth z.re) le_rfl
      (sub_le_self _ (B.collar_positive z.re late).le)).1
  have auxBound : 3 / (4 * Λ) ≤ s := by
    change 3 / (4 * Λ) < B.good z.re - B.collarWidth z.re at goodBound
    change 3 / (4 * Λ) ≤ B.side z.re
    linarith only [goodBound, (B.ordered z.re late).2.1, B.collar_positive z.re late,
      B.side_positive z.re late]
  have vBound : v ≤ 2 / Λ := by
    simpa only [sampleAbs] using initialOldRoom_height_le_two_div_rate E T (rooms i) inside error
  have comparable : (3 / 8 : ℝ) * v ≤ s := by
    calc
      _ ≤ (3 / 8 : ℝ) * (2 / Λ) := mul_le_mul_of_nonneg_left vBound (by norm_num)
      _ = 3 / (4 * Λ) := by field_simp [ratePos.ne']; ring
      _ ≤ _ := auxBound
  have tanSq (t : ℝ) : Real.tan (a * (lateralSign sign * t)) ^ 2 = Real.tan (a * t) ^ 2 := by
    cases sign <;> simp [lateralSign, mul_neg, Real.tan_neg]
  have sampleIm : z.im = lateralSign sign * v := by
    simpa only [v, atHeight_im] using (congrArg Complex.im (atHeight_signedHeight sign z)).symm
  have auxIm : w.im = lateralSign sign * s := atHeight_im sign z.re s
  have scaled := initialTan_sq_sub_ge_height_gap aPositive sidePos.le sideLt (sampleAbs ▸ pole)
  refine ⟨auxiliary, ?_, ?_, ?_⟩
  · change (3 / 8 : ℝ) * |z.im| ≤ |w.im|
    rw [sampleAbs, auxiliaryAbs]
    exact comparable
  · change |w.im| < |z.im|
    rw [sampleAbs, auxiliaryAbs]
    exact sideLt
  · change a ^ 2 / W * |z.im| ^ 8 ≤ |Real.tan (a * z.im) ^ 2 - Real.tan (a * w.im) ^ 2|
    rw [sampleAbs, sampleIm, auxIm, tanSq, tanSq]
    calc
      _ = a ^ 2 * v * (v ^ 7 / W) := by rw [pow_succ]; ring
      _ ≤ a ^ 2 * v * (v - s) := mul_le_mul_of_nonneg_left gap (by positivity)
      _ ≤ _ := scaled.trans (le_abs_self _)

#print axioms initialBand_auxiliary_side_tan_gap_of_le_six

end Hilbert16.FramePolynomial.ChartRoomAssembly
