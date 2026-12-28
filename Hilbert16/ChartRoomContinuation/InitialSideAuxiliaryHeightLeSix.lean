import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # The original side as an auxiliary height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Separation (atHeight_mem_band_iff)
open Hilbert16.PackageProofs.RetainedContours (abs_lateralSign)

/-- A sample at least half a polynomial side width beyond its original
side is separated from that side by a common multiple of the seventh
power of its height. Source `02-flags.tex:602–630` and `04-calculus.tex:695–745,795–812`. -/
theorem initialBand_auxiliary_side_separation_of_le_six
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : ∀ i, ChartTestRooms E (A.test i))
    (i : ι) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ ((A.test i).geometry.room sign j).domain)
    (exponent : (A.test i).geometry.bufferPower ≤ 6)
    (error : (A.test i).geometry.error.value z.re ≤ 1 / 100)
    (rateOne : 1 ≤ (A.test i).path.rate j z.re)
    (separated : ((A.test i).geometry.room sign j).sideWidth z.re / 2 ≤
      signedHeight sign z - ((A.test i).geometry.room sign j).side z.re) :
    let s := ((A.test i).geometry.room sign j).side z.re
    let v := signedHeight sign z
    atHeight sign z.re s ∈ ((A.test i).geometry.room sign j).domain ∧ 0 < s ∧
      v ^ 7 / (256 * A.commonBound * (1 + A.commonBound) ^ 6) ≤ v - s := by
  let T := A.test i
  let G := T.geometry
  let B := G.room sign j
  let s := B.side z.re
  let v := signedHeight sign z
  let Λ := T.path.rate j z.re
  let f := T.path.referenceLog j z.re
  let C₀ := A.commonBound
  let W := 256 * C₀ * (1 + C₀) ^ 6
  have late : B.start < z.re := inside.1
  have ratePos : 0 < Λ := zero_lt_one.trans_le rateOne
  have constantPos : 0 < C₀ := A.commonBound_positive
  have cgPos := G.constant_positive
  have wPos : 0 < W := by dsimp only [W]; positivity
  have refLarge : 1 < f := G.reference_positive sign j j z.re late
  have refPos : 0 < 1 + f := by linarith only [refLarge]
  have good := (B.collar_small z.re late).1
  have collar := B.collar_positive z.re late
  have sideWidth := B.side_positive z.re late
  obtain ⟨lower, middle, upper⟩ := B.ordered z.re late
  have sPos : 0 < s := by dsimp only [s]; linarith only [good, collar, sideWidth, middle]
  have vPos : 0 < v := by change B.sideWidth z.re / 2 ≤ v - s at separated; linarith only [sPos, sideWidth, separated]
  have inSide : atHeight sign z.re s ∈ B.domain := (atHeight_mem_band_iff B z.re s).mpr
    ⟨late, by dsimp only [s]; linarith only [lower, middle, collar, sideWidth],
      by dsimp only [s]; linarith only [upper, sideWidth]⟩
  have vBound : v ≤ 2 / Λ := by
    have h := initialOldRoom_height_le_two_div_rate E T (rooms i) inside error
    have same : |v| = |z.im| := by rw [show v = signedHeight sign z from rfl, signedHeight,
      abs_mul, abs_lateralSign, one_mul]
    exact (le_abs_self v).trans (same.symm ▸ h)
  have fBound : 1 + f ≤ (1 + C₀) * Λ := by
    have h : f ≤ Λ * G.constant := (div_le_iff₀ cgPos).mp (G.real_rate_bounds sign j j z.re late).1
    have hc := mul_le_mul_of_nonneg_left (A.geometry_bound i) ratePos.le
    nlinarith only [h, hc, rateOne]
  have lowerWidth : 1 / (C₀ * (1 + C₀) ^ 6 * Λ ^ 7) ≤ B.sideWidth z.re := by
    calc
      _ ≤ 1 / (G.constant * Λ * (1 + f) ^ 6) := by
        apply one_div_le_one_div_of_le (by positivity : 0 < G.constant * Λ * (1 + f) ^ 6)
        calc
          _ ≤ C₀ * Λ * ((1 + C₀) * Λ) ^ 6 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) ratePos.le)
              (pow_le_pow_left₀ refPos.le fBound _) (pow_nonneg refPos.le _) (by positivity)
          _ = _ := by ring
      _ ≤ 1 / (G.constant * Λ * (1 + f) ^ G.bufferPower) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith only [refLarge]) exponent) (by positivity)
      _ ≤ _ := G.side_width_lower sign j z.re late
  change atHeight sign z.re s ∈ B.domain ∧ 0 < s ∧ v ^ 7 / W ≤ v - s
  refine ⟨inSide, sPos, ?_⟩
  calc
    _ ≤ (2 / Λ) ^ 7 / W := div_le_div_of_nonneg_right (pow_le_pow_left₀ vPos.le vBound _) wPos.le
    _ = (1 / (C₀ * (1 + C₀) ^ 6 * Λ ^ 7)) / 2 := by
      dsimp only [W]
      rw [div_pow]
      field_simp [constantPos.ne', ratePos.ne', show 1 + C₀ ≠ 0 by positivity]
      <;> ring
    _ ≤ B.sideWidth z.re / 2 := div_le_div_of_nonneg_right lowerWidth (by norm_num)
    _ ≤ _ := separated

#print axioms initialBand_auxiliary_side_separation_of_le_six

end Hilbert16.FramePolynomial.ChartRoomAssembly
