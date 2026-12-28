import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.SlackPowers
/-! # Heights in the zones of a band

The first band reaches below the real ray to the reciprocal of one plus its rate. In the region of a band between
its lower height and its side, every height is at most a constant over the rate of the band. Below the inner lower
edge of the narrower geometry it is at most a constant over the rate of the band under it, and above the side of the
narrower geometry at most a constant over the rate of the band.
Source: `02-flags.tex:581–697,729–774`; `03-separation.tex:114–147,276–277`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours Hilbert16.PackageProofs.UniformContours

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem zone_re_atHeight (sign : Bool) (u t : ℝ) : (atHeight sign u t).re = u := by
  simp [atHeight]

private theorem zone_signedHeight_atHeight (sign : Bool) (u t : ℝ) : signedHeight sign (atHeight sign u t) = t := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

/-- The depth of the first band below the real ray: half the lower slack of the first band of a geometry. -/
def slackFloor (G₂ : AngularGeometry P) (sign : Bool) (u : ℝ) : ℝ :=
  if h : 0 < m then lowerSlack G₂ ⟨0, h⟩ u / 2 else 1

theorem slackFloor_pos (G₂ : AngularGeometry P) (sign : Bool) (u : ℝ) : 0 < slackFloor G₂ sign u := by
  unfold slackFloor
  split_ifs with h
  · exact half_pos (costSlack_pos _)
  · exact one_pos

theorem slackFloor_continuous (G₂ : AngularGeometry P) (sign : Bool) : Continuous (slackFloor G₂ sign) := by
  by_cases h : 0 < m
  · have eq : slackFloor G₂ sign = fun u => lowerSlack G₂ ⟨0, h⟩ u / 2 := by
      funext u
      unfold slackFloor
      rw [dif_pos h]
    rw [eq]
    exact (lowerSlack_continuous G₂ _).div_const 2
  · have eq : slackFloor G₂ sign = fun _ => 1 := by
      funext u
      unfold slackFloor
      rw [dif_neg h]
    rw [eq]
    exact continuous_const

theorem slackFloor_eq (G₂ : AngularGeometry P) {j : Fin m} (zero : j.val = 0) (sign : Bool) (u : ℝ) :
    slackFloor G₂ sign u = lowerSlack G₂ j u / 2 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (⟨0, hm⟩ : Fin m) = j := Fin.ext zero.symm
  unfold slackFloor
  rw [dif_pos hm, hj]

theorem slackFloor_le (G₂ : AngularGeometry P) (sign : Bool) (j : Fin m) (zero : j.val = 0) (u : ℝ) :
    slackFloor G₂ sign u ≤ lowerSlack G₂ j u / 2 :=
  (slackFloor_eq G₂ zero sign u).le

theorem lowerBand_of_zero {j : Fin m} (zero : j.val = 0) : lowerBand j = j := Fin.ext (by simp [lowerBand, zero])

/-- A height strictly inside the room of a band is at most the constant over the rate of the band. -/
theorem band_height_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u t : ℝ} (late : G.commonStart < u)
    (lo : (G.room sign j).lower u < t) (hi : t < (G.room sign j).upper u) : |t| ≤ G.constant / P.rate j u := by
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have mem : atHeight sign u t ∈ (G.room sign j).domain := by
    simp only [BandRoom.domain, Set.mem_setOf_eq, zone_re_atHeight, zone_signedHeight_atHeight]
    exact ⟨st, lo, hi⟩
  have h := room_height_le G mem
  rwa [zone_signedHeight_atHeight, zone_re_atHeight] at h

theorem good_height_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ} (late : G.commonStart < u) :
    |(G.room sign j).good u| ≤ G.constant / P.rate j u := by
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have o := (G.room sign j).ordered u st
  have cw := (G.room sign j).collar_positive u st
  have sw := (G.room sign j).side_positive u st
  exact band_height_le G late (by linarith [o.1]) (by linarith [o.2.1, o.2.2])

theorem good_positive (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ} (late : G.commonStart < u) :
    0 < (G.room sign j).good u := by
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact late
  exact ((G.room sign j).collar_small u st).1

/-- Heights in the region of a band, from its lower height on to its side. -/
theorem region_height_le (G G₂ : AngularGeometry P) {s : ℝ} (commonG : G.commonStart = s)
    (common₂ : G₂.commonStart = s) {floor : Bool → ℝ → ℝ}
    (floorLe : ∀ sign (j : Fin m), j.val = 0 → ∀ u, floor sign u ≤ lowerSlack G₂ j u / 2)
    {sign : Bool} {j : Fin m} {u t : ℝ} (hu : s < u)
    (lo : nestLow G floor (lowerSlack G₂) sign j u < t) (hi : t < (G.room sign j).side u) :
    |t| ≤ (G.constant + G₂.constant + 1) / P.rate j u := by
  have lateG : G.commonStart < u := by rw [commonG]; exact hu
  have late₂ : G₂.commonStart < u := by rw [common₂]; exact hu
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact lateG
  have rate0 : 0 < P.rate j u := G.rates_positive sign j u st
  have K0 := G.constant_positive
  have K₂0 := G₂.constant_positive
  have o := (G.room sign j).ordered u st
  have cw := (G.room sign j).collar_positive u st
  have sw := (G.room sign j).side_positive u st
  have wider : G.constant / P.rate j u ≤ (G.constant + G₂.constant + 1) / P.rate j u :=
    div_le_div_of_nonneg_right (by linarith) rate0.le
  by_cases inside : (G.room sign j).lower u < t
  · exact (band_height_le G lateG inside (by linarith [o.2.2])).trans wider
  push_neg at inside
  have g2pos := good_positive G₂ (sign := sign) (j := j) late₂
  by_cases h0 : j.val = 0
  · have low : nestLow G floor (lowerSlack G₂) sign j u = -floor sign u - 2 * lowerSlack G₂ j u := by
      simp [nestLow, h0]
    rw [low] at lo
    by_cases nonneg : 0 ≤ t
    · have good := good_height_le G (sign := sign) (j := j) lateG
      have below : t ≤ (G.room sign j).good u := by linarith [o.1]
      have goodPos := good_positive G (sign := sign) (j := j) lateG
      rw [abs_of_nonneg nonneg]
      rw [abs_of_pos goodPos] at good
      linarith
    · push_neg at nonneg
      rw [abs_of_neg nonneg]
      have floorBound := floorLe sign j h0 u
      have slack := collarSlack_le G₂ late₂ sign (lowerBand j)
      rw [lowerBand_of_zero h0] at slack
      have st₂ : (G₂.room sign j).start < u := by rw [G₂.common_start]; exact late₂
      have small := ((G₂.room sign j).collar_small u st₂).2
      have good₂ := good_height_le G₂ (sign := sign) (j := j) late₂
      rw [abs_of_pos (good_positive G₂ late₂)] at good₂
      have slackEq : lowerSlack G₂ j u = costSlack (collarCost G₂ j u) := by
        unfold lowerSlack
        rw [lowerBand_of_zero h0]
      rw [slackEq] at lo floorBound
      have slack0 := costSlack_pos (collarCost G₂ j u)
      have total : -t ≤ G₂.constant / P.rate j u := by linarith
      have quotient : G₂.constant / P.rate j u ≤ (G.constant + G₂.constant + 1) / P.rate j u :=
        div_le_div_of_nonneg_right (by linarith) rate0.le
      linarith
  · have low : nestLow G floor (lowerSlack G₂) sign j u = (G.room sign j).lower u := by
      simp [nestLow, h0]
    rw [low] at lo
    linarith

/-- Heights of a band below the inner lower edge of the narrower geometry. -/
theorem lowZone_height_le (G G₂ : AngularGeometry P) {s : ℝ} (commonG : G.commonStart = s)
    (common₂ : G₂.commonStart = s) {floor : Bool → ℝ → ℝ} (floorPos : ∀ sign u, 0 < floor sign u)
    (floorLe : ∀ sign (j : Fin m), j.val = 0 → ∀ u, floor sign u ≤ lowerSlack G₂ j u / 2)
    {sign : Bool} {j : Fin m} {u t : ℝ} (hu : s < u)
    (lo : nestLow G floor (lowerSlack G₂) sign j u < t) (hi : t < innerLow floor G₂ sign j u) :
    |t| ≤ (G₂.constant + 1) / P.rate (lowerBand j) u := by
  have lateG : G.commonStart < u := by rw [commonG]; exact hu
  have late₂ : G₂.commonStart < u := by rw [common₂]; exact hu
  have K₂0 := G₂.constant_positive
  by_cases h0 : j.val = 0
  · have st : (G₂.room sign j).start < u := by rw [G₂.common_start]; exact late₂
    have rate0 : 0 < P.rate j u := G₂.rates_positive sign j u st
    have low : nestLow G floor (lowerSlack G₂) sign j u = -floor sign u - 2 * lowerSlack G₂ j u := by
      simp [nestLow, h0]
    have inner : innerLow floor G₂ sign j u = max (-((G₂.room sign j).side u / 4)) (-floor sign u) := by
      simp [innerLow, h0]
    rw [low] at lo
    rw [inner] at hi
    have floorPos := floorPos sign u
    have o := (G₂.room sign j).ordered u st
    have cw := (G₂.room sign j).collar_positive u st
    have sw := (G₂.room sign j).side_positive u st
    have goodPos := good_positive G₂ (sign := sign) (j := j) late₂
    have sidePos : 0 < (G₂.room sign j).side u := by linarith [o.2.1]
    have negative : t < 0 := by
      have : max (-((G₂.room sign j).side u / 4)) (-floor sign u) < 0 :=
        max_lt (by linarith) (by linarith)
      linarith
    rw [abs_of_neg negative, lowerBand_of_zero h0]
    have floorBound := floorLe sign j h0 u
    have slack := collarSlack_le G₂ late₂ sign (lowerBand j)
    rw [lowerBand_of_zero h0] at slack
    have small := ((G₂.room sign j).collar_small u st).2
    have good₂ := good_height_le G₂ (sign := sign) (j := j) late₂
    rw [abs_of_pos goodPos] at good₂
    have slackEq : lowerSlack G₂ j u = costSlack (collarCost G₂ j u) := by
      unfold lowerSlack
      rw [lowerBand_of_zero h0]
    rw [slackEq] at lo floorBound
    have slack0 := costSlack_pos (collarCost G₂ j u)
    have total : -t ≤ G₂.constant / P.rate j u := by linarith
    have quotient : G₂.constant / P.rate j u ≤ (G₂.constant + 1) / P.rate j u :=
      div_le_div_of_nonneg_right (by linarith) rate0.le
    linarith
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
    have low : nestLow G floor (lowerSlack G₂) sign j u = (G.room sign j).lower u := by
      simp [nestLow, h0]
    have inner : innerLow floor G₂ sign j u = (G₂.room sign (lowerBand j)).good u := by
      unfold innerLow
      exact dif_neg h0
    rw [low] at lo
    rw [inner] at hi
    have edge : (G.room sign j).lower u =
        (G.room sign (lowerBand j)).good u - (G.room sign (lowerBand j)).collarWidth u :=
      G.entering_boundary sign j hpos u lateG
    have stp : (G.room sign (lowerBand j)).start < u := by rw [G.common_start]; exact lateG
    have smallG := (G.room sign (lowerBand j)).collar_small u stp
    have cwp := (G.room sign (lowerBand j)).collar_positive u stp
    have positive : 0 < t := by
      rw [edge] at lo
      linarith [smallG.1, smallG.2]
    have good₂ := good_height_le G₂ (sign := sign) (j := lowerBand j) late₂
    rw [abs_of_pos (good_positive G₂ late₂)] at good₂
    rw [abs_of_pos positive]
    have st₂ : (G₂.room sign (lowerBand j)).start < u := by rw [G₂.common_start]; exact late₂
    have rate0 : 0 < P.rate (lowerBand j) u := G₂.rates_positive sign (lowerBand j) u st₂
    calc t ≤ G₂.constant / P.rate (lowerBand j) u := by linarith
      _ ≤ (G₂.constant + 1) / P.rate (lowerBand j) u := div_le_div_of_nonneg_right (by linarith) rate0.le

/-- Heights of a band above the side of the narrower geometry. -/
theorem highZone_height_le (G G₂ : AngularGeometry P) {sign : Bool} {j : Fin m} {u t : ℝ}
    (lateG : G.commonStart < u) (late₂ : G₂.commonStart < u)
    (nest : (G.room sign j).good u + (G₂.room sign j).collarWidth u ≤ (G₂.room sign j).good u)
    (lo : (G₂.room sign j).side u < t) (hi : t < (G.room sign j).side u) :
    |t| ≤ G.constant / P.rate j u := by
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact lateG
  have st₂ : (G₂.room sign j).start < u := by rw [G₂.common_start]; exact late₂
  have o := (G.room sign j).ordered u st
  have o₂ := (G₂.room sign j).ordered u st₂
  have cw := (G.room sign j).collar_positive u st
  have sw := (G.room sign j).side_positive u st
  have cw₂ := (G₂.room sign j).collar_positive u st₂
  have sw₂ := (G₂.room sign j).side_positive u st₂
  exact band_height_le G lateG (by linarith [o.1, o₂.2.1]) (by linarith [o.2.2])

end Hilbert16.CleanRoom
