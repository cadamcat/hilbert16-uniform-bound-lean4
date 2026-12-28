import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftPoints
/-! # The side point before a band is apart from a point above that band

A point of a test above the room of the band before its own lies at least a side width of that room above its side, and
the side lies within the angular width of the room, so the square of its height exceeds the square of the side height by
at least the product of the side width and the side. The side width is at least a power of the reference logarithm below
the reciprocal of the rate, and the side at most a constant over the rate. So for a separation power three above a bound
of the buffer power, the side point is apart from the point at that power as soon as the reference logarithm of the band
before is large against the separation, the bound of the constants and the bound of the buffer power.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

private theorem sq_im_eq (sign : Bool) (z : ℂ) : z.im ^ 2 = signedHeight sign z ^ 2 := by
  cases sign <;> simp [signedHeight, lateralSign]

/-- The side point before a band is off the real ray, and apart from a point above the room of the band before at the
power three above a bound of the buffer power, once the reference logarithm of the band before is large.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:751–817`. -/
theorem sidePointBefore_apart (T : PacketTest F n b R) {sign : Bool} {j : Fin m} (hj : 0 < j.val) {z : ℂ}
    (late : T.geometry.commonStart < z.re)
    (above : (T.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z)
    {B : ℕ} (buffer : T.geometry.bufferPower ≤ B) {c sep : ℝ} (one : 1 ≤ c) (constant : T.geometry.constant ≤ c)
    (sep0 : 0 < sep) (big : sep * c ^ (2 * B + 4) * 2 ^ B ≤ T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re) :
    (sidePointBefore T sign j hj z).im ≠ 0 ∧
      sep * |(sidePointBefore T sign j hj z).im| ^ (B + 3) ≤ |z.im ^ 2 - (sidePointBefore T sign j hj z).im ^ 2| := by
  set l : Fin m := ⟨j.val - 1, by omega⟩ with hl
  set G := T.geometry
  set Rm := G.room sign l
  set u := z.re
  have started : Rm.start < u := by rw [G.common_start]; exact late
  obtain ⟨_, ⟨goodPos, collarSmall⟩⟩ := (⟨Rm.collar_positive u started, Rm.collar_small u started⟩ :
    0 < Rm.collarWidth u ∧ (0 < Rm.good u ∧ Rm.collarWidth u < Rm.good u / 4))
  obtain ⟨lowGood, goodSide, sideUpper⟩ := Rm.ordered u started
  have widthPos : 0 < Rm.sideWidth u := Rm.side_positive u started
  have collarPos : 0 < Rm.collarWidth u := Rm.collar_positive u started
  set σ := Rm.side u
  set w := Rm.sideWidth u
  have σPos : 0 < σ := by linarith
  -- the side point and its height
  have point : sidePointBefore T sign j hj z = atHeight sign u σ := rfl
  have heightS : signedHeight sign (sidePointBefore T sign j hj z) = σ := by rw [point, signedHeight_atHeight]
  have absS : |(sidePointBefore T sign j hj z).im| = σ := by
    have h := sq_im_eq sign (sidePointBefore T sign j hj z)
    rw [heightS] at h
    have := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rw [this, abs_of_pos σPos]
  have imS : (sidePointBefore T sign j hj z).im ≠ 0 := by
    intro zero
    rw [zero, abs_zero] at absS
    linarith
  refine ⟨imS, ?_⟩
  -- the side point lies in the room, so its height is within the angular width
  have inRoom : atHeight sign u σ ∈ Rm.domain := by
    refine ⟨by rw [atHeight_re]; exact started, ?_, ?_⟩
    · rw [signedHeight_atHeight, atHeight_re]; linarith
    · rw [signedHeight_atHeight, atHeight_re]; linarith
  have width := G.angular_width sign l _ inRoom
  rw [atHeight_re, ← point, absS] at width
  -- the side width and the rate
  have ratePos : 0 < T.path.rate l u := G.rates_positive sign l u started
  have logOne : 1 < T.path.referenceLog l u := G.reference_positive sign l l u started
  have rateLow := (G.real_rate_bounds sign l l u started).1
  have widthLow := G.side_width_lower sign l u started
  set r := T.path.rate l u
  set L := T.path.referenceLog l u
  set c₀ := G.constant
  have c₀Pos : 0 < c₀ := G.constant_positive
  -- the height of the point exceeds the side by the side width
  have h := signedHeight sign z
  have gap : σ + w ≤ signedHeight sign z := by linarith
  have squares : w * σ ≤ |z.im ^ 2 - (sidePointBefore T sign j hj z).im ^ 2| := by
    rw [sq_im_eq sign z, sq_im_eq sign (sidePointBefore T sign j hj z), heightS]
    have diff : w * σ ≤ signedHeight sign z ^ 2 - σ ^ 2 := by nlinarith
    exact diff.trans (le_abs_self _)
  refine le_trans ?_ squares
  rw [absS]
  -- sep σ^(B+3) ≤ w σ, from sep σ^(B+2) ≤ w
  suffices key : sep * σ ^ (B + 2) ≤ w by
    have : sep * σ ^ (B + 3) = (sep * σ ^ (B + 2)) * σ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right key σPos.le
  -- σ ≤ c₀ / r and w ≥ 1 / (c₀ r (1 + L)^b)
  have σLe : σ ≤ c₀ / r := width
  have rLow : L / c₀ ≤ r := rateLow
  have LPos : 0 < L := by linarith
  have onePlus : 1 + L ≤ 2 * L := by linarith
  have powB : (1 + L) ^ G.bufferPower ≤ (2 * L) ^ B :=
    (pow_le_pow_left₀ (by linarith) onePlus _).trans (pow_le_pow_right₀ (by linarith) buffer)
  have denomPos : 0 < c₀ * r * (1 + L) ^ G.bufferPower := by positivity
  refine le_trans ?_ widthLow
  rw [le_div_iff₀ denomPos]
  -- sep σ^(B+2) c₀ r (1+L)^b ≤ sep (c₀/r)^(B+2) c₀ r (2L)^B = sep c₀^(B+3) (2L)^B / r^(B+1) ≤ 1
  have σPow : σ ^ (B + 2) ≤ (c₀ / r) ^ (B + 2) := pow_le_pow_left₀ σPos.le σLe _
  have step1 : sep * σ ^ (B + 2) * (c₀ * r * (1 + L) ^ G.bufferPower) ≤
      sep * (c₀ / r) ^ (B + 2) * (c₀ * r * (2 * L) ^ B) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left σPow sep0.le) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left powB (by positivity)
  refine step1.trans ?_
  have rewrite : sep * (c₀ / r) ^ (B + 2) * (c₀ * r * (2 * L) ^ B) =
      sep * c₀ ^ (B + 3) * 2 ^ B * L ^ B / r ^ (B + 1) := by
    have hr : r ≠ 0 := ratePos.ne'
    rw [div_pow, mul_pow]
    field_simp
    ring
  rw [rewrite, div_le_one (by positivity)]
  -- r^(B+1) ≥ (L / c₀)^(B+1)
  have rPow : (L / c₀) ^ (B + 1) ≤ r ^ (B + 1) := pow_le_pow_left₀ (by positivity) rLow _
  refine le_trans ?_ rPow
  rw [div_pow, le_div_iff₀ (by positivity)]
  -- sep c₀^(2B+4) 2^B L^B ≤ L^(B+1)
  have cPow : c₀ ^ (2 * B + 4) ≤ c ^ (2 * B + 4) := pow_le_pow_left₀ c₀Pos.le constant _
  have bound : sep * c₀ ^ (2 * B + 4) * 2 ^ B ≤ L :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cPow sep0.le) (by positivity)).trans big
  calc sep * c₀ ^ (B + 3) * 2 ^ B * L ^ B * c₀ ^ (B + 1)
      = (sep * c₀ ^ (2 * B + 4) * 2 ^ B) * L ^ B := by ring
    _ ≤ L * L ^ B := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = L ^ (B + 1) := by ring

#print axioms sidePointBefore_apart

end Hilbert16.CleanRoom
